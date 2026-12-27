"""Pre-switch one-time repository migrator (Tool a, internal, not shipped as external CLI).

Runs in the pre-switch repository tree (still built with v0.4.0/v0.4.1's period-requiring
parsers) using the shared byte rewriter (`scripts/period_rewriter.py`):

- Trusted books, Almanac, `ResourceControls.lean`, and Lean modules:
  v0.4.0/v0.4.1 `scripts/render/ParseTrees.lean` ASTs, selecting only original terminator
  children (including `notedSentence`'s interior period before optional `justification`).
- Indexed manuscripts:
  v0.4.0/v0.4.1 `ArtaCore/Input/NativeStatement.lean` (`parseHeadingPrefix`) via
  `scripts/HeadingPrefixTree.lean` in the target's declaration context.
- Engine `printed.arta` (all 11 modules):
  SOLE path is derivation from the matching converted indexed manuscript prefix;
  old `SourceShape` is never run on `printed.arta`.
- Supported submitted engine pages (`pilot.arta`, `statement.arta`, `linear-map-zero.arta`):
  instrumented pre-switch `SourceScan`/`SourceShape` retaining exact raw byte offsets through
  comment removal and capturing clause boundaries BEFORE noun lookup (`addBindings`) so
  `linear-map-zero.arta` captures all 5 dots while preserving its expected missing-noun exit 2.
- Engine `context.arta`:
  NEVER passed to old `SourceShape` (which rejects its unclosed chapter scope). Always derived
  as the exact prefix before the submitted heading of its paired complete submitted page
  (`statement.arta`, or a reworded submission's own complete page), verifying the prefix
  relationship after conversion.
- Legacy `engine/Corpus/Axler/Ch6A.lean`:
  delegated to Tool (b) (`convert_periods.analyze_bytes(..., mode="book")`) and checked against
  `pilot.arta`'s 8 pinned lines (`15, 17, 19, 316, 847–849, 865`).
"""
from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
import json
import os
from pathlib import Path
import sys
import tempfile
from typing import Literal, TypeGuard

ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = ROOT.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from ArtaCore.Input.check_corpus import git_environment
from ArtaCore.processes import run
from scripts import convert_periods, period_rewriter, publish
from scripts.period_rewriter import (
    ApplyStats,
    ConflictError,
    DotEdit,
    NormalizedSource,
    PlannedOutput,
    SentenceRegion,
)
from scripts.render import source_comments

USAGE_LINE = (
    "python3 -m scripts.migrate_repo_periods "
    "[--apply] [--repo-root DIR] [--json] [--lean-path PATH] [--engine-bin PATH] INPUT [INPUT ...] OUT"
)
EXIT_OK = 0
EXIT_USAGE = 2
EXIT_IO_OR_CONFLICT = 3


# Every Arta v0.4.0/v0.4.1 statement sentence syntax node kind that owns a period terminator.
STATEMENT_DOT_KINDS: dict[str, str] = {
    "Arta.Preamble.letSentence": "let",
    "Arta.Preamble.supposeSentence": "suppose",
    "Arta.Preamble.notedSentence": "noted",
    "Arta.Preamble.conclusion": "conclusion",
    "Arta.Preamble.conventionConclusion": "convention_conclusion",
    "Arta.LabelledLists.labelledConclusion": "conclusion",
    "Arta.Definitions.explicitSentence": "definition",
    "Arta.Definitions.formulaSentence": "definition",
    "Arta.Definitions.propertySentence": "definition",
    "Arta.Definitions.uniqueSentence": "definition",
    "Arta.Definitions.recursionSentence": "definition",
    "Arta.Definitions.inductiveSentence": "definition",
    "Arta.Structures.structureSentence": "structure",
    "Arta.Standing.throughout": "standing",
    "Arta.Identification.adoptIdentification": "identification",
    "Arta.Application.adoptApplication": "application",
    "Arta.Theories.adaptorLine": "adaptor",
}

# Proof subtrees must never be traversed when collecting statement periods.
PROOF_SUBTREE_KINDS = frozenset({
    "Arta.Theorems.proof",
    "Arta.Proof.proofBlock",
    "Lean.Parser.Term.byTactic",
})

# Exact 1-based lines in `engine/Corpus/Axler/Ch6A.lean` that assemble `pilot.arta`.
PILOT_CH6A_LINES = (15, 17, 19, 316, 847, 848, 849, 865)

KNOWN_FAMILIES = frozenset({
    "lean_book",
    "indexed_manuscript",
    "engine_printed",
    "engine_submitted",
    "engine_context",
    "legacy_ch6a",
})


@dataclass(frozen=True)
class MigrationPlan:
    """Verified migration plan for one repository file."""

    file: str
    family: str
    original_bytes: bytes
    rewritten_bytes: bytes
    regions: tuple[SentenceRegion, ...]
    edits: tuple[DotEdit, ...]
    first_heading_start_byte: int | None = None


@dataclass(frozen=True)
class EnginePrintedPair:
    """One engine `printed.arta` paired with its indexed manuscript source of truth."""

    name: str
    target: str
    module: str
    printed_path: Path
    manuscript_path: Path


@dataclass(frozen=True)
class FamilyReport:
    """Per-family counts required by Plan §5 check 1 (`residuals=None` means unmeasured)."""

    family: str
    files: int
    sentences: int
    removals: int
    residuals: int | None
    written: int
    skipped_identical: int
    pairing_verified: int = 0
    pairing_unmeasured: int = 0


_ENGINE_VERDICT_EXITS: dict[str, int] = {
    "refused": 1,
    "no verdict": 2,
    "accepted": 0,
    "accepted, relative to these holes": 0,
    "accepted (statement book)": 0,
    "accepted (modular), pending replay": 0,
}

LINEAR_MAP_ZERO_MISSING_NOUN = "a linear map from V to W"


def _is_strict_int(value: object) -> TypeGuard[int]:
    return isinstance(value, int) and not isinstance(value, bool)


def _unique_json_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ConflictError("duplicate key in JSON record")
    return obj


def _load_published_texts(repo_root: Path) -> dict[str, tuple[str, str]]:
    """Load `checker/published-texts.tsv` as `{repo_rel_posix: (mode, target)}` when present."""
    tsv_path = repo_root / "checker/published-texts.tsv"
    if not tsv_path.is_file():
        return {}
    entries: dict[str, tuple[str, str]] = {}
    for line in tsv_path.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        parts = stripped.split("\t")
        if len(parts) != 4:
            raise ConflictError(f"malformed row in {tsv_path}: {line!r}")
        _role, mode, target, rel = parts
        entries[f"checker/{rel}"] = (mode, target)
    return entries


def _manuscript_original_sibling(posix: str) -> str | None:
    """Return the sibling `proof.arta.lean` repo-relative path for `checker/manuscripts/*/original.lean`."""
    parts = posix.split("/")
    if (
        len(parts) == 4
        and parts[0] == "checker"
        and parts[1] == "manuscripts"
        and parts[2] not in ("", ".", "..")
        and parts[3] == "original.lean"
    ):
        return f"checker/manuscripts/{parts[2]}/proof.arta.lean"
    return None


def _require_manuscript_original_sibling(root: Path, posix: str) -> str | None:
    """Return the regular non-symlink sibling `proof.arta.lean` for an original, or refuse."""
    sibling_proof = _manuscript_original_sibling(posix)
    if sibling_proof is None:
        return None
    sibling_path = root / sibling_proof
    if sibling_path.is_symlink() or not sibling_path.is_file():
        raise ConflictError(f"{posix}: no regular sibling {sibling_proof} beside original.lean")
    return sibling_proof


def classify_family(path: Path, *, repo_root: Path | None = None) -> str:
    """Classify a repository path into a known Tool (a) input family; refuse unknown inputs."""
    posix = path.as_posix().lstrip("./")
    if posix == "engine/Corpus/Axler/Ch6A.lean":
        return "legacy_ch6a"
    if posix.startswith("engine/validation/arta-engine/modules/") and posix.endswith("/printed.arta"):
        return "engine_printed"
    if posix in (
        "engine/validation/arta-engine/modules/parallelogram/pilot.arta",
        "engine/validation/arta-engine/statement-page/linear-map-zero.arta",
    ) or posix.endswith("/statement.arta"):
        return "engine_submitted"
    if posix.endswith("/context.arta"):
        return "engine_context"
    root = repo_root or REPO_ROOT
    sibling_proof = _require_manuscript_original_sibling(root, posix)
    if sibling_proof is not None:
        return classify_family(Path(sibling_proof), repo_root=root)
    published = _load_published_texts(root)
    if posix in published:
        pub_mode, _pub_target = published[posix]
        if pub_mode == "M":
            return "indexed_manuscript"
        if pub_mode == "F":
            return "lean_book"
    if (
        (posix.startswith("checker/manuscripts/") and posix.endswith(".arta.lean"))
        or posix in ("checker/starters/zero_smul.arta", "checker/fixtures/ChangedHeading.arta")
    ):
        return "indexed_manuscript"
    if (
        posix.startswith("checker/Corpus/")
        or posix.startswith("checker/ArtaReader/Almanac/")
        or posix in ("checker/ArtaReader/Certify/ResourceControls.lean",
                     "checker/ArtaReader/Certify/SharedTermControls.lean")
        or (posix.startswith("checker/starters/") and posix.endswith(".lean"))
    ) and posix.endswith(".lean"):
        return "lean_book"
    raise ConflictError(f"{path}: unknown input family; stopping conversion")


# ---------------------------------------------------------------------------
# Backend 1 & 2: HeadingPrefixTree.lean AST extraction
# ---------------------------------------------------------------------------

def _valid_range(node: dict[str, object], *, max_kept_byte: int | None = None) -> tuple[int, int] | None:
    r = node.get("r")
    if isinstance(r, list) and len(r) == 2 and _is_strict_int(r[0]) and _is_strict_int(r[1]):
        if 0 <= r[0] <= r[1] and (max_kept_byte is None or r[1] <= max_kept_byte):
            return r[0], r[1]
    return None


def _validate_range_field(
    value: object,
    *,
    file: str,
    line_no: int,
    max_kept_byte: int,
) -> None:
    if value is None:
        return
    if (
        isinstance(value, list)
        and len(value) == 2
        and _is_strict_int(value[0])
        and _is_strict_int(value[1])
        and 0 <= value[0] <= value[1] <= max_kept_byte
    ):
        return
    raise ConflictError(
        f"{file}: invalid syntax node range {value!r} at line {line_no} (max byte {max_kept_byte})"
    )


def _validate_syntax_tree(
    root: object,
    *,
    file: str,
    line_no: int,
    max_kept_byte: int,
) -> dict[str, object]:
    """Validate that `root` and every descendant match Lean's `treeJson` node schema."""
    if not isinstance(root, dict) or set(root.keys()) != {"k", "r", "a"}:
        raise ConflictError(
            f"{file}: malformed command tree at line {line_no}: expected node with keys 'k', 'r', 'a'"
        )
    stack: list[object] = [root]
    while stack:
        current = stack.pop()
        if current is None:
            continue
        if not isinstance(current, dict):
            raise ConflictError(f"{file}: malformed syntax child {type(current).__name__} at line {line_no}")
        keys = set(current.keys())
        if keys == {"k", "r", "a"}:
            kind = current["k"]
            if not isinstance(kind, str) or not kind:
                raise ConflictError(f"{file}: invalid node kind {kind!r} at line {line_no}")
            _validate_range_field(current["r"], file=file, line_no=line_no, max_kept_byte=max_kept_byte)
            children = current["a"]
            if not isinstance(children, list):
                raise ConflictError(f"{file}: node 'a' must be a list at line {line_no}")
            stack.extend(children)
        elif keys == {"t", "r"}:
            if not isinstance(current["t"], str):
                raise ConflictError(f"{file}: atom 't' must be a string at line {line_no}")
            _validate_range_field(current["r"], file=file, line_no=line_no, max_kept_byte=max_kept_byte)
        elif keys == {"i", "r"}:
            if not isinstance(current["i"], str):
                raise ConflictError(f"{file}: identifier 'i' must be a string at line {line_no}")
            _validate_range_field(current["r"], file=file, line_no=line_no, max_kept_byte=max_kept_byte)
        else:
            raise ConflictError(
                f"{file}: unexpected syntax node keys {sorted(keys)} at line {line_no}"
            )
    return root


def _line_open_col(norm: NormalizedSource, raw_offset: int) -> int:
    line_no = norm.raw_byte_to_line(raw_offset)
    line_start_raw = norm.line_start_raw_bytes[line_no - 1]
    prefix = norm.raw[line_start_raw:raw_offset].decode("utf-8", errors="replace")
    return len(prefix)


def _build_layout_lines(norm: NormalizedSource) -> list[tuple[int, int | None, bool]]:
    """Return `(line_start_raw, first_code_col_or_None, begins_doc_comment)` for every line of `norm`."""
    text = norm.text
    comments = source_comments.comment_spans(text)
    masked = source_comments.mask_comments(text, comments)
    doc_lines: set[int] = set()
    for c in comments:
        if c.kind != "block" or c.end - c.start < 4 or text.startswith("/--/", c.start):
            continue
        if text.startswith("/--", c.start) or text.startswith("/-!", c.start):
            line_start = text.rfind("\n", 0, c.start) + 1
            if text[line_start:c.start].strip(" \t") == "":
                doc_lines.add(text.count("\n", 0, c.start) + 1)

    rows: list[tuple[int, int | None, bool]] = []
    pos = 0
    n = len(text)
    line_no = 1
    while True:
        nl = text.find("\n", pos)
        end = n if nl < 0 else nl
        mline = masked[pos:end]
        stripped = mline.strip(" \t")
        first_col = (len(mline) - len(mline.lstrip(" \t"))) if stripped else None
        raw_start = norm.line_start_raw_bytes[line_no - 1]
        rows.append((raw_start, first_col, line_no in doc_lines))
        if nl < 0:
            break
        pos = nl + 1
        line_no += 1
    return rows


def _compute_layout_stop_raw(
    norm: NormalizedSource,
    layout_lines: Sequence[tuple[int, int | None, bool]],
    *,
    end_raw: int,
    open_col: int,
    max_raw_byte: int | None,
) -> int:
    """Find the layout stop byte after `end_raw`: next sibling/dedent line, doc comment, proof, or EOF."""
    last_raw_idx = max(0, end_raw - 1)
    end_line = norm.raw_byte_to_line(last_raw_idx)
    stop_raw = len(norm.raw)
    for line_idx in range(end_line, len(layout_lines)):
        line_start_raw, first_col, begins_doc = layout_lines[line_idx]
        if begins_doc or (first_col is not None and first_col <= open_col):
            stop_raw = line_start_raw
            break
    if max_raw_byte is not None and max_raw_byte < stop_raw:
        stop_raw = max_raw_byte
    return max(end_raw, stop_raw)


def _extract_statement_dot_from_node(
    node: dict[str, object],
    *,
    kind_name: str,
    semantic_kind: str,
    file: str,
    norm: NormalizedSource,
    layout_lines: Sequence[tuple[int, int | None, bool]],
    max_raw_byte: int | None,
) -> tuple[SentenceRegion, DotEdit]:
    node_range = _valid_range(node)
    if node_range is None:
        raise ConflictError(f"{file}: synthetic or unranged {kind_name} node")
    children = node.get("a")
    if not isinstance(children, list) or not children:
        raise ConflictError(f"{file}: {kind_name} node has no children")

    # Select ONLY direct original `.` atom children (never descending into formulas or justifications).
    direct_dots: list[tuple[int, int, int]] = []
    for idx, child in enumerate(children):
        if not isinstance(child, dict):
            continue
        if child.get("t") == ".":
            dot_r = _valid_range(child)
            if dot_r is None:
                continue
            direct_dots.append((idx, dot_r[0], dot_r[1]))

    if len(direct_dots) != 1:
        raise ConflictError(
            f"{file}: expected exactly 1 original '.' terminator child in {kind_name}, "
            f"found {len(direct_dots)}"
        )

    dot_child_idx, dot_start_kept, dot_end_kept = direct_dots[0]
    if dot_end_kept != dot_start_kept + 1:
        raise ConflictError(
            f"{file}: unexpected '.' atom span [{dot_start_kept}, {dot_end_kept}) in {kind_name}"
        )

    if kind_name != "Arta.Preamble.notedSentence" and dot_child_idx != len(children) - 1:
        raise ConflictError(
            f"{file}: terminator '.' in {kind_name} is child {dot_child_idx}, not final child {len(children) - 1}"
        )

    start_raw = norm.kept_byte_to_raw_byte(node_range[0])
    end_raw = norm.kept_byte_to_raw_byte(node_range[1])
    dot_raw = norm.kept_byte_to_raw_byte(dot_start_kept)
    code_end_raw = norm.kept_byte_to_raw_byte(dot_end_kept)

    if max_raw_byte is not None and (dot_raw >= max_raw_byte or end_raw > max_raw_byte):
        raise ConflictError(
            f"{file}: statement period at raw byte {dot_raw} crosses proof boundary {max_raw_byte}"
        )
    if norm.raw[dot_raw:dot_raw + 1] != b".":
        raise ConflictError(
            f"{file}: AST '.' at kept byte {dot_start_kept} mapped to non-dot raw byte {dot_raw}"
        )

    open_line = norm.raw_byte_to_line(start_raw)
    dot_line = norm.raw_byte_to_line(dot_raw)
    open_col = _line_open_col(norm, start_raw)
    layout_stop_raw = _compute_layout_stop_raw(
        norm, layout_lines, end_raw=end_raw, open_col=open_col, max_raw_byte=max_raw_byte
    )

    region = SentenceRegion(
        file=file,
        kind=semantic_kind,
        open_col=open_col,
        start_byte=start_raw,
        end_byte=end_raw,
        code_end_byte=code_end_raw,
        layout_stop_byte=layout_stop_raw,
        dot_offset=dot_raw,
        line=open_line,
    )
    edit = DotEdit(
        file=file,
        kind=semantic_kind,
        start_byte=start_raw,
        end_byte=end_raw,
        dot_offset=dot_raw,
        line=dot_line,
    )
    return region, edit


def plan_lean_from_parse_trees(
    raw: bytes,
    trees_ndjson: str,
    *,
    file: str,
    family: str = "lean_book",
) -> MigrationPlan:
    """Extract verified statement-period edits from `HeadingPrefixTree.lean` JSON.

    Validates every syntax node shape, exactly one typed final record in final position,
    and exact command count against the producer's `commandCount` before emitting edits.
    """
    norm = period_rewriter.normalize_bytes(raw)
    max_kept = len(norm.kept_bytes)
    layout_lines = _build_layout_lines(norm)
    regions: list[SentenceRegion] = []
    edits: list[DotEdit] = []

    non_empty: list[tuple[int, str]] = []
    for line_no, raw_line in enumerate(trees_ndjson.splitlines(), 1):
        stripped = raw_line.strip()
        if stripped:
            non_empty.append((line_no, stripped))
    if not non_empty:
        raise ConflictError(f"{file}: empty parse-tree stream")

    parsed_records: list[tuple[int, dict[str, object]]] = []
    for line_no, line in non_empty:
        try:
            obj = json.loads(line, object_pairs_hook=_unique_json_pairs)
        except json.JSONDecodeError as exc:
            raise ConflictError(f"{file}: invalid ParseTrees JSON at line {line_no}: {exc}") from exc
        if not isinstance(obj, dict):
            raise ConflictError(f"{file}: unexpected non-object ParseTrees record at line {line_no}")
        parsed_records.append((line_no, obj))

    final_line_no, final_record = parsed_records[-1]
    body_records = parsed_records[:-1]

    command_trees: list[dict[str, object]] = []
    for line_no, obj in body_records:
        if "declared" in obj or "proofStartByte" in obj:
            raise ConflictError(
                f"{file}: unexpected early or duplicate final record at line {line_no}"
            )
        command_trees.append(
            _validate_syntax_tree(obj, file=file, line_no=line_no, max_kept_byte=max_kept)
        )

    proof_start_raw: int | None = None
    if family == "indexed_manuscript":
        if set(final_record.keys()) != {"proofStartByte", "commandCount"}:
            raise ConflictError(
                f"{file}: invalid HeadingPrefixTree final record keys {sorted(final_record.keys())} "
                f"at line {final_line_no}"
            )
        kept_proof = final_record["proofStartByte"]
        if not _is_strict_int(kept_proof) or kept_proof < 0 or kept_proof > max_kept:
            raise ConflictError(f"{file}: invalid proofStartByte {kept_proof!r} at line {final_line_no}")
        cmd_count = final_record["commandCount"]
        if not _is_strict_int(cmd_count) or cmd_count != 1:
            raise ConflictError(
                f"{file}: invalid HeadingPrefixTree commandCount {cmd_count!r} at line {final_line_no}"
            )
        if len(command_trees) != cmd_count:
            raise ConflictError(
                f"{file}: expected {cmd_count} heading tree(s) from HeadingPrefixTree, found {len(command_trees)}"
            )
        proof_start_raw = norm.kept_byte_to_raw_byte(kept_proof)
    else:
        if set(final_record.keys()) != {"declared", "commandCount"}:
            raise ConflictError(
                f"{file}: invalid book parse-tree final record keys {sorted(final_record.keys())} "
                f"at line {final_line_no}"
            )
        declared = final_record["declared"]
        if not isinstance(declared, list) or declared:
            raise ConflictError(
                f"{file}: final record 'declared' must be an empty list, got {declared!r} "
                f"at line {final_line_no}"
            )
        cmd_count = final_record["commandCount"]
        if not _is_strict_int(cmd_count) or cmd_count < 0:
            raise ConflictError(
                f"{file}: final record 'commandCount' must be a non-negative integer, got {cmd_count!r} "
                f"at line {final_line_no}"
            )
        if len(command_trees) != cmd_count:
            raise ConflictError(
                f"{file}: parse-tree stream command count mismatch: producer reported {cmd_count}, "
                f"received {len(command_trees)}"
            )
        has_code = bool(source_comments.mask_comments(norm.text).strip())
        if has_code and not command_trees:
            raise ConflictError(f"{file}: ParseTrees produced zero command trees for non-empty source")

    # Iterative DFS in source order to avoid recursion limits on large chapters.
    for tree in command_trees:
        stack: list[object] = [tree]
        while stack:
            node = stack.pop()
            if not isinstance(node, dict):
                continue
            kind = node.get("k")
            if isinstance(kind, str):
                if kind in PROOF_SUBTREE_KINDS:
                    continue
                if kind in STATEMENT_DOT_KINDS:
                    reg, ed = _extract_statement_dot_from_node(
                        node,
                        kind_name=kind,
                        semantic_kind=STATEMENT_DOT_KINDS[kind],
                        file=file,
                        norm=norm,
                        layout_lines=layout_lines,
                        max_raw_byte=proof_start_raw,
                    )
                    regions.append(reg)
                    edits.append(ed)
                    continue
            children = node.get("a")
            if isinstance(children, list):
                for child in reversed(children):
                    stack.append(child)

    regions.sort(key=lambda r: r.start_byte)
    edits.sort(key=lambda e: e.dot_offset)
    rewritten = period_rewriter.rewrite(raw, edits)
    if period_rewriter.restore_bytes(rewritten, edits) != raw:
        raise ConflictError(f"{file}: byte restoration check failed")

    return MigrationPlan(
        file=file,
        family=family,
        original_bytes=raw,
        rewritten_bytes=rewritten,
        regions=tuple(regions),
        edits=tuple(edits),
    )


def run_parse_trees(
    lean_file: Path,
    *,
    checker_root: Path = ROOT,
    timeout_seconds: int = 900,
    lean_path: str | None = None,
) -> str:
    """Invoke v0.4.0/v0.4.1 `scripts/HeadingPrefixTree.lean --book` on a trusted repo Lean file.

    Always routes through `HeadingPrefixTree.lean --book` so normalized BOM/CRLF offsets,
    `Arta.cacheDisabled`, and producer `commandCount` are guaranteed on every run.
    """
    env = _lean_run_env(lean_path)
    has_local_lake = (checker_root / ".lake/build/lib/lean").is_dir()

    book_args = ["scripts/HeadingPrefixTree.lean", "--book", str(lean_file.resolve())]
    if env is not None or not has_local_lake:
        book_args.append("--no-lake-setup")
    if env is not None:
        cmd = ["lean", "--run", *book_args]
    else:
        cmd = ["lake", "env", "lean", "--run", *book_args]

    proc = run(
        cmd,
        cwd=checker_root,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_seconds,
        check=False,
    )
    if proc.returncode != 0:
        raise ConflictError(
            f"ParseTrees failed on {lean_file} (exit {proc.returncode}): {proc.stderr.strip()}"
        )
    return proc.stdout


def run_heading_prefix_tree(
    manuscript_file: Path,
    target: str,
    declaring_module: str,
    *,
    checker_root: Path = ROOT,
    timeout_seconds: int = 900,
    lean_path: str | None = None,
) -> str:
    """Invoke v0.4.0/v0.4.1 `scripts/HeadingPrefixTree.lean` (`parseHeadingPrefix`, BOM/CRLF normalized)."""
    env = _lean_run_env(lean_path)
    base_args = [
        "scripts/HeadingPrefixTree.lean",
        str(manuscript_file.resolve()),
        target,
        declaring_module,
    ]
    cmd = ["lean", "--run", *base_args] if env is not None else ["lake", "env", "lean", "--run", *base_args]
    proc = run(
        cmd,
        cwd=checker_root,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_seconds,
        check=False,
    )
    if proc.returncode != 0:
        raise ConflictError(
            f"HeadingPrefixTree.lean failed on {manuscript_file} ({target}, exit {proc.returncode}): "
            f"{proc.stderr.strip()}"
        )
    return proc.stdout


# ---------------------------------------------------------------------------
# Backend 3: Instrumented pre-switch engine scanner + `context.arta` derivation
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class _EngineLine:
    line_no: int
    start_char: int
    end_char: int
    text: str
    char_offsets: tuple[int, ...]  # original norm.text char index per char of `text` (-1 for synthetic space)
    indented: bool
    open_col: int


@dataclass(frozen=True)
class _EngineCommand:
    first: _EngineLine
    body: tuple[_EngineLine, ...]


def _engine_source_scan(norm: NormalizedSource, file: str) -> list[_EngineCommand]:
    """Instrumented pre-switch port of `engine/ArtaEngine/Modules/SourceScan.lean`.

    Preserves exact character indices in `norm.text` through comment removal so every dot maps
    directly to its exact original raw UTF-8 byte offset (including BOM and CRLF).
    """
    text = norm.text
    # Enforce SourceBoundary.lean invariants (no interior BOM or bare CR).
    if "\ufeff" in text:
        idx = text.index("\ufeff")
        raw_off = norm.char_to_raw_byte[idx]
        raise ConflictError(f"{file}: byte {raw_off}: misplaced byte-order mark")
    if "\r" in text:
        idx = text.index("\r")
        raw_off = norm.char_to_raw_byte[idx]
        raise ConflictError(f"{file}: byte {raw_off}: bare carriage return")

    # State: ("code",) | ("block", depth, leading_indent) | ("quotedName",) | ("literal",) | ("escaped",)
    state: (
        tuple[Literal["code", "quotedName", "literal", "escaped"]]
        | tuple[Literal["block"], int, bool | None]
    ) = ("code",)
    commands: list[_EngineCommand] = []
    pending_first: _EngineLine | None = None
    pending_body: list[_EngineLine] = []

    pos = 0
    n = len(text)
    line_no = 0
    while True:
        nl = text.find("\n", pos)
        end = n if nl < 0 else nl
        raw_line = text[pos:end]
        line_no += 1

        raw_ws = raw_line.startswith(" ") or raw_line.startswith("\t")
        if state[0] == "code":
            leading: bool | None = raw_ws
        elif state[0] == "block":
            leading = state[2]
        else:
            leading = None
        continued = state[0] in ("quotedName", "literal", "escaped")

        out_chars: list[str] = []
        out_offsets: list[int] = []
        i = 0
        m = len(raw_line)
        cur_leading = leading
        while i < m:
            ch = raw_line[i]
            nxt = raw_line[i + 1] if i + 1 < m else ""
            if state[0] == "code":
                if ch == "-" and nxt == "-":
                    break
                if ch == "/" and nxt == "-":
                    state = ("block", 0, cur_leading)
                    out_chars.append(" ")
                    out_offsets.append(-1)
                    i += 2
                    continue
                if ch == "«":
                    cur_leading = None
                    state = ("quotedName",)
                    out_chars.append(ch)
                    out_offsets.append(pos + i)
                    i += 1
                    continue
                if ch == '"':
                    cur_leading = None
                    state = ("literal",)
                    out_chars.append(ch)
                    out_offsets.append(pos + i)
                    i += 1
                    continue
                if ch not in (" ", "\t"):
                    cur_leading = None
                out_chars.append(ch)
                out_offsets.append(pos + i)
                i += 1
            elif state[0] == "block":
                depth, at_open = state[1], state[2]
                if ch == "/" and nxt == "-":
                    state = ("block", depth + 1, at_open)
                    i += 2
                elif ch == "-" and nxt == "/":
                    state = ("code",) if depth == 0 else ("block", depth - 1, at_open)
                    i += 2
                else:
                    i += 1
            elif state[0] == "quotedName":
                cur_leading = None
                out_chars.append(ch)
                out_offsets.append(pos + i)
                if ch == "»":
                    state = ("code",)
                i += 1
            elif state[0] == "literal":
                cur_leading = None
                out_chars.append(ch)
                out_offsets.append(pos + i)
                if ch == '"':
                    state = ("code",)
                elif ch == "\\":
                    state = ("escaped",)
                i += 1
            elif state[0] == "escaped":
                cur_leading = None
                out_chars.append(ch)
                out_offsets.append(pos + i)
                state = ("literal",)
                i += 1

        if state[0] == "escaped":
            state = ("literal",)

        cleaned = "".join(out_chars)
        left_trim = 0
        while left_trim < len(cleaned) and cleaned[left_trim] in " \t\r\n":
            left_trim += 1
        right_trim = len(cleaned)
        while right_trim > left_trim and cleaned[right_trim - 1] in " \t\r\n":
            right_trim -= 1

        if right_trim > left_trim:
            trimmed = cleaned[left_trim:right_trim]
            trimmed_offsets = tuple(out_offsets[left_trim:right_trim])
            cleaned_ws = cleaned.startswith(" ") or cleaned.startswith("\t")
            indented = continued or (cur_leading if cur_leading is not None else cleaned_ws)
            first_orig = next((o for o in trimmed_offsets if o >= 0), pos)
            open_col = first_orig - pos
            line_obj = _EngineLine(
                line_no=line_no,
                start_char=pos,
                end_char=end,
                text=trimmed,
                char_offsets=trimmed_offsets,
                indented=indented,
                open_col=open_col,
            )
            if indented:
                if pending_first is None:
                    raise ConflictError(f"{file}:{line_no}: indented text precedes the first chapter command")
                pending_body.append(line_obj)
            else:
                if pending_first is not None:
                    commands.append(_EngineCommand(pending_first, tuple(pending_body)))
                pending_first = line_obj
                pending_body = []

        if nl < 0:
            break
        pos = nl + 1

    if state[0] == "block":
        raise ConflictError(f"{file}: unterminated block comment in chapter source")
    if state[0] in ("quotedName", "literal", "escaped"):
        raise ConflictError(f"{file}: unterminated quoted token in chapter source")
    if pending_first is not None:
        commands.append(_EngineCommand(pending_first, tuple(pending_body)))
    return commands


def _engine_words(text: str) -> list[str]:
    return [w for w in text.replace("\t", " ").split(" ") if w]


def plan_engine_submitted_page(
    raw: bytes,
    *,
    file: str,
    expected_namespace: str | None = None,
    expected_source: str | None = None,
    confirm_source_shape: Callable[[bytes], None] | None = None,
) -> MigrationPlan:
    """Plan period edits for a complete submitted engine page (`pilot.arta`, `statement.arta`, `linear-map-zero.arta`).

    Captures clause boundaries BEFORE noun lookup (`addBindings`) so `linear-map-zero.arta`
    extracts all 5 dot offsets cleanly, while enforcing chapter-scope and registered-context
    checks and invoking old-reader confirmation when provided.
    """
    norm = period_rewriter.normalize_bytes(raw)
    commands = _engine_source_scan(norm, file)

    sections: list[str] = []
    source_declared = False
    in_root = False
    imports_open = True
    first_heading_start_raw: int | None = None

    regions: list[SentenceRegion] = []
    edits: list[DotEdit] = []

    def emit_engine_sentence(
        sent_lines: Sequence[_EngineLine],
        kind: str,
        open_col: int,
        layout_stop_raw: int,
    ) -> None:
        last_line = sent_lines[-1]
        if not last_line.text.endswith("."):
            raise ConflictError(f"{file}:{last_line.line_no}: unterminated sentence")
        dot_char = last_line.char_offsets[-1]
        if dot_char < 0:
            raise ConflictError(f"{file}:{last_line.line_no}: synthetic dot offset")
        first_char = next((o for o in sent_lines[0].char_offsets if o >= 0), sent_lines[0].start_char)
        start_raw = norm.char_to_raw_byte[first_char]
        dot_raw = norm.char_to_raw_byte[dot_char]
        end_raw = norm.char_to_raw_byte[dot_char + 1]
        if norm.raw[dot_raw:dot_raw + 1] != b".":
            raise ConflictError(f"{file}:{last_line.line_no}: byte {dot_raw} is not ASCII '.'")
        regions.append(
            SentenceRegion(
                file=file,
                kind=kind,
                open_col=open_col,
                start_byte=start_raw,
                end_byte=end_raw,
                code_end_byte=end_raw,
                layout_stop_byte=layout_stop_raw,
                dot_offset=dot_raw,
                line=sent_lines[0].line_no,
            )
        )
        edits.append(
            DotEdit(
                file=file,
                kind=kind,
                start_byte=start_raw,
                end_byte=end_raw,
                dot_offset=dot_raw,
                line=last_line.line_no,
            )
        )

    for cmd_idx, cmd in enumerate(commands):
        tokens = _engine_words(cmd.first.text)
        next_cmd_start_raw = (
            norm.char_to_raw_byte[commands[cmd_idx + 1].first.start_char]
            if cmd_idx + 1 < len(commands)
            else len(raw)
        )
        if len(tokens) == 2 and tokens[0] == "import":
            if not imports_open or cmd.body:
                raise ConflictError(f"{file}:{cmd.first.line_no}: imports must precede chapter commands")
            continue
        imports_open = False

        if tokens and tokens[0] in ("Theorem", "Conjecture"):
            if not (in_root and source_declared):
                raise ConflictError(
                    f"{file}:{cmd.first.line_no}: heading outside its declared source or namespace"
                )
            if first_heading_start_raw is None:
                first_heading_start_raw = norm.char_to_raw_byte[cmd.first.start_char]

            # Group body lines by `pending.endswith(".")`, matching pre-switch SourceShape.lean:279-285.
            grouped: list[tuple[str, list[_EngineLine]]] = []
            pending_text = ""
            pending_lines: list[_EngineLine] = []
            for bl in cmd.body:
                pending_text = bl.text if not pending_text else pending_text + " " + bl.text
                pending_lines.append(bl)
                if pending_text.endswith("."):
                    grouped.append((pending_text, pending_lines))
                    pending_text = ""
                    pending_lines = []
            if pending_text:
                raise ConflictError(f"{file}:{pending_lines[-1].line_no}: unterminated sentence in heading")
            if not grouped:
                raise ConflictError(f"{file}:{cmd.first.line_no}: missing heading conclusion")

            for g_idx, (clause_text, clause_lines) in enumerate(grouped):
                is_last = g_idx == len(grouped) - 1
                stop_raw = (
                    norm.char_to_raw_byte[grouped[g_idx + 1][1][0].start_char]
                    if not is_last
                    else next_cmd_start_raw
                )
                if is_last:
                    if not clause_text.startswith("Then "):
                        raise ConflictError(
                            f"{file}:{clause_lines[0].line_no}: heading requires a supported conclusion"
                        )
                    emit_engine_sentence(clause_lines, "engine_conclusion", clause_lines[0].open_col, stop_raw)
                else:
                    # Capture clause boundaries BEFORE noun lookup (`addBindings`).
                    if not (clause_text.startswith("Let ") or clause_text.startswith("Suppose ")):
                        raise ConflictError(
                            f"{file}:{clause_lines[0].line_no}: unsupported heading clause: {clause_text}"
                        )
                    emit_engine_sentence(clause_lines, "engine_clause", clause_lines[0].open_col, stop_raw)
            continue

        if len(tokens) >= 2 and tokens[0] == "Throughout," and tokens[1] == "let":
            all_lines = [cmd.first, *cmd.body]
            emit_engine_sentence(all_lines, "engine_throughout", 0, next_cmd_start_raw)
            continue

        if cmd.body:
            raise ConflictError(f"{file}:{cmd.first.line_no}: unsupported chapter command with a body")

        if len(tokens) == 3 and tokens[0] == "compass_book" and tokens[1] == "source":
            if source_declared:
                raise ConflictError(f"{file}:{cmd.first.line_no}: duplicate published source declaration")
            if expected_source is not None and tokens[2] != expected_source:
                raise ConflictError(
                    f"{file}:{cmd.first.line_no}: published source {tokens[2]!r} differs from registered {expected_source!r}"
                )
            source_declared = True
        elif len(tokens) == 2 and tokens[0] == "namespace":
            if not in_root and expected_namespace is not None and tokens[1] != expected_namespace:
                raise ConflictError(
                    f"{file}:{cmd.first.line_no}: namespace {tokens[1]!r} outside registered chapter {expected_namespace!r}"
                )
            sections.append(tokens[1])
            in_root = True
        elif tokens and tokens[0] == "section" and len(tokens) in (1, 2):
            sections.append(tokens[1] if len(tokens) == 2 else "")
        elif tokens and tokens[0] == "end" and len(tokens) in (1, 2):
            if not sections:
                raise ConflictError(f"{file}:{cmd.first.line_no}: end has no enclosing scope")
            opened = sections.pop()
            if len(tokens) == 2 and tokens[1] != opened:
                raise ConflictError(f"{file}:{cmd.first.line_no}: wrong end name {tokens[1]} for {opened}")
            if not sections:
                in_root = False
        elif tokens and tokens[0] == "open":
            if len(tokens) < 2:
                raise ConflictError(f"{file}:{cmd.first.line_no}: empty open")
        else:
            raise ConflictError(f"{file}:{cmd.first.line_no}: unsupported chapter command: {cmd.first.text}")

    if sections:
        raise ConflictError(f"{file}: unclosed chapter scope")
    if not source_declared:
        raise ConflictError(f"{file}: missing published source declaration")

    if confirm_source_shape is not None:
        confirm_source_shape(raw)

    rewritten = period_rewriter.rewrite(raw, edits)
    if period_rewriter.restore_bytes(rewritten, edits) != raw:
        raise ConflictError(f"{file}: byte restoration failed")

    return MigrationPlan(
        file=file,
        family="engine_submitted",
        original_bytes=raw,
        rewritten_bytes=rewritten,
        regions=tuple(regions),
        edits=tuple(edits),
        first_heading_start_byte=first_heading_start_raw,
    )


def derive_engine_context(
    context_bytes: bytes,
    *,
    statement_bytes: bytes,
    statement_plan: MigrationPlan,
    file: str = "context.arta",
) -> MigrationPlan:
    """Derive `context.arta` from its paired complete submitted page.

    Never feeds `context.arta` to old `SourceShape`. Verifies exact pre-heading prefix
    alignment before conversion and exact prefix preservation after conversion.
    """
    if statement_plan.family != "engine_submitted":
        raise ConflictError(f"{file}: context must derive from an engine_submitted plan, not {statement_plan.family}")
    if statement_plan.first_heading_start_byte is None:
        raise ConflictError(f"{file}: paired submitted page has no heading boundary")
    heading_start = statement_plan.first_heading_start_byte
    if context_bytes != statement_bytes[:heading_start]:
        raise ConflictError(
            f"{file}: context bytes (length {len(context_bytes)}) do not equal exact pre-heading "
            f"prefix (length {heading_start}); reworded submissions must derive their context "
            "from their own complete page"
        )
    ctx_len = len(context_bytes)

    ctx_edits: list[DotEdit] = []
    for edit in statement_plan.edits:
        if edit.start_byte < ctx_len:
            if edit.end_byte > ctx_len or edit.dot_offset >= ctx_len:
                raise ConflictError(f"{file}: edit at byte {edit.dot_offset} crosses context boundary {ctx_len}")
            ctx_edits.append(
                DotEdit(
                    file=file,
                    kind=edit.kind,
                    start_byte=edit.start_byte,
                    end_byte=edit.end_byte,
                    dot_offset=edit.dot_offset,
                    line=edit.line,
                )
            )
    ctx_regions = tuple(
        SentenceRegion(
            file=file,
            kind=r.kind,
            open_col=r.open_col,
            start_byte=r.start_byte,
            end_byte=r.end_byte,
            code_end_byte=r.code_end_byte,
            layout_stop_byte=min(r.layout_stop_byte, ctx_len),
            dot_offset=r.dot_offset,
            line=r.line,
        )
        for r in statement_plan.regions
        if r.end_byte <= ctx_len
    )

    rewritten_context = period_rewriter.rewrite(context_bytes, ctx_edits)
    if not statement_plan.rewritten_bytes.startswith(rewritten_context):
        raise ConflictError(f"{file}: converted context is not a prefix of converted statement")
    if period_rewriter.restore_bytes(rewritten_context, ctx_edits) != context_bytes:
        raise ConflictError(f"{file}: context byte restoration failed")

    return MigrationPlan(
        file=file,
        family="engine_context",
        original_bytes=context_bytes,
        rewritten_bytes=rewritten_context,
        regions=ctx_regions,
        edits=tuple(ctx_edits),
    )


# ---------------------------------------------------------------------------
# Engine `printed.arta` sole derivation from indexed manuscript prefixes
# ---------------------------------------------------------------------------

def load_engine_printed_pairs(repo_root: Path) -> tuple[EnginePrintedPair, ...]:
    """Resolve all 11 engine `printed.arta` entries against `book.json` and `release-theorems.tsv`."""
    book_json_path = repo_root / "engine/engine/runtime/book.json"
    tsv_path = repo_root / "checker/ArtaCore/Examples/release-theorems.tsv"
    book_entries = json.loads(book_json_path.read_text(encoding="utf-8"))

    by_short_name: dict[str, tuple[str, str, str]] = {}
    for line in tsv_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        target, module, example_dir = line.split("\t")
        short = target.rsplit(".", 1)[-1]
        if short in by_short_name:
            raise ConflictError(f"duplicate theorem short name {short} in {tsv_path}")
        by_short_name[short] = (target, module, example_dir)

    pairs: list[EnginePrintedPair] = []
    for entry in book_entries:
        name = entry["name"]
        if name not in by_short_name:
            raise ConflictError(f"book.json entry {name!r} has no row in {tsv_path}")
        target, module, example_dir = by_short_name[name]
        printed_path = repo_root / "engine/validation/arta-engine/modules" / name / "printed.arta"
        manuscript_path = repo_root / "checker/manuscripts" / example_dir / "proof.arta.lean"
        if not printed_path.is_file():
            raise ConflictError(f"missing printed.arta for {name}: {printed_path}")
        if not manuscript_path.is_file():
            raise ConflictError(f"missing indexed manuscript for {name}: {manuscript_path}")
        pairs.append(
            EnginePrintedPair(
                name=name,
                target=target,
                module=module,
                printed_path=printed_path,
                manuscript_path=manuscript_path,
            )
        )
    return tuple(pairs)


def confirm_engine_submission_with_old_reader(
    raw: bytes,
    *,
    target: str,
    engine_bin: Path,
    expected_missing_noun: str | None = None,
    timeout_seconds: int = 60,
) -> None:
    """Confirm a complete submitted engine page against the pre-switch `arta` reader in its registered context.

    Strictly validates the single final JSON wire record's verdict, exitCode, process exit code,
    stage, target, holes, and specific missing noun.
    """
    if engine_bin.is_symlink() or not engine_bin.is_file():
        raise ConflictError(f"pre-switch engine binary not found at {engine_bin}")
    if expected_missing_noun is not None and not expected_missing_noun.strip():
        raise ConflictError("expected_missing_noun must be non-empty when specified")
    with tempfile.TemporaryDirectory(prefix="arta-confirm-engine-") as td:
        run_dir = Path(td) / "confirm"
        try:
            publish.publish_new_tree(
                run_dir,
                (publish.FilePayload(Path("submission.arta"), raw, mode=0o600),),
            )
        except publish.PublishError as exc:
            raise ConflictError(str(exc)) from exc
        page_path = run_dir / "submission.arta"
        missing_export = run_dir / "missing.ndjson"
        proc = run(
            [str(engine_bin), "check", str(page_path), "--theorem", target, "--export", str(missing_export)],
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
        )
    stdout = proc.stdout
    if not stdout.endswith("\n") or stdout.count("\n") != 1:
        raise ConflictError(
            f"old engine ({engine_bin}) did not emit a single newline-terminated JSON record "
            f"(exit {proc.returncode}): {proc.stderr.strip() or stdout.strip()}"
        )
    try:
        record = json.loads(stdout, object_pairs_hook=_unique_json_pairs)
    except json.JSONDecodeError as exc:
        raise ConflictError(
            f"old engine ({engine_bin}) produced non-JSON output (exit {proc.returncode}): "
            f"{proc.stderr.strip() or stdout.strip()}"
        ) from exc
    if not isinstance(record, dict):
        raise ConflictError(f"old engine ({engine_bin}) produced malformed JSON record")

    verdict = record.get("verdict")
    if not isinstance(verdict, str) or verdict not in _ENGINE_VERDICT_EXITS:
        raise ConflictError(
            f"old engine ({engine_bin}) produced unknown or missing verdict {verdict!r} (exit {proc.returncode})"
        )
    record_exit = record.get("exitCode")
    if not _is_strict_int(record_exit) or record_exit != proc.returncode:
        raise ConflictError(
            f"old engine ({engine_bin}) exitCode {record_exit!r} disagrees with process exit {proc.returncode}"
        )
    if record_exit != _ENGINE_VERDICT_EXITS[verdict]:
        raise ConflictError(
            f"old engine ({engine_bin}) verdict {verdict!r} disagrees with exitCode {record_exit}"
        )

    stage = record.get("stage")
    cause = record.get("cause")
    record_target = record.get("target")
    if not isinstance(stage, str) or not stage:
        raise ConflictError(
            f"old engine ({engine_bin}) returned unexpected stage {stage!r} for missing-export probe "
            f"(exit {proc.returncode}, verdict={verdict!r})"
        )
    if not isinstance(cause, str) or not cause:
        raise ConflictError(
            f"old engine ({engine_bin}) returned missing or empty cause (exit {proc.returncode}, stage={stage!r})"
        )

    if expected_missing_noun is not None:
        expected_cause = f"unavailable standing noun: {expected_missing_noun}"
        if (
            proc.returncode == 2
            and verdict == "no verdict"
            and stage == "statement shaping"
            and record_target is None
            and cause == expected_cause
        ):
            return
        raise ConflictError(
            f"old engine confirmation for {target} did not match expected missing noun "
            f"{expected_missing_noun!r} (exit {proc.returncode}, verdict={verdict!r}, "
            f"stage={stage!r}, target={record_target!r}, cause={cause!r})"
        )

    if (
        proc.returncode == 2
        and verdict == "no verdict"
        and stage == "proof input"
        and record_target == target
        and record.get("holes") == []
    ):
        return
    raise ConflictError(
        f"old engine refused or contradicted confirmation for {target} "
        f"(exit {proc.returncode}, verdict={verdict!r}, stage={stage!r}, "
        f"target={record_target!r}, holes={record.get('holes')!r}): {cause}"
    )


def make_old_engine_confirmer(
    *,
    engine_bin: Path,
    target: str,
    expected_missing_noun: str | None = None,
    timeout_seconds: int = 60,
) -> Callable[[bytes], None]:
    """Build a `confirm_source_shape` callback backed by the pre-switch `arta` engine executable."""
    def _confirm(raw: bytes) -> None:
        confirm_engine_submission_with_old_reader(
            raw,
            target=target,
            engine_bin=engine_bin,
            expected_missing_noun=expected_missing_noun,
            timeout_seconds=timeout_seconds,
        )

    return _confirm


def resolve_engine_submission_context(repo_root: Path, rel_posix: str) -> tuple[str, str, str, str | None]:
    """Return `(target, expected_namespace, expected_source, expected_missing_noun)` for a submitted page."""
    expected_missing_noun: str | None
    if rel_posix == "engine/validation/arta-engine/modules/parallelogram/pilot.arta":
        name = "parallelogram"
        expected_missing_noun = None
    elif rel_posix == "engine/validation/arta-engine/statement-page/linear-map-zero.arta":
        name = "linear_map_zero"
        expected_missing_noun = LINEAR_MAP_ZERO_MISSING_NOUN
    elif rel_posix.endswith("/statement.arta") or rel_posix.endswith("/context.arta"):
        name = Path(rel_posix).parent.name
        expected_missing_noun = None
    else:
        raise ConflictError(f"{rel_posix}: cannot resolve registered engine context")

    tsv_path = repo_root / "checker/ArtaCore/Examples/release-theorems.tsv"
    target_by_short: dict[str, str] = {}
    if tsv_path.is_file():
        for line in tsv_path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            tsv_target, _module, _ex = line.split("\t")
            target_by_short[tsv_target.rsplit(".", 1)[-1]] = tsv_target

    resolved_target: str | None = target_by_short.get(name)
    if resolved_target is None:
        target_txt = repo_root / Path(rel_posix).parent / "target.txt"
        if target_txt.is_file():
            resolved_target = target_txt.read_text(encoding="utf-8").strip()
    if not resolved_target:
        raise ConflictError(f"{rel_posix}: no registered theorem target found for {name!r}")

    expected_ns = resolved_target.rsplit(".", 1)[0] if "." in resolved_target else ""
    headings_path = repo_root / "engine/validation/arta-engine/modules" / name / "headings.json"
    if headings_path.is_file():
        headings_data = json.loads(headings_path.read_text(encoding="utf-8"))
        if isinstance(headings_data, list):
            for row in headings_data:
                if isinstance(row, dict) and isinstance(row.get("reserve"), list):
                    expected_ns = ".".join(str(part) for part in row["reserve"])
                    break
    return resolved_target, expected_ns, "Axler2024", expected_missing_noun


def derive_printed_from_manuscript(
    printed_bytes: bytes,
    *,
    manuscript_bytes: bytes,
    manuscript_edits: Sequence[DotEdit],
    manuscript_regions: Sequence[SentenceRegion] | None = None,
    file: str = "printed.arta",
) -> MigrationPlan:
    """Derive period-free `printed.arta` SOLELY from its matching indexed manuscript prefix."""
    if not manuscript_bytes.startswith(printed_bytes):
        raise ConflictError(f"{file}: printed.arta is not an exact prefix of its indexed manuscript")
    tail = manuscript_bytes[len(printed_bytes):]
    if not (tail == b"Proof" or tail.startswith((b"Proof\n", b"Proof\r\n", b"Proof of "))):
        raise ConflictError(
            f"{file}: printed.arta does not end immediately before `Proof` / `Proof of` in its manuscript"
        )
    if manuscript_regions is None and manuscript_edits:
        raise ConflictError(f"{file}: manuscript_regions are required to preserve printed sentence counts")

    printed_len = len(printed_bytes)
    printed_edits: list[DotEdit] = []
    for edit in manuscript_edits:
        if edit.dot_offset >= printed_len or edit.end_byte > printed_len:
            raise ConflictError(
                f"{file}: indexed manuscript edit at byte {edit.dot_offset} lies outside printed prefix {printed_len}"
            )
        printed_edits.append(
            DotEdit(
                file=file,
                kind=edit.kind,
                start_byte=edit.start_byte,
                end_byte=edit.end_byte,
                dot_offset=edit.dot_offset,
                line=edit.line,
            )
        )

    printed_regions: list[SentenceRegion] = []
    for region in manuscript_regions or ():
        if region.end_byte > printed_len:
            raise ConflictError(
                f"{file}: indexed manuscript region [{region.start_byte}, {region.end_byte}) "
                f"lies outside printed prefix {printed_len}"
            )
        printed_regions.append(
            SentenceRegion(
                file=file,
                kind=region.kind,
                open_col=region.open_col,
                start_byte=region.start_byte,
                end_byte=region.end_byte,
                code_end_byte=region.code_end_byte,
                layout_stop_byte=min(region.layout_stop_byte, printed_len),
                dot_offset=region.dot_offset,
                line=region.line,
            )
        )

    rewritten_printed = period_rewriter.rewrite(printed_bytes, printed_edits)
    rewritten_ms = period_rewriter.rewrite(manuscript_bytes, manuscript_edits)
    if not rewritten_ms.startswith(rewritten_printed):
        raise ConflictError(f"{file}: converted printed.arta is not a prefix of converted manuscript")
    if period_rewriter.restore_bytes(rewritten_printed, printed_edits) != printed_bytes:
        raise ConflictError(f"{file}: printed.arta byte restoration failed")

    return MigrationPlan(
        file=file,
        family="engine_printed",
        original_bytes=printed_bytes,
        rewritten_bytes=rewritten_printed,
        regions=tuple(printed_regions),
        edits=tuple(printed_edits),
    )


def plan_engine_heading_page(page: bytes, *, file: str) -> MigrationPlan:
    """Plan the removal of the statement periods from an engine page that holds only a theorem's heading.

    `plan_engine_submitted_page` refuses such a page (`printed.arta`), since it opens no chapter. The page
    is the start of its manuscript, so it is read as one. A statement sentence without its period is refused.
    """
    manuscript = page + b"Proof\n"
    plan = convert_periods.analyze_bytes(manuscript, file=file, mode="manuscript")
    if plan.flags:
        raise ConflictError(f"{file}: line {plan.flags[0].line}: {plan.flags[0].reason}")
    return derive_printed_from_manuscript(
        page,
        manuscript_bytes=manuscript,
        manuscript_edits=plan.edits,
        manuscript_regions=plan.regions,
        file=file,
    )


def plan_legacy_ch6a(ch6a_bytes: bytes, *, file: str = "engine/Corpus/Axler/Ch6A.lean") -> MigrationPlan:
    """Migrate legacy `engine/Corpus/Axler/Ch6A.lean` via Tool (b) (`--mode book`)."""
    plan_b = convert_periods.analyze_bytes(ch6a_bytes, file=file, mode="book")
    if plan_b.flags or plan_b.file_uncertain:
        reasons = "; ".join(f.format() for f in plan_b.flags)
        raise ConflictError(f"{file}: Tool (b) flagged legacy Ch6A: {reasons}")
    return MigrationPlan(
        file=file,
        family="legacy_ch6a",
        original_bytes=ch6a_bytes,
        rewritten_bytes=plan_b.rewritten_bytes,
        regions=plan_b.regions,
        edits=plan_b.edits,
    )


def verify_pilot_matches_ch6a(ch6a_bytes: bytes, pilot_bytes: bytes) -> None:
    """Confirm `pilot.arta`'s 8 lines remain byte-identical to lines 15,17,19,316,847-849,865 of Ch6A."""
    lines = ch6a_bytes.splitlines(keepends=True)
    if len(lines) < max(PILOT_CH6A_LINES):
        raise ConflictError(f"legacy Ch6A has only {len(lines)} lines; expected at least {max(PILOT_CH6A_LINES)}")
    assembled = b"".join(lines[line_no - 1] for line_no in PILOT_CH6A_LINES)
    if assembled != pilot_bytes:
        raise ConflictError("converted pilot.arta differs from lines 15,17,19,316,847-849,865 of legacy Ch6A")


_PAIRING_MODE_BY_FAMILY: dict[str, str] = {
    "lean_book": "book",
    "legacy_ch6a": "book",
    "indexed_manuscript": "manuscript",
    "engine_printed": "manuscript",
    "engine_submitted": "engine",
    "engine_context": "engine",
}


# Listed repository exceptions whose static period-free scan emits known flags
# (`open ... in`, `omit ... in`, `set_option ... in`, macro wrappers, or ambiguous string
# interpolation). Every other flag in migration is a refusal: the edits would go unconfirmed.
# Covers the six flagged files of the 199-file corpus sweep plus `ResourceControls.lean`
# (explicitly routed in `classify_family`).
PAIRING_FLAG_EXCEPTIONS: dict[str, frozenset[tuple[int, str, str]]] = {
    "checker/ArtaReader/Almanac/FiniteSets.lean": frozenset({
        (2308, "file", "ambiguous string interpolation at line 2308; publish with Lean parse trees"),
    }),
    "checker/ArtaReader/Almanac/FiniteSums.lean": frozenset({
        (2756, "block", "heading wrapped by preceding 'in' modifier"),
        (2768, "block", "heading wrapped by preceding 'in' modifier"),
    }),
    "checker/ArtaReader/Almanac/LinearSeparation.lean": frozenset({
        (151, "block", "heading wrapped by preceding 'in' modifier"),
        (374, "block", "heading wrapped by preceding 'in' modifier"),
        (400, "block", "heading wrapped by preceding 'in' modifier"),
    }),
    "checker/ArtaReader/Certify/ResourceControls.lean": frozenset({
        (32, "block", "heading wrapped by preceding macro command"),
        (83, "block", "heading wrapped by preceding macro command"),
    }),
    "checker/Corpus/Axler/Ch4.lean": frozenset({
        (49, "block", "heading wrapped by preceding 'in' modifier"),
        (56, "block", "heading wrapped by preceding 'in' modifier"),
        (77, "block", "heading wrapped by preceding 'in' modifier"),
        (1125, "block", "heading wrapped by preceding 'in' modifier"),
        (2244, "block", "heading wrapped by preceding 'in' modifier"),
    }),
    "checker/Corpus/OpenAIMath/F132Support/Labeling.lean": frozenset({
        (32, "block", "heading wrapped by preceding 'in' modifier"),
    }),
    "checker/Corpus/OpenAIMath/F132Support/LabelingEstimate.lean": frozenset({
        (68, "block", "heading wrapped by preceding 'in' modifier"),
    }),
}


def verify_plan_pairing(
    plan: MigrationPlan,
    *,
    post_regions_parser: Callable[[bytes, str, str], tuple[Sequence[SentenceRegion], Sequence[convert_periods.Flag]]] | None = None,
) -> bool:
    """Independently re-parse rewritten bytes and verify full sentence pairing via `period_rewriter`.

    Returns `True` when independent pairing succeeded, or `False` ONLY when every static-reader
    flag belongs to `PAIRING_FLAG_EXCEPTIONS[plan.file]` (leaving pairing unmeasured until the
    post-switch v0.4.2 reader parses the file). Raises `ConflictError` on any residual period,
    any unexempted flag, or any boundary/kind mismatch.
    """
    mode = _PAIRING_MODE_BY_FAMILY.get(plan.family)
    if mode is None:
        raise ConflictError(f"{plan.file}: unknown pairing family {plan.family!r}")
    if post_regions_parser is not None:
        new_regions, flags = post_regions_parser(plan.rewritten_bytes, plan.file, mode)
    else:
        new_regions, flags = convert_periods.read_period_free_regions(
            plan.rewritten_bytes, file=plan.file, mode=mode
        )
    if flags:
        residual_flags = [f for f in flags if "residual" in f.reason]
        if residual_flags:
            reasons = "; ".join(f.format() for f in residual_flags)
            raise ConflictError(f"{plan.file}: residual statement period detected after rewrite: {reasons}")
        allowed = PAIRING_FLAG_EXCEPTIONS.get(plan.file, frozenset())
        unexpected_flags = [
            f for f in flags if f.file != plan.file or (f.line, f.scope, f.reason) not in allowed
        ]
        if unexpected_flags:
            reasons = "; ".join(f.format() for f in unexpected_flags)
            raise ConflictError(
                f"{plan.file}: unexempted pairing flag(s) refuse migration: {reasons}"
            )
        # All flags match the listed repository exceptions; leave pairing unmeasured
        # for v0.4.2's post-switch Lean parser to verify.
        return False

    period_rewriter.verify_sentence_pairing(
        plan.original_bytes,
        plan.rewritten_bytes,
        plan.regions,
        new_regions,
        plan.edits,
    )
    return True


def _validate_residuals_by_file(
    plans: Sequence[MigrationPlan],
    residuals_by_file: Mapping[str, int] | None,
) -> None:
    """Verify supplied post-switch residual counts cover every planned file before publication."""
    if residuals_by_file is None:
        return
    for plan in plans:
        if plan.file not in residuals_by_file:
            raise ConflictError(f"{plan.family}: missing measured residual counts for {plan.file}")
        count = residuals_by_file[plan.file]
        if not _is_strict_int(count) or count < 0:
            raise ConflictError(
                f"{plan.family}: invalid residual count {count!r} for {plan.file}"
            )


def summarize_by_family(
    plans: Sequence[MigrationPlan],
    *,
    apply_stats_by_family: Mapping[str, ApplyStats] | None = None,
    residuals_by_file: Mapping[str, int] | None = None,
    pairing_verified_by_file: Mapping[str, bool] | None = None,
) -> tuple[FamilyReport, ...]:
    """Summarize files, sentences, removals, residuals, pairing, and writes per family.

    Leaves `residuals=None` (unmeasured) unless `residuals_by_file` supplies measured post-switch
    residual counts for every file in the family.
    """
    _validate_residuals_by_file(plans, residuals_by_file)
    grouped: dict[str, list[MigrationPlan]] = {}
    for plan in plans:
        grouped.setdefault(plan.family, []).append(plan)

    reports: list[FamilyReport] = []
    for family in sorted(grouped):
        items = grouped[family]
        stats = (apply_stats_by_family or {}).get(family)
        residuals: int | None
        if residuals_by_file is None:
            residuals = None
        else:
            residuals = sum(residuals_by_file[p.file] for p in items)
        if pairing_verified_by_file is None:
            p_verified = 0
            p_unmeasured = len(items)
        else:
            p_verified = sum(1 for p in items if pairing_verified_by_file.get(p.file, False))
            p_unmeasured = len(items) - p_verified
        reports.append(
            FamilyReport(
                family=family,
                files=len(items),
                sentences=sum(len(p.regions) for p in items),
                removals=sum(len(p.edits) for p in items),
                residuals=residuals,
                written=stats.written if stats is not None else 0,
                skipped_identical=stats.skipped_identical if stats is not None else 0,
                pairing_verified=p_verified,
                pairing_unmeasured=p_unmeasured,
            )
        )
    return tuple(reports)


def apply_plans(
    plans: Sequence[tuple[Path, Path, MigrationPlan]],
    *,
    out_root: Path | None = None,
) -> ApplyStats:
    """Create absent repository migration outputs exclusively via `scripts.publish`."""
    outputs = [
        PlannedOutput(src_path=src, dst_path=dst, original_bytes=plan.original_bytes, target_bytes=plan.rewritten_bytes)
        for src, dst, plan in plans
    ]
    return period_rewriter.apply_outputs(outputs, out_root=out_root)


def resolve_manuscript_target(repo_root: Path, rel_posix: str) -> tuple[str, str]:
    """Resolve `(target, declaring_module)` for an indexed manuscript from repo indexes."""
    sibling_proof = _require_manuscript_original_sibling(repo_root, rel_posix)
    if sibling_proof is not None:
        return resolve_manuscript_target(repo_root, sibling_proof)

    tsv_path = repo_root / "checker/ArtaCore/Examples/release-theorems.tsv"
    by_target: dict[str, str] = {}
    by_example_dir: dict[str, tuple[str, str]] = {}
    if tsv_path.is_file():
        for line in tsv_path.read_text(encoding="utf-8").splitlines():
            stripped = line.strip()
            if not stripped or stripped.startswith("#"):
                continue
            target, module, example_dir = stripped.split("\t")
            by_target[target] = module
            by_example_dir[example_dir] = (target, module)

    # Matches checker/scripts/frozen_corpus.py:115 and release-theorems.tsv:12.
    if rel_posix == "checker/manuscripts/worked-6.28.arta.lean":
        worked_target = "Corpus.Axler.orthonormal_length_dim"
        module = by_target.get(worked_target, "Corpus.Axler.Ch6B")
        return (worked_target, module)

    published = _load_published_texts(repo_root)
    if rel_posix in published:
        pub_mode, pub_target = published[rel_posix]
        if pub_mode == "M" and pub_target in by_target:
            return (pub_target, by_target[pub_target])

    if rel_posix in ("checker/starters/zero_smul.arta", "checker/fixtures/ChangedHeading.arta"):
        default_target = "Corpus.Axler.zero_smul"
        return (default_target, by_target.get(default_target, "Corpus.Axler.Ch1B"))

    if not tsv_path.is_file():
        raise ConflictError(f"missing theorem index {tsv_path}")
    for example_dir, pair in by_example_dir.items():
        if rel_posix == f"checker/manuscripts/{example_dir}/proof.arta.lean":
            return pair
    raise ConflictError(f"{rel_posix}: indexed manuscript has no target entry in {tsv_path}")


def resolve_explicit_input(raw_arg: str, repo_root: Path) -> tuple[Path, str, str]:
    """Resolve one explicit repository input path, refusing missing files, symlinks, and unknown families."""
    arg_path = Path(raw_arg)
    if arg_path.is_absolute():
        src_path = arg_path
    else:
        cwd_candidate = Path.cwd() / arg_path
        repo_candidate = repo_root / arg_path
        if cwd_candidate.exists() or cwd_candidate.is_symlink():
            src_path = cwd_candidate
        elif repo_candidate.exists() or repo_candidate.is_symlink():
            src_path = repo_candidate
        else:
            raise ConflictError(f"{raw_arg}: input file does not exist")

    if src_path.is_symlink():
        raise ConflictError(f"{src_path}: symlinks are refused in source paths")
    if not src_path.exists():
        raise ConflictError(f"{raw_arg}: input file does not exist")
    if not src_path.is_file():
        raise ConflictError(f"{src_path}: explicit input must be a regular file")

    repo_resolved = repo_root.resolve()
    src_resolved = src_path.resolve()
    try:
        rel_path = src_resolved.relative_to(repo_resolved)
    except ValueError as exc:
        raise ConflictError(f"{src_path}: input lies outside repository root {repo_root}") from exc

    rel_posix = rel_path.as_posix()
    family = classify_family(rel_path, repo_root=repo_root)
    return src_path, rel_posix, family


def _lean_run_env(lean_path: str | None) -> dict[str, str] | None:
    effective = lean_path or os.environ.get("ARTA_MIGRATE_LEAN_PATH")
    if not effective:
        return None
    env = git_environment()
    env["LEAN_PATH"] = effective
    return env


def _default_engine_bin(repo_root: Path, explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit
    env_bin = os.environ.get("ARTA_ENGINE_BIN")
    if env_bin:
        return Path(env_bin)
    local_bin = repo_root / "engine/.cache/arta-runtime/arta"
    if local_bin.is_file():
        return local_bin
    raise ConflictError(
        "engine submission confirmation requires the pre-switch `arta` binary "
        "(pass --engine-bin PATH or set ARTA_ENGINE_BIN)"
    )


def migrate_inputs(
    input_args: Sequence[str],
    out_root: Path,
    *,
    apply: bool = False,
    repo_root: Path | None = None,
    checker_root: Path | None = None,
    lean_path: str | None = None,
    engine_bin: Path | None = None,
    confirm_source_shape: Callable[[bytes], None] | None = None,
    residuals_by_file: Mapping[str, int] | None = None,
) -> tuple[tuple[MigrationPlan, ...], tuple[FamilyReport, ...], ApplyStats | None]:
    """Plan, confirm, pair-verify, summarize, and optionally apply explicit repository inputs."""
    if not input_args:
        raise ConflictError("at least one explicit repository input is required")

    resolved_repo = (repo_root or REPO_ROOT).resolve()
    resolved_checker = (checker_root or (resolved_repo / "checker")).resolve()

    if out_root.is_symlink():
        raise ConflictError(f"{out_root}: destination cannot be a symlink")

    # Resolve all explicit inputs and verify SRC/OUT separation and absent OUT BEFORE any parser runs.
    resolved_inputs: list[tuple[Path, str, str]] = []
    seen_rel: set[str] = set()
    for arg in input_args:
        src_path, rel_posix, family = resolve_explicit_input(arg, resolved_repo)
        if rel_posix in seen_rel:
            raise ConflictError(f"{rel_posix}: duplicate explicit input")
        seen_rel.add(rel_posix)
        dst_path = out_root / rel_posix
        period_rewriter.ensure_separate_paths(src_path, out_root)
        period_rewriter.ensure_separate_paths(src_path, dst_path)
        resolved_inputs.append((src_path, rel_posix, family))
    try:
        publish.preflight_absent_path(
            out_root,
            protected_sources=[src for src, _, _ in resolved_inputs],
        )
    except publish.PublishError as exc:
        raise ConflictError(str(exc)) from exc

    printed_pairs_by_rel: dict[str, EnginePrintedPair] | None = None
    planned_triples: list[tuple[Path, Path, MigrationPlan]] = []
    pairing_verified_by_file: dict[str, bool] = {}

    for src_path, rel_posix, family in resolved_inputs:
        dst_path = out_root / rel_posix
        raw = src_path.read_bytes()
        if family == "lean_book":
            trees_ndjson = run_parse_trees(
                src_path, checker_root=resolved_checker, lean_path=lean_path
            )
            plan = plan_lean_from_parse_trees(raw, trees_ndjson, file=rel_posix, family="lean_book")
        elif family == "indexed_manuscript":
            target, module = resolve_manuscript_target(resolved_repo, rel_posix)
            trees_ndjson = run_heading_prefix_tree(
                src_path, target, module, checker_root=resolved_checker, lean_path=lean_path
            )
            plan = plan_lean_from_parse_trees(raw, trees_ndjson, file=rel_posix, family="indexed_manuscript")
        elif family == "engine_printed":
            if printed_pairs_by_rel is None:
                pairs = load_engine_printed_pairs(resolved_repo)
                printed_pairs_by_rel = {
                    p.printed_path.resolve().relative_to(resolved_repo).as_posix(): p
                    for p in pairs
                }
            pair = printed_pairs_by_rel.get(rel_posix)
            if pair is None:
                raise ConflictError(f"{rel_posix}: printed.arta has no registered pair in book.json")
            ms_bytes = pair.manuscript_path.read_bytes()
            ms_rel = pair.manuscript_path.resolve().relative_to(resolved_repo).as_posix()
            ms_trees = run_heading_prefix_tree(
                pair.manuscript_path,
                pair.target,
                pair.module,
                checker_root=resolved_checker,
                lean_path=lean_path,
            )
            ms_plan = plan_lean_from_parse_trees(
                ms_bytes, ms_trees, file=ms_rel, family="indexed_manuscript"
            )
            plan = derive_printed_from_manuscript(
                raw,
                manuscript_bytes=ms_bytes,
                manuscript_edits=ms_plan.edits,
                manuscript_regions=ms_plan.regions,
                file=rel_posix,
            )
        elif family == "engine_submitted":
            target, expected_ns, expected_src, expected_missing_noun = resolve_engine_submission_context(
                resolved_repo, rel_posix
            )
            confirmer = confirm_source_shape or make_old_engine_confirmer(
                engine_bin=_default_engine_bin(resolved_repo, engine_bin),
                target=target,
                expected_missing_noun=expected_missing_noun,
            )
            plan = plan_engine_submitted_page(
                raw,
                file=rel_posix,
                expected_namespace=expected_ns,
                expected_source=expected_src,
                confirm_source_shape=confirmer,
            )
        elif family == "engine_context":
            stmt_path = src_path.with_name("statement.arta")
            if stmt_path.is_symlink() or not stmt_path.is_file():
                raise ConflictError(
                    f"{rel_posix}: paired complete submitted page {stmt_path} not found for context derivation"
                )
            stmt_bytes = stmt_path.read_bytes()
            stmt_rel = stmt_path.resolve().relative_to(resolved_repo).as_posix()
            target, expected_ns, expected_src, expected_missing_noun = resolve_engine_submission_context(
                resolved_repo, stmt_rel
            )
            confirmer = confirm_source_shape or make_old_engine_confirmer(
                engine_bin=_default_engine_bin(resolved_repo, engine_bin),
                target=target,
                expected_missing_noun=expected_missing_noun,
            )
            stmt_plan = plan_engine_submitted_page(
                stmt_bytes,
                file=stmt_rel,
                expected_namespace=expected_ns,
                expected_source=expected_src,
                confirm_source_shape=confirmer,
            )
            plan = derive_engine_context(
                raw,
                statement_bytes=stmt_bytes,
                statement_plan=stmt_plan,
                file=rel_posix,
            )
        elif family == "legacy_ch6a":
            plan = plan_legacy_ch6a(raw, file=rel_posix)
        else:
            raise ConflictError(f"{rel_posix}: unsupported family {family!r}")

        if plan.original_bytes != raw:
            raise ConflictError(f"{rel_posix}: planned original_bytes disagrees with read source bytes")
        period_rewriter.verify_only_period_bytes_removed(raw, plan.rewritten_bytes, label=rel_posix)
        pairing_verified_by_file[plan.file] = verify_plan_pairing(plan)
        planned_triples.append((src_path, dst_path, plan))

    # Validate supplied residual counts and output disjointness across the whole batch BEFORE writing a byte.
    plans_tuple = tuple(plan for _, _, plan in planned_triples)
    _validate_residuals_by_file(plans_tuple, residuals_by_file)
    all_outputs = [
        PlannedOutput(src, dst, plan.original_bytes, plan.rewritten_bytes)
        for src, dst, plan in planned_triples
    ]
    period_rewriter.ensure_disjoint_outputs(all_outputs, out_root=out_root)

    apply_stats: ApplyStats | None = None
    stats_by_family: dict[str, ApplyStats] | None = None
    if apply:
        apply_stats = apply_plans(planned_triples, out_root=out_root)
        written_set = set(apply_stats.written_paths)
        skipped_set = set(apply_stats.skipped_paths)
        per_fam_written: dict[str, int] = {}
        per_fam_skipped: dict[str, int] = {}
        per_fam_total: dict[str, int] = {}
        for _, dst_path, plan in planned_triples:
            fam = plan.family
            per_fam_total[fam] = per_fam_total.get(fam, 0) + 1
            if dst_path in written_set:
                per_fam_written[fam] = per_fam_written.get(fam, 0) + 1
            if dst_path in skipped_set:
                per_fam_skipped[fam] = per_fam_skipped.get(fam, 0) + 1
        stats_by_family = {
            fam: ApplyStats(
                written=per_fam_written.get(fam, 0),
                skipped_identical=per_fam_skipped.get(fam, 0),
                total=tot,
            )
            for fam, tot in per_fam_total.items()
        }

    reports = summarize_by_family(
        plans_tuple,
        apply_stats_by_family=stats_by_family,
        residuals_by_file=residuals_by_file,
        pairing_verified_by_file=pairing_verified_by_file,
    )
    return plans_tuple, reports, apply_stats


def _help_text() -> str:
    return (
        f"usage: {USAGE_LINE}\n"
        "Use -- before a path beginning with '-'.\n\n"
        "Pre-switch one-time repository migrator (Tool a, internal).\n"
        "Previews edits for explicit repository inputs by default; pass --apply to create\n"
        "an absent destination tree OUT exclusively.\n"
        "Unknown input families, missing files, symlinks, existing OUT, and overlapping SRC/OUT are refused.\n"
    )


def _parse_args(
    argv: Sequence[str],
) -> tuple[bool, bool, bool, Path | None, str | None, Path | None, list[str], str]:
    operands: list[str] = []
    help_requested = False
    apply = False
    as_json = False
    repo_root: Path | None = None
    lean_path: str | None = None
    engine_bin: Path | None = None
    seen_flags: set[str] = set()
    i = 0
    n = len(argv)
    while i < n:
        arg = argv[i]
        i += 1
        if arg == "--":
            operands.extend(argv[i:])
            break
        if arg in ("--help", "-h"):
            help_requested = True
            continue
        if arg == "--apply":
            if "--apply" in seen_flags:
                raise ValueError("duplicate flag --apply")
            seen_flags.add("--apply")
            apply = True
            continue
        if arg == "--json":
            if "--json" in seen_flags:
                raise ValueError("duplicate flag --json")
            seen_flags.add("--json")
            as_json = True
            continue
        if arg == "--repo-root" or arg.startswith("--repo-root="):
            if "--repo-root" in seen_flags:
                raise ValueError("duplicate flag --repo-root")
            seen_flags.add("--repo-root")
            if arg.startswith("--repo-root="):
                val = arg.split("=", 1)[1]
                if not val:
                    raise ValueError("--repo-root needs a value")
            else:
                if i >= n or not argv[i] or argv[i].startswith("-"):
                    raise ValueError("--repo-root needs a value")
                val = argv[i]
                i += 1
            repo_root = Path(val)
            continue
        if arg == "--lean-path" or arg.startswith("--lean-path="):
            if "--lean-path" in seen_flags:
                raise ValueError("duplicate flag --lean-path")
            seen_flags.add("--lean-path")
            if arg.startswith("--lean-path="):
                val = arg.split("=", 1)[1]
                if not val:
                    raise ValueError("--lean-path needs a value")
            else:
                if i >= n or not argv[i] or argv[i].startswith("-"):
                    raise ValueError("--lean-path needs a value")
                val = argv[i]
                i += 1
            lean_path = val
            continue
        if arg == "--engine-bin" or arg.startswith("--engine-bin="):
            if "--engine-bin" in seen_flags:
                raise ValueError("duplicate flag --engine-bin")
            seen_flags.add("--engine-bin")
            if arg.startswith("--engine-bin="):
                val = arg.split("=", 1)[1]
                if not val:
                    raise ValueError("--engine-bin needs a value")
            else:
                if i >= n or not argv[i] or argv[i].startswith("-"):
                    raise ValueError("--engine-bin needs a value")
                val = argv[i]
                i += 1
            engine_bin = Path(val)
            continue
        if arg.startswith("-") and arg != "-":
            raise ValueError(f"unknown flag {arg}")
        operands.append(arg)

    if help_requested:
        return True, apply, as_json, repo_root, lean_path, engine_bin, [], ""
    if len(operands) < 2:
        raise ValueError("expected at least one INPUT followed by OUT")
    return False, apply, as_json, repo_root, lean_path, engine_bin, operands[:-1], operands[-1]


def main(argv: Sequence[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    try:
        help_requested, apply, as_json, repo_root, lean_path, engine_bin, inputs, out_str = _parse_args(args)
    except ValueError as exc:
        print(f"usage: {USAGE_LINE}", file=sys.stderr)
        print(f"migrate_repo_periods: {exc}", file=sys.stderr)
        return EXIT_USAGE

    if help_requested:
        print(_help_text(), end="")
        return EXIT_OK

    try:
        plans, reports, apply_stats = migrate_inputs(
            inputs,
            Path(out_str),
            apply=apply,
            repo_root=repo_root,
            lean_path=lean_path,
            engine_bin=engine_bin,
        )
    except (ConflictError, publish.PublishError, OSError) as exc:
        print(f"migrate_repo_periods: {exc}", file=sys.stderr)
        return EXIT_IO_OR_CONFLICT

    if as_json:
        payload = {
            "mode": "apply" if apply else "preview",
            "families": [
                {
                    "family": r.family,
                    "files": r.files,
                    "sentences": r.sentences,
                    "removals": r.removals,
                    "residuals": r.residuals,
                    "pairing_verified": r.pairing_verified,
                    "pairing_unmeasured": r.pairing_unmeasured,
                    "written": r.written,
                    "skipped_identical": r.skipped_identical,
                }
                for r in reports
            ],
            "files": [
                {
                    "file": p.file,
                    "family": p.family,
                    "sentences": len(p.regions),
                    "removals": len(p.edits),
                    "edits": [
                        {
                            "kind": e.kind,
                            "start_byte": e.start_byte,
                            "end_byte": e.end_byte,
                            "dot_offset": e.dot_offset,
                            "line": e.line,
                        }
                        for e in p.edits
                    ],
                }
                for p in plans
            ],
        }
        print(json.dumps(payload, sort_keys=True))
    else:
        verb = "applied" if apply and apply_stats is not None else "preview"
        for r in reports:
            res_str = "unmeasured" if r.residuals is None else str(r.residuals)
            print(
                f"{verb}: family={r.family} files={r.files} sentences={r.sentences} "
                f"removals={r.removals} residuals={res_str} "
                f"pairing_verified={r.pairing_verified} pairing_unmeasured={r.pairing_unmeasured} "
                f"written={r.written} skipped_identical={r.skipped_identical}"
            )
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main())
