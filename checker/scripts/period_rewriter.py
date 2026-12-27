"""Shared offline byte rewriter, BOM/CRLF offset map, sentence pairing, and create-only output.

Used by both Tool (a) (`scripts.migrate_repo_periods`, pre-switch repository migrator) and
Tool (b) (`scripts.convert_periods`, repository-only text period remover).
Standard library only so it runs under `python3 -I` with no external dependencies.
All filesystem writes route exclusively through `scripts.publish`, which never replaces a file.
"""
from __future__ import annotations

from bisect import bisect_left
from collections.abc import Sequence
from dataclasses import dataclass
import os
from pathlib import Path
import stat

from scripts import publish


UTF8_BOM = b"\xef\xbb\xbf"


class ConflictError(ValueError):
    """Raised when edits, boundaries, destinations, or filesystem invariants conflict."""


@dataclass(frozen=True)
class SentenceRegion:
    """One authored statement sentence and its verified raw UTF-8 byte bounds."""

    file: str
    kind: str
    open_col: int
    start_byte: int
    end_byte: int
    code_end_byte: int
    layout_stop_byte: int
    dot_offset: int | None
    line: int


@dataclass(frozen=True)
class DotEdit:
    """One verified single-byte ASCII period deletion inside an original sentence range."""

    file: str
    kind: str
    start_byte: int
    end_byte: int
    dot_offset: int
    line: int


@dataclass(frozen=True)
class NormalizedSource:
    """Exact bijection between original raw bytes (with BOM/CRLF) and kept UTF-8 text (LF)."""

    raw: bytes
    has_bom: bool
    kept_bytes: bytes
    text: str
    char_to_raw_byte: tuple[int, ...]
    char_to_kept_byte: tuple[int, ...]
    kept_byte_to_raw: tuple[int, ...]
    line_start_raw_bytes: tuple[int, ...]

    def kept_byte_to_raw_byte(self, kept_offset: int) -> int:
        if kept_offset < 0 or kept_offset > len(self.kept_bytes):
            raise ConflictError(
                f"kept byte offset {kept_offset} out of range 0..{len(self.kept_bytes)}"
            )
        return self.kept_byte_to_raw[kept_offset]

    def raw_byte_to_line(self, raw_offset: int) -> int:
        if raw_offset < 0 or raw_offset > len(self.raw):
            raise ConflictError(
                f"raw byte offset {raw_offset} out of range 0..{len(self.raw)}"
            )
        # bisect_right equivalent using bisect_left(raw_offset + 1):
        # line_start_raw_bytes[0] is the start of line 1 (0 or 3 after BOM).
        idx = bisect_left(self.line_start_raw_bytes, raw_offset + 1)
        return max(1, idx)


def normalize_bytes(raw: bytes) -> NormalizedSource:
    """Decode UTF-8, strip at most one leading UTF-8 BOM, normalize CRLF to LF, and map offsets."""
    has_bom = raw.startswith(UTF8_BOM)
    start = len(UTF8_BOM) if has_bom else 0
    kept_buf = bytearray()
    kept_to_raw: list[int] = []
    line_starts: list[int] = [start]

    pos = start
    n = len(raw)
    while pos < n:
        b = raw[pos]
        if b == 0x0D and pos + 1 < n and raw[pos + 1] == 0x0A:
            # Map normalized '\n' to the '\r' raw position so any dot immediately before
            # '\r\n' keeps its exact raw byte offset before '\r', and '\r\n' stays intact.
            kept_to_raw.append(pos)
            kept_buf.append(0x0A)
            pos += 2
            line_starts.append(pos)
        else:
            kept_to_raw.append(pos)
            kept_buf.append(b)
            pos += 1
            if b == 0x0A:
                line_starts.append(pos)
    kept_to_raw.append(n)

    kept_bytes = bytes(kept_buf)
    try:
        text = kept_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ConflictError(f"invalid UTF-8 source: {exc}") from exc

    char_to_kept: list[int] = []
    char_to_raw: list[int] = []
    kpos = 0
    for ch in text:
        char_to_kept.append(kpos)
        char_to_raw.append(kept_to_raw[kpos])
        kpos += len(ch.encode("utf-8"))
    char_to_kept.append(kpos)
    char_to_raw.append(kept_to_raw[kpos])

    return NormalizedSource(
        raw=raw,
        has_bom=has_bom,
        kept_bytes=kept_bytes,
        text=text,
        char_to_raw_byte=tuple(char_to_raw),
        char_to_kept_byte=tuple(char_to_kept),
        kept_byte_to_raw=tuple(kept_to_raw),
        line_start_raw_bytes=tuple(line_starts),
    )


def verify_only_period_bytes_removed(
    original: bytes,
    candidate: bytes,
    *,
    label: str = "<output>",
) -> None:
    """Confirm `candidate` is `original` with only ASCII '.' (0x2E) bytes removed, else raise ConflictError."""
    if not isinstance(original, bytes) or not isinstance(candidate, bytes):
        raise ConflictError(f"{label}: expected bytes for original and output")
    n = len(original)
    m = len(candidate)
    if m > n:
        raise ConflictError(
            f"{label}: output ({m} bytes) is longer than input ({n} bytes); "
            "only ASCII period removals are permitted"
        )
    i = 0
    j = 0
    while i < n and j < m:
        if original[i] == candidate[j]:
            i += 1
            j += 1
        elif original[i] == 0x2E:
            i += 1
        else:
            raise ConflictError(
                f"{label}: output differs from input at input byte {i} (output byte {j}): "
                f"expected 0x{original[i]:02x} or removed '.', found 0x{candidate[j]:02x}"
            )
    while i < n:
        if original[i] != 0x2E:
            raise ConflictError(
                f"{label}: output omits non-period input byte 0x{original[i]:02x} at input byte {i}"
            )
        i += 1
    if j != m:
        raise ConflictError(
            f"{label}: output contains unexpected byte 0x{candidate[j]:02x} at output byte {j}"
        )


def rewrite(original: bytes, edits: Sequence[DotEdit]) -> bytes:
    """Delete each verified unique ASCII period byte in linear time, preserving all other bytes."""
    n = len(original)
    out = bytearray()
    cursor = 0
    prev_dot = -1
    for edit in edits:
        if edit.start_byte < 0 or edit.end_byte > n or edit.start_byte > edit.end_byte:
            raise ConflictError(
                f"{edit.file}:{edit.line}: sentence range [{edit.start_byte}, {edit.end_byte}) "
                f"outside file length {n}"
            )
        dot = edit.dot_offset
        if dot < edit.start_byte or dot >= edit.end_byte:
            raise ConflictError(
                f"{edit.file}:{edit.line}: dot offset {dot} outside sentence range "
                f"[{edit.start_byte}, {edit.end_byte})"
            )
        if dot <= prev_dot:
            raise ConflictError(
                f"{edit.file}:{edit.line}: edits must be strictly ordered and unique "
                f"(offset {dot} after {prev_dot})"
            )
        if original[dot:dot + 1] != b".":
            found = original[dot:dot + 1]
            raise ConflictError(
                f"{edit.file}:{edit.line}: expected ASCII '.' at byte {dot}, found {found!r}"
            )
        out.extend(original[cursor:dot])
        cursor = dot + 1
        prev_dot = dot
    out.extend(original[cursor:])
    rewritten = bytes(out)
    label = edits[0].file if edits else "<rewrite>"
    verify_only_period_bytes_removed(original, rewritten, label=label)
    return rewritten


def restore_bytes(rewritten: bytes, edits: Sequence[DotEdit]) -> bytes:
    """Re-insert each deleted ASCII '.' at its original offset to verify lossless byte restoration."""
    out = bytearray()
    rw_cursor = 0
    prev_dot = -1
    for deleted_so_far, edit in enumerate(edits):
        dot = edit.dot_offset
        if dot <= prev_dot:
            raise ConflictError(f"{edit.file}:{edit.line}: unordered edit offset {dot}")
        rw_pos = dot - deleted_so_far
        if rw_pos < rw_cursor or rw_pos > len(rewritten):
            raise ConflictError(
                f"{edit.file}:{edit.line}: cannot restore byte {dot} from rewritten length {len(rewritten)}"
            )
        out.extend(rewritten[rw_cursor:rw_pos])
        out.append(0x2E)  # ASCII '.'
        rw_cursor = rw_pos
        prev_dot = dot
    out.extend(rewritten[rw_cursor:])
    return bytes(out)


def verify_sentence_pairing(
    original: bytes,
    rewritten: bytes,
    old_regions: Sequence[SentenceRegion],
    new_regions: Sequence[SentenceRegion],
    edits: Sequence[DotEdit],
) -> None:
    """Pair sentences by file, kind, all shifted endpoints, and rewritten text; verify byte restoration.

    Requires every edit to belong to a single sentence region's terminator at `code_end_byte - 1`
    (rejecting rogue edits outside regions such as trailing comments), and checks shifted
    `start_byte`, `code_end_byte`, `end_byte`, `layout_stop_byte`, `open_col`, and `dot_offset`.
    """
    if restore_bytes(rewritten, edits) != original:
        raise ConflictError("byte restoration failed: re-inserting deleted periods did not match original")
    if len(old_regions) != len(new_regions):
        raise ConflictError(
            f"sentence count changed: {len(old_regions)} before vs {len(new_regions)} after"
        )
    dot_offsets = [e.dot_offset for e in edits]
    if dot_offsets != sorted(dot_offsets) or len(dot_offsets) != len(set(dot_offsets)):
        raise ConflictError("edits must have strictly increasing unique dot offsets")

    # Validate region ordering/bounds and match every edit to its owning sentence region.
    prev_end = -1
    edits_by_region: list[list[DotEdit]] = [[] for _ in old_regions]
    matched_edit_indices: set[int] = set()
    for r_idx, old_r in enumerate(old_regions):
        if (
            old_r.start_byte < 0
            or old_r.start_byte >= old_r.code_end_byte
            or old_r.code_end_byte > old_r.end_byte
            or old_r.end_byte > old_r.layout_stop_byte
            or old_r.layout_stop_byte > len(original)
        ):
            raise ConflictError(
                f"{old_r.file}:{old_r.line}: invalid region bounds "
                f"start={old_r.start_byte} code_end={old_r.code_end_byte} "
                f"end={old_r.end_byte} layout_stop={old_r.layout_stop_byte}"
            )
        if old_r.start_byte < prev_end:
            raise ConflictError(
                f"{old_r.file}:{old_r.line}: overlapping or unordered regions "
                f"(start {old_r.start_byte} < previous end {prev_end})"
            )
        prev_end = old_r.end_byte
        for e_idx, edit in enumerate(edits):
            if old_r.start_byte <= edit.dot_offset < old_r.end_byte:
                if e_idx in matched_edit_indices:
                    raise ConflictError(
                        f"{edit.file}:{edit.line}: edit at byte {edit.dot_offset} matched multiple regions"
                    )
                matched_edit_indices.add(e_idx)
                edits_by_region[r_idx].append(edit)

    if len(matched_edit_indices) != len(edits):
        unmatched = [edits[i] for i in range(len(edits)) if i not in matched_edit_indices]
        first_bad = unmatched[0]
        raise ConflictError(
            f"{first_bad.file}:{first_bad.line}: edit at byte {first_bad.dot_offset} "
            "does not belong to any sentence region"
        )

    for r_idx, (old_r, new_r) in enumerate(zip(old_regions, new_regions)):
        if old_r.file != new_r.file:
            raise ConflictError(f"paired sentence file mismatch: {old_r.file!r} vs {new_r.file!r}")
        if old_r.kind != new_r.kind:
            raise ConflictError(
                f"{old_r.file}:{old_r.line}: paired sentence kind mismatch: {old_r.kind!r} vs {new_r.kind!r}"
            )
        if old_r.open_col != new_r.open_col:
            raise ConflictError(
                f"{old_r.file}:{old_r.line}: paired open_col mismatch: {old_r.open_col} vs {new_r.open_col}"
            )
        if new_r.dot_offset is not None:
            raise ConflictError(
                f"{old_r.file}:{old_r.line}: post-conversion region still records dot_offset {new_r.dot_offset}"
            )

        region_edits = edits_by_region[r_idx]
        if old_r.dot_offset is None:
            if region_edits:
                raise ConflictError(
                    f"{old_r.file}:{old_r.line}: region has no dot_offset but matched {len(region_edits)} edits"
                )
        else:
            if len(region_edits) != 1:
                raise ConflictError(
                    f"{old_r.file}:{old_r.line}: expected exactly 1 edit for region terminator "
                    f"at byte {old_r.dot_offset}, found {len(region_edits)}"
                )
            ed = region_edits[0]
            if (
                ed.file != old_r.file
                or ed.kind != old_r.kind
                or ed.start_byte != old_r.start_byte
                or ed.end_byte != old_r.end_byte
                or ed.dot_offset != old_r.dot_offset
                or old_r.code_end_byte != ed.dot_offset + 1
            ):
                raise ConflictError(
                    f"{old_r.file}:{old_r.line}: edit at byte {ed.dot_offset} does not match region "
                    f"terminator metadata (expected dot={old_r.dot_offset}, code_end={old_r.code_end_byte})"
                )

        expected_start = old_r.start_byte - bisect_left(dot_offsets, old_r.start_byte)
        expected_code_end = old_r.code_end_byte - bisect_left(dot_offsets, old_r.code_end_byte)
        expected_end = old_r.end_byte - bisect_left(dot_offsets, old_r.end_byte)
        expected_layout_stop = old_r.layout_stop_byte - bisect_left(dot_offsets, old_r.layout_stop_byte)

        if new_r.start_byte != expected_start or new_r.end_byte != expected_end:
            raise ConflictError(
                f"{old_r.file}:{old_r.line}: shifted boundary mismatch: expected "
                f"[{expected_start}, {expected_end}), got [{new_r.start_byte}, {new_r.end_byte})"
            )
        if new_r.code_end_byte != expected_code_end:
            raise ConflictError(
                f"{old_r.file}:{old_r.line}: shifted code_end_byte mismatch: expected "
                f"{expected_code_end}, got {new_r.code_end_byte}"
            )
        if new_r.layout_stop_byte != expected_layout_stop:
            raise ConflictError(
                f"{old_r.file}:{old_r.line}: shifted layout_stop_byte mismatch: expected "
                f"{expected_layout_stop}, got {new_r.layout_stop_byte}"
            )

        # Re-apply only the region's edits to old_r's original slice and compare byte-for-byte.
        local_edits = [
            DotEdit(
                file=e.file,
                kind=e.kind,
                start_byte=0,
                end_byte=old_r.end_byte - old_r.start_byte,
                dot_offset=e.dot_offset - old_r.start_byte,
                line=e.line,
            )
            for e in region_edits
        ]
        expected_slice = rewrite(original[old_r.start_byte:old_r.end_byte], local_edits)
        actual_slice = rewritten[new_r.start_byte:new_r.end_byte]
        if actual_slice != expected_slice:
            raise ConflictError(
                f"{old_r.file}:{old_r.line}: paired sentence text mismatch after edit removal"
            )
        local_code_edits = [
            DotEdit(
                file=e.file,
                kind=e.kind,
                start_byte=0,
                end_byte=old_r.code_end_byte - old_r.start_byte,
                dot_offset=e.dot_offset - old_r.start_byte,
                line=e.line,
            )
            for e in region_edits
            if e.dot_offset < old_r.code_end_byte
        ]
        expected_code = rewrite(original[old_r.start_byte:old_r.code_end_byte], local_code_edits)
        actual_code = rewritten[new_r.start_byte:new_r.code_end_byte]
        if actual_code != expected_code:
            raise ConflictError(
                f"{old_r.file}:{old_r.line}: paired authored code slice mismatch after edit removal"
            )


@dataclass(frozen=True)
class PlannedOutput:
    """One regular file planned for atomic output in a separate destination."""

    src_path: Path
    dst_path: Path
    original_bytes: bytes
    target_bytes: bytes


@dataclass(frozen=True)
class ApplyStats:
    """Measured write counts for atomic application and idempotent repeats."""

    written: int
    skipped_identical: int
    total: int
    written_paths: tuple[Path, ...] = ()
    skipped_paths: tuple[Path, ...] = ()


def _stat_identity(path: Path) -> tuple[int, int] | None:
    """Return `(st_dev, st_ino)` for an existing filesystem entry (following symlinks), or None."""
    try:
        st = os.stat(path)
    except OSError:
        return None
    return (st.st_dev, st.st_ino)


def _ancestor_identities(path: Path) -> set[tuple[int, int]]:
    """Return `(st_dev, st_ino)` for `path` and every existing ancestor along its lexical and real chains."""
    ids: set[tuple[int, int]] = set()
    candidates: list[Path] = [Path(os.path.abspath(str(path)))]
    try:
        resolved = path.resolve()
        if resolved != candidates[0]:
            candidates.append(resolved)
    except OSError:
        pass
    for start in candidates:
        cur = start
        while True:
            ident = _stat_identity(cur)
            if ident is not None:
                ids.add(ident)
            parent = cur.parent
            if parent == cur:
                break
            cur = parent
    return ids


def _is_same_file_or_overlapping(src: Path, dst: Path) -> bool:
    """Compare root and ancestor filesystem identities in both directions (catching case aliases & links)."""
    src_id = _stat_identity(src)
    dst_id = _stat_identity(dst)
    if src_id is not None and dst_id is not None and src_id == dst_id:
        return True
    # Direction 1: dst is src or lies beneath src (even through case-only or linked ancestor aliases).
    if src_id is not None and src_id in _ancestor_identities(dst):
        return True
    # Direction 2: src is dst or lies beneath dst (even through case-only or linked ancestor aliases).
    if dst_id is not None and dst_id in _ancestor_identities(src):
        return True
    # Lexical fallback when neither path exists yet.
    src_res = src.resolve()
    dst_res = dst.resolve()
    if src_res == dst_res:
        return True
    if src.is_dir():
        try:
            dst_res.relative_to(src_res)
            return True
        except ValueError:
            pass
        try:
            src_res.relative_to(dst_res)
            return True
        except ValueError:
            pass
    return False


def ensure_separate_paths(src: Path, dst: Path) -> None:
    """Refuse same-file or overlapping SRC/OUT under any spelling (including case-folded aliases)."""
    if src.is_symlink():
        raise ConflictError(f"{src}: symlinks are refused in source paths")
    if dst.is_symlink():
        raise ConflictError(f"{dst}: symlinks are refused in destination paths")
    if _is_same_file_or_overlapping(src, dst):
        raise ConflictError(f"destination {dst} overlaps source {src}; write to a separate destination")


def _check_no_symlink_components(base: Path, target: Path) -> None:
    """Verify neither base nor any component from base down to target is a symlink or escapes base."""
    if base.is_symlink():
        raise ConflictError(f"{base}: destination base cannot be a symlink")
    rel = target.relative_to(base)
    current = base
    for part in rel.parts:
        if part in ("", ".", ".."):
            raise ConflictError(f"{target}: illegal relative path component {part!r}")
        current = current / part
        if current.is_symlink():
            raise ConflictError(f"{current}: symlinks are refused under destination {base}")


def ensure_disjoint_outputs(
    outputs: Sequence[PlannedOutput],
    *,
    out_root: Path | None = None,
) -> None:
    """Verify planned destinations are absent, disjoint from sources, and valid for create-only output."""
    all_src_ids: set[tuple[int, int]] = set()
    src_paths: list[Path] = []
    for item in outputs:
        if item.src_path.is_symlink():
            raise ConflictError(f"{item.src_path}: symlinks are refused in source paths")
        src_paths.append(item.src_path)
        sid = _stat_identity(item.src_path)
        if sid is not None:
            all_src_ids.add(sid)

    seen_dsts: set[Path] = set()
    seen_dst_ids: set[tuple[int, int]] = set()
    rel_paths: list[Path] = []
    for item in outputs:
        dst = item.dst_path
        if dst in seen_dsts:
            raise ConflictError(f"{dst}: duplicate planned destination path")
        seen_dsts.add(dst)
        ensure_separate_paths(item.src_path, dst)
        if out_root is not None:
            ensure_separate_paths(item.src_path, out_root)
            try:
                _check_no_symlink_components(out_root, dst)
                rel_paths.append(dst.relative_to(out_root))
            except ValueError as exc:
                raise ConflictError(f"{dst}: escapes destination root {out_root}") from exc
        if dst.is_symlink():
            raise ConflictError(f"{dst}: destination is a symlink")
        dst_id = _stat_identity(dst)
        if dst_id is not None:
            if dst_id in all_src_ids:
                raise ConflictError(
                    f"{dst}: destination shares file identity with a read source file; refusing overwrite"
                )
            if dst_id in seen_dst_ids:
                raise ConflictError(f"{dst}: duplicate planned destination file identity")
            seen_dst_ids.add(dst_id)

    try:
        if out_root is not None:
            publish.preflight_new_tree(out_root, rel_paths, protected_sources=src_paths)
        else:
            for item in outputs:
                publish.preflight_new_file(item.dst_path, protected_sources=src_paths)
    except publish.PublishError as exc:
        raise ConflictError(str(exc)) from exc


def _source_mode(src_path: Path) -> int | None:
    try:
        st = os.lstat(src_path)
    except OSError:
        return None
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
        return None
    return stat.S_IMODE(st.st_mode)


def apply_outputs(
    outputs: Sequence[PlannedOutput],
    *,
    out_root: Path | None = None,
) -> ApplyStats:
    """Validate the whole batch and periods-only invariant, then create absent outputs via `scripts.publish`.

    Checks before every write that each output equals its input with only ASCII '.' bytes removed,
    so that a fault in either tool can drop a period but change nothing else. Replaces nothing
    anywhere, skips nothing into an existing destination, and deletes
    nothing on failure: `out_root` is whole or absent, and the error names what was written beside it.
    """
    ensure_disjoint_outputs(outputs, out_root=out_root)
    for item in outputs:
        verify_only_period_bytes_removed(
            item.original_bytes,
            item.target_bytes,
            label=str(item.dst_path),
        )
    src_paths = [item.src_path for item in outputs]

    try:
        if out_root is not None:
            payloads = [
                publish.FilePayload(
                    rel_path=item.dst_path.relative_to(out_root),
                    data=item.target_bytes,
                    mode=_source_mode(item.src_path),
                )
                for item in outputs
            ]
            tree_res = publish.publish_new_tree(out_root, payloads, protected_sources=src_paths)
            return ApplyStats(
                written=tree_res.written,
                skipped_identical=0,
                total=len(outputs),
                written_paths=tree_res.written_paths,
                skipped_paths=(),
            )

        if not outputs:
            return ApplyStats(written=0, skipped_identical=0, total=0)
        if len(outputs) > 1:
            raise ConflictError("out_root is required when writing multiple outputs")
        item = outputs[0]
        file_res = publish.publish_new_file(
            item.dst_path,
            item.target_bytes,
            mode=_source_mode(item.src_path),
            protected_sources=src_paths,
        )
        return ApplyStats(
            written=file_res.written,
            skipped_identical=0,
            total=1,
            written_paths=(file_res.out_path,),
            skipped_paths=(),
        )
    except publish.PublishError as exc:
        raise ConflictError(str(exc)) from exc
