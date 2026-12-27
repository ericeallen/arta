"""Independent comparison test for checker/ArtaCli/RenderDocument.lean.

Compares `arta-lean dev render-document` output against independent reader outputs
that `RenderDocument.lean` does not consume:
1. Justification ranges against `arta-lean dev justifications` and tactic labels
   against `AuthorReading.lean:79`'s root `byTactic` predicate (via `compare_render_probe.lean`).
2. Per-sentence-form formula spans and prose boundaries against `Arta.Certify.Core`
   (`FormulaSlot`) and `Arta.Certify.Tokens` (`clauses`, `phraseOver`/`drop`).
3. Citation and discharge link `(fullName, module)` against `Arta.Certify.RoundTrip.resolveCited`,
   Lean's elaboration `InfoTree`, and `Arta.Prerequisites.Scope.moduleOf`.

Prints, per sentence form, how many instances were compared and how many disagree,
and lists all known sentence forms with no instance in the compared shipped books.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import threading
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final, cast

from ArtaCore.processes import HANG_SECONDS, command_pool, run

CHECKER_DIR: Final = Path(__file__).resolve().parents[1]
TOOL: Final = CHECKER_DIR / "arta-lean"
PROBE_LEAN: Final = CHECKER_DIR / "scripts" / "compare_render_probe.lean"
CORPUS_DIR: Final = CHECKER_DIR / "Corpus"
STARTERS_DIR: Final = CHECKER_DIR / "starters"

JsonObj = dict[str, object]


@dataclass
class FormStats:
    compared: int = 0
    disagree: int = 0
    just_range: int = 0
    tactic_label: int = 0
    formula_missing: int = 0
    binder_missing: int = 0
    prose_as_formula: int = 0
    link_mismatch: int = 0
    joined_formulas: int = 0
    word_in_formula: int = 0
    slots_exact: int = 0
    slots_exact_matched: int = 0
    slots_split: int = 0
    slots_split_matched: int = 0
    split_parts: int = 0
    split_parts_matched: int = 0
    split_words: int = 0
    split_words_clean: int = 0
    slots_skipped_regions: int = 0
    slots_not_lowered_other_decl: int = 0
    samples: list[str] = field(default_factory=list)

    def add_sample(self, msg: str, limit: int = 12, tag: str = "") -> None:
        if tag:
            if sum(1 for s in self.samples if s.startswith(f"[{tag}] ")) >= 4:
                return
            msg = f"[{tag}] {msg}"
        if len(self.samples) < limit:
            self.samples.append(msg)


@dataclass
class ComparisonSummary:
    files_compared: list[str] = field(default_factory=list)
    files_skipped_unbuilt: list[str] = field(default_factory=list)
    files_skipped_aggregator: list[str] = field(default_factory=list)
    files_failed: list[tuple[str, str]] = field(default_factory=list)
    known_forms: set[str] = field(default_factory=set)
    by_form: dict[str, FormStats] = field(default_factory=dict)
    just_total: int = 0
    just_range_disagree: int = 0
    tactic_label_disagree: int = 0
    just_cli_probe_mismatch: int = 0
    other_decl_justs: int = 0
    other_decl_sents: int = 0
    not_lowered_other_decl_by_book: dict[str, int] = field(default_factory=dict)
    core_refusals: int = 0
    doc_refused_sentences: int = 0
    disagreements: list[str] = field(default_factory=list)


def _as_obj(v: object) -> JsonObj:
    if not isinstance(v, dict):
        raise ValueError(f"expected object, got {type(v).__name__}")
    return cast(JsonObj, v)


def _as_list(v: object) -> list[object]:
    if not isinstance(v, list):
        raise ValueError(f"expected list, got {type(v).__name__}")
    return cast(list[object], v)


def _as_int(v: object) -> int:
    if isinstance(v, bool) or not isinstance(v, int):
        raise ValueError(f"expected int, got {v!r}")
    return v


def _as_str(v: object) -> str:
    if not isinstance(v, str):
        raise ValueError(f"expected str, got {v!r}")
    return v


def _span_pair(obj: JsonObj) -> tuple[int, int]:
    sp = _as_obj(obj["span"])
    return _as_int(sp["start"]), _as_int(sp["end"])


def _iter_result_parts(node: object) -> list[JsonObj]:
    found: list[JsonObj] = []
    if isinstance(node, dict):
        obj = cast(JsonObj, node)
        kind = obj.get("kind")
        if kind in (
            "commandPrefix",
            "docComment",
            "attributes",
            "heading",
            "headingCitation",
            "statementClause",
            "proofHeader",
            "proofStep",
            "refusedSentence",
            "rawProof",
            "proofSuffix",
            "comment",
            "whitespace",
        ) and "text" not in obj:
            found.append(obj)
        for key in ("elements", "parts", "children"):
            if key in obj:
                found.extend(_iter_result_parts(obj[key]))
    elif isinstance(node, list):
        for item in node:
            found.extend(_iter_result_parts(item))
    return found


def _iter_inlines(node: object) -> list[JsonObj]:
    found: list[JsonObj] = []
    if isinstance(node, dict):
        obj = cast(JsonObj, node)
        if "inline" in obj and isinstance(obj["inline"], list):
            for item in _as_list(obj["inline"]):
                io = _as_obj(item)
                found.append(io)
                if io.get("kind") == "comment":
                    found.extend(_iter_inlines(io))
        for key, val in obj.items():
            if key != "inline":
                found.extend(_iter_inlines(val))
    elif isinstance(node, list):
        for item in node:
            found.extend(_iter_inlines(item))
    return found


def _run_cmd(args: list[str], *, cwd: Path = CHECKER_DIR, timeout: float = HANG_SECONDS) -> subprocess.CompletedProcess[str]:
    return run(
        args,
        cwd=cwd,
        text=True,
        capture_output=True,
        timeout=timeout,
    )


def discover_shipped_books() -> tuple[list[Path], list[Path], list[Path]]:
    """Return `(runnable_books, skipped_unbuilt, aggregators)` across `starters/` and `Corpus/`."""
    candidates: list[Path] = []
    first = STARTERS_DIR / "First.lean"
    if first.is_file():
        candidates.append(first)
    for p in sorted(CORPUS_DIR.rglob("*.lean")):
        candidates.append(p)

    # Known built oleans under checker/.lake/build/lib/lean/
    olean_root = CHECKER_DIR / ".lake" / "build" / "lib" / "lean"

    def _module_olean_exists(mod: str) -> bool:
        if mod.startswith(("Mathlib", "Init", "Lean", "Std", "Batteries", "Aesop", "Qq")):
            return True
        rel = Path(*mod.split(".")).with_suffix(".olean")
        return (olean_root / rel).is_file()

    runnable: list[Path] = []
    unbuilt: list[Path] = []
    aggregators: list[Path] = []

    for p in candidates:
        text = p.read_text(encoding="utf-8")
        lines = [ln.strip() for ln in text.splitlines() if ln.strip() and not ln.strip().startswith("--")]
        if lines and all(ln.startswith("import ") for ln in lines):
            aggregators.append(p)
            continue
        if "arta_book" not in text:
            # Support modules without `arta_book` (still check if substantive book file)
            continue
        imports = [
            ln.split()[1]
            for ln in text.splitlines()
            if ln.strip().startswith("import ") and len(ln.split()) >= 2
        ]
        if all(_module_olean_exists(imp) for imp in imports):
            runnable.append(p)
        else:
            unbuilt.append(p)

    return runnable, unbuilt, aggregators


def _collect_formula_node_spans(tree: JsonObj) -> set[tuple[int, int]]:
    """Collect exact raw-byte spans of every non-trivia node in a `FormulaNode` tree."""
    kind = tree.get("kind")
    if kind in ("whitespace", "comment"):
        return set()
    spans: set[tuple[int, int]] = {_span_pair(tree)}
    if kind == "node":
        for child in _as_list(tree.get("children")):
            spans.update(_collect_formula_node_spans(_as_obj(child)))
    return spans


def _extract_doc_facts(
    doc: JsonObj,
) -> tuple[
    dict[tuple[int, int], bool],
    list[tuple[int, int, str, set[tuple[int, int]]]],
    dict[tuple[int, int], list[tuple[str, str, str | None]]],
    dict[tuple[int, int], tuple[str, str]],
    list[tuple[int, int]],
]:
    """Extract justifications, formula trees/node spans, citations, discharges, and otherDecl spans from the writer's Document."""
    doc_justs: dict[tuple[int, int], bool] = {}
    for part in _iter_result_parts(doc):
        j_obj = part.get("justification")
        if isinstance(j_obj, dict):
            j = cast(JsonObj, j_obj)
            is_tac = j.get("isTactic")
            if isinstance(is_tac, bool):
                doc_justs[_span_pair(j)] = is_tac

    doc_formulas: list[tuple[int, int, str, set[tuple[int, int]]]] = []
    doc_citations: dict[tuple[int, int], list[tuple[str, str, str | None]]] = {}
    for inl in _iter_inlines(doc):
        kind = inl.get("kind")
        if kind == "formula":
            lo, hi = _span_pair(inl)
            role = _as_str(inl.get("role"))
            if role != "notationSpan":
                node_spans = _collect_formula_node_spans(_as_obj(inl.get("tree")))
                doc_formulas.append((lo, hi, role, node_spans))
        elif kind == "citation":
            lo, hi = _span_pair(inl)
            targets: list[tuple[str, str, str | None]] = []
            for t in _as_list(inl.get("targets")):
                to = _as_obj(t)
                mod_val = to.get("module")
                mod_s = _as_str(mod_val) if mod_val is not None else None
                targets.append((_as_str(to.get("kind")), _as_str(to.get("name")), mod_s))
            doc_citations[(lo, hi)] = targets

    doc_discharges: dict[tuple[int, int], tuple[str, str]] = {}
    other_decl_spans: list[tuple[int, int]] = []
    for el in _as_list(doc.get("elements")):
        eo = _as_obj(el)
        if eo.get("kind") == "discharge":
            doc_discharges[_span_pair(eo)] = (
                _as_str(eo.get("provedByFullName")),
                _as_str(eo.get("provedByModule")),
            )
        elif eo.get("kind") == "otherDecl":
            other_decl_spans.append(_span_pair(eo))

    return doc_justs, doc_formulas, doc_citations, doc_discharges, other_decl_spans


def _overlaps(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a[0] < b[1] and b[0] < a[1]


def _contains(outer: tuple[int, int], inner: tuple[int, int]) -> bool:
    return outer[0] <= inner[0] and inner[1] <= outer[1]


def _strictly_contains(outer: tuple[int, int], inner: tuple[int, int]) -> bool:
    return _contains(outer, inner) and outer != inner


def compare_doc_with_probe(
    rel: str,
    raw: bytes,
    doc: JsonObj,
    probe: JsonObj,
    summary: ComparisonSummary,
    *,
    cli_just_ranges: set[tuple[int, int]] | None = None,
) -> None:
    """Compare one rendered Document JSON against an independent reader probe payload."""
    summary.doc_refused_sentences += sum(
        1 for part in _iter_result_parts(doc) if part.get("kind") == "refusedSentence"
    )
    doc_justs, doc_formulas, doc_citations, doc_discharges, other_decl_spans = _extract_doc_facts(doc)

    summary.files_compared.append(rel)
    for kf in _as_list(probe["knownForms"]):
        summary.known_forms.add(_as_str(kf))
    summary.core_refusals += len(_as_list(probe["coreRefusals"]))

    def _stats(form: str) -> FormStats:
        return summary.by_form.setdefault(form, FormStats())

    # Compare justifications (dev justifications + AuthorReading root byTactic test)
    probe_justs = [_as_obj(j) for j in _as_list(probe["justifications"])]
    probe_just_ranges: set[tuple[int, int]] = set()
    for j in probe_justs:
        assign = _as_int(j["assign"])
        stop = _as_int(j["stop"])
        is_tac = cast(bool, j["isTactic"])
        form = _as_str(j["form"])
        probe_just_ranges.add((assign, stop))
        summary.just_total += 1
        st = _stats(f"just:{form}")
        st.compared += 1
        if (assign, stop) not in doc_justs:
            if any(_contains(od, (assign, stop)) for od in other_decl_spans):
                summary.other_decl_justs += 1
            else:
                summary.just_range_disagree += 1
                st.disagree += 1
                st.just_range += 1
                st.add_sample(f"{rel} [{assign},{stop}): missing justification in the document", tag="just_range")
        elif doc_justs[(assign, stop)] != is_tac:
            summary.tactic_label_disagree += 1
            st.disagree += 1
            st.tactic_label += 1
            snippet = raw[assign:stop].decode("utf-8", errors="replace").replace("\n", "\\n")
            st.add_sample(
                f"{rel} [{assign},{stop}): isTactic document={doc_justs[(assign, stop)]} vs reader={is_tac} ({snippet[:60]})",
                tag="tactic",
            )
    if cli_just_ranges is not None and cli_just_ranges != probe_just_ranges:
        summary.just_cli_probe_mismatch += len(cli_just_ranges ^ probe_just_ranges)

    # Compare discharges (`Arta.Theories.adaptorLine`)
    for d_raw in _as_list(probe["discharges"]):
        d = _as_obj(d_raw)
        sp = (_as_int(d["start"]), _as_int(d["stop"]))
        exp = (_as_str(d["fullName"]), _as_str(d["module"]))
        st = _stats("Arta.Theories.adaptorLine")
        st.compared += 1
        got = doc_discharges.get(sp)
        if got != exp:
            st.disagree += 1
            st.link_mismatch += 1
            st.add_sample(f"{rel} [{sp[0]},{sp[1]}): discharge document={got!r} vs reader={exp!r}")

    # Prepare proof sentences & strict child spans so every token/formula/binder belongs to its innermost sentence.
    # Exclude pure punctuation spans (e.g. `,` inside `Let j, k, r ∈ Fin n`, which `Tokens.andList` tags as `.phrase .and`).
    prose_spans = [
        (lo, hi)
        for p in _as_list(probe["proseSpans"])
        for lo, hi in [(_as_int(_as_list(p)[0]), _as_int(_as_list(p)[1]))]
        if any(ch.isalpha() for ch in raw[lo:hi].decode("utf-8", errors="replace"))
    ]
    binder_spans = sorted(
        {
            (_as_int(_as_list(b)[0]), _as_int(_as_list(b)[1]))
            for b in _as_list(probe.get("binderSpans", []))
        }
    )
    local_fvar_spans = {
        (_as_int(_as_list(p)[0]), _as_int(_as_list(p)[1])) for p in _as_list(probe["localFVarSpans"])
    }
    sent_objs = [_as_obj(s) for s in _as_list(probe["sentences"])]
    sent_spans = [(_as_int(s["start"]), _as_int(s["stop"])) for s in sent_objs]

    # Map every formula, binder, prose span, and citation to its owning innermost sentence
    for idx, s in enumerate(sent_objs):
        form = _as_str(s["form"])
        span = sent_spans[idx]
        child_spans = [
            other_sp
            for j, other_sp in enumerate(sent_spans)
            if j != idx and _strictly_contains(span, other_sp)
        ]

        def _owned_here(sp: tuple[int, int]) -> bool:
            return _contains(span, sp) and not any(_contains(cs, sp) for cs in child_spans)

        st = _stats(form)
        st.compared += 1
        in_other_decl = any(_contains(od, span) for od in other_decl_spans)
        if in_other_decl:
            summary.other_decl_sents += 1
        sent_disagreed = False
        joined_in_sent: set[tuple[int, int]] = set()

        # (a) Formula slots from `Arta.Certify.Core` (excluding justification & fact slots):
        # the reader's outer form decides the test, never the writer's output. An ordinary term must
        # match a writer node exactly (a root, or a child of a joined formula); a word formula or phrase
        # requires each of its positioned terms and binders to match a writer node exactly, and no
        # writer formula may cover one of its words.
        def _missing(kind: str, sp: tuple[int, int], what: str) -> None:
            nonlocal sent_disagreed
            sent_disagreed = True
            snip = raw[sp[0] : sp[1]].decode("utf-8", errors="replace").replace("\n", "\\n")
            where = " [otherDecl]" if in_other_decl else ""
            msg = f"{rel} [{sp[0]},{sp[1]}){where}: {what}: {snip[:60]!r}"
            summary.disagreements.append(f"{form} {msg}")
            st.add_sample(msg, limit=12, tag=kind)

        def _exact_matches(sp: tuple[int, int]) -> list[tuple[int, int]]:
            return [
                (wlo, whi)
                for wlo, whi, _, node_spans in doc_formulas
                if sp in node_spans and not any(_overlaps((wlo, whi), ps) for ps in prose_spans)
            ]

        slots = [_as_obj(sl) for sl in _as_list(s["slots"])]
        for sl in slots:
            role = _as_str(sl["role"])
            if role not in ("statement", "value", "type", "judgment", "inducted"):
                continue
            if cast(bool, sl["pureLabel"]) and not (
                _as_list(sl["terms"]) or _as_list(sl["binders"]) or _as_list(sl["words"])
            ):
                continue
            sl_span = (_as_int(sl["start"]), _as_int(sl["stop"]))
            if any(_contains(od, sl_span) for od in other_decl_spans):
                st.slots_not_lowered_other_decl += 1
                summary.not_lowered_other_decl_by_book[rel] = (
                    summary.not_lowered_other_decl_by_book.get(rel, 0) + 1
                )
                continue
            exact = cast(bool, sl["exact"])
            if exact:
                st.slots_exact += 1
            else:
                st.slots_split += 1
            if _as_list(sl["skipped"]):
                st.slots_skipped_regions += 1
            slot_ok = True
            pairs = [(k, (_as_int(_as_list(x)[0]), _as_int(_as_list(x)[1]))) for k in ("terms", "binders") for x in _as_list(sl[k])]
            for kind, sp in pairs:
                if not exact:
                    st.split_parts += 1
                matches = _exact_matches(sp)
                if not matches:
                    slot_ok = False
                    if kind == "terms":
                        st.formula_missing += 1
                        _missing("formula_missing", sp, "reader formula not matched exactly by any node of the document's trees")
                    else:
                        st.binder_missing += 1
                        _missing("binder_missing", sp, "reader binder not matched exactly by any node of the document's trees")
                else:
                    if not exact:
                        st.split_parts_matched += 1
                for wlo, whi in matches:
                    if (wlo, whi) != sp:
                        joined_in_sent.add((wlo, whi))
            for w in _as_list(sl["words"]):
                w_sp = (_as_int(_as_list(w)[0]), _as_int(_as_list(w)[1]))
                st.split_words += 1
                if any(_overlaps((wlo, whi), w_sp) for wlo, whi, _, _ in doc_formulas):
                    slot_ok = False
                    st.word_in_formula += 1
                    _missing("word_in_formula", w_sp, "reader word inside a formula of the document")
                else:
                    st.split_words_clean += 1
            if slot_ok:
                if exact:
                    st.slots_exact_matched += 1
                else:
                    st.slots_split_matched += 1

        # (a2) Reader binder spans from `Tokens` / `propertyDefinitionParts`:
        # match each reader binder span EXACTLY to a node of the writer's formula tree.
        for b_sp in binder_spans:
            if not _owned_here(b_sp):
                continue
            if any(_contains(od, b_sp) for od in other_decl_spans):
                continue
            exact_b_matches = [
                (wlo, whi)
                for wlo, whi, _, node_spans in doc_formulas
                if b_sp in node_spans
                and not any(_overlaps((wlo, whi), ps) for ps in prose_spans)
            ]
            if not exact_b_matches:
                st.binder_missing += 1
                _missing("binder_missing", b_sp, "binder span not matched exactly by any node of the document's trees")
            else:
                for wlo, whi in exact_b_matches:
                    if (wlo, whi) != b_sp:
                        joined_in_sent.add((wlo, whi))

        st.joined_formulas += len(joined_in_sent)

        # (b) Prose-as-formula: any formula of the document in this sentence overlapping a `Tokens` prose span
        local_prose = [ps for ps in prose_spans if _owned_here(ps)]
        for wlo, whi, _, _ in doc_formulas:
            if not _owned_here((wlo, whi)):
                continue
            hit = [ps for ps in local_prose if _overlaps((wlo, whi), ps)]
            if hit:
                st.prose_as_formula += 1
                sent_disagreed = True
                summary.disagreements.append(f"{form} {rel} [{wlo},{whi}): a formula of the document overlaps Tokens prose")
                snip = raw[wlo:whi].decode("utf-8", errors="replace").replace("\n", "\\n")
                psnip = raw[hit[0][0] : hit[0][1]].decode("utf-8", errors="replace").replace("\n", "\\n")
                st.add_sample(
                    f"{rel} [{wlo},{whi}): formula {snip[:40]!r} of the document overlaps Tokens prose {psnip[:40]!r}",
                    tag="prose_as_formula",
                )

        # (c) Citations (global full name + module)
        for c_raw in _as_list(s["citations"]):
            c = _as_obj(c_raw)
            csp = (_as_int(c["start"]), _as_int(c["stop"]))
            if csp in local_fvar_spans:
                continue
            exp_name = _as_str(c["fullName"])
            exp_mod = _as_str(c["module"])
            w_targets = doc_citations.get(csp)
            if w_targets is None:
                continue  # Uncited or local display outside citedList
            decl_targets = [(nm, mod) for kind, nm, mod in w_targets if kind == "decl"]
            if decl_targets and (exp_name, exp_mod) not in decl_targets:
                st.link_mismatch += 1
                sent_disagreed = True
                summary.disagreements.append(f"{form} {rel} [{csp[0]},{csp[1]}): citation document={decl_targets!r} vs reader={(exp_name, exp_mod)!r}")
                st.add_sample(
                    f"{rel} [{csp[0]},{csp[1]}): citation document={decl_targets!r} vs reader={(exp_name, exp_mod)!r}",
                    tag="link",
                )

        if sent_disagreed:
            st.disagree += 1


def compare_one_file(
    path: Path,
    summary: ComparisonSummary,
    *,
    timeout: float = HANG_SECONDS,
    run_dev_justifications: bool = True,
) -> None:
    rel = path.relative_to(CHECKER_DIR).as_posix() if path.is_relative_to(CHECKER_DIR) else str(path)
    raw = path.read_bytes()

    # 1. Run the writer (`arta-lean dev render-document FILE`)
    rnd = _run_cmd([str(TOOL), "dev", "render-document", str(path)], timeout=timeout)
    if rnd.returncode != 0:
        summary.files_failed.append((rel, f"render-document exit {rnd.returncode}: {rnd.stderr.strip()[:200]}"))
        return
    env_obj = _as_obj(json.loads(rnd.stdout))
    if env_obj.get("kind") != "checked" or env_obj.get("document") is None:
        summary.files_failed.append((rel, f"render-document non-checked/null document: {env_obj.get('kind')!r}"))
        return
    doc = _as_obj(env_obj["document"])

    # 2. Run independent reader probe (`lake env lean --run scripts/compare_render_probe.lean FILE`)
    probe_proc = _run_cmd(["lake", "env", "lean", "--run", str(PROBE_LEAN), str(path)], timeout=timeout)
    if probe_proc.returncode != 0:
        summary.files_failed.append((rel, f"probe exit {probe_proc.returncode}: {probe_proc.stderr.strip()[:200]}"))
        return
    probe = _as_obj(json.loads(probe_proc.stdout))

    # 3. Optionally cross-check `arta-lean dev justifications FILE` (shipped CLI) against probe justifications
    cli_just_ranges: set[tuple[int, int]] | None = None
    if run_dev_justifications:
        jp = _run_cmd([str(TOOL), "dev", "justifications", str(path)], timeout=timeout)
        if jp.returncode != 0:
            summary.files_failed.append((rel, f"dev justifications exit {jp.returncode}: {jp.stderr.strip()[:200]}"))
            return
        cli_just_ranges = set()
        for line in jp.stdout.splitlines():
            line_s = line.strip()
            if not line_s:
                continue
            rec = _as_obj(json.loads(line_s))
            if rec.get("kind") == "justification":
                cli_just_ranges.add((_as_int(rec["assign"]), _as_int(rec["stop"])))

    compare_doc_with_probe(rel, raw, doc, probe, summary, cli_just_ranges=cli_just_ranges)


def format_summary(summary: ComparisonSummary) -> str:
    lines: list[str] = []
    lines.append(
        f"Compared {len(summary.files_compared)} shipped book files "
        f"(skipped unbuilt: {len(summary.files_skipped_unbuilt)}, "
        f"skipped aggregators: {len(summary.files_skipped_aggregator)}, "
        f"errors: {len(summary.files_failed)}, core refusals: {summary.core_refusals}, "
        f"document refusedSentences: {summary.doc_refused_sentences})."
    )
    lines.append(
        f"Justifications: {summary.just_total} compared, "
        f"{summary.just_range_disagree} range disagreements "
        f"({summary.other_decl_justs} not lowered: ordinary Lean declaration), "
        f"{summary.tactic_label_disagree} tactic-label disagreements, "
        f"{summary.just_cli_probe_mismatch} dev-justifications/probe mismatches."
    )
    lines.append(
        f"Proof sentences inside Element.otherDecl (ordinary Lean `theorem ... := by`): {summary.other_decl_sents}."
    )
    lines.append("")
    exact_req = sum(v.slots_exact for v in summary.by_form.values())
    exact_ok = sum(v.slots_exact_matched for v in summary.by_form.values())
    split_req = sum(v.slots_split for v in summary.by_form.values())
    split_ok = sum(v.slots_split_matched for v in summary.by_form.values())
    parts_req = sum(v.split_parts for v in summary.by_form.values())
    parts_ok = sum(v.split_parts_matched for v in summary.by_form.values())
    words_req = sum(v.split_words for v in summary.by_form.values())
    words_ok = sum(v.split_words_clean for v in summary.by_form.values())
    not_lowered = sum(v.slots_not_lowered_other_decl for v in summary.by_form.values())
    lines.append(
        "Reader slots: "
        f"{exact_ok}/{exact_req} exact matched, "
        f"{split_ok}/{split_req} split matched "
        f"({parts_ok}/{parts_req} positioned parts matched, "
        f"{words_ok}/{words_req} protected words clean, "
        f"{sum(v.slots_skipped_regions for v in summary.by_form.values())} with label regions skipped); "
        f"{not_lowered} not lowered: ordinary Lean declaration; "
        f"{len(summary.disagreements)} disagreements."
    )
    if summary.not_lowered_other_decl_by_book:
        lines.append(
            f"Not lowered: ordinary Lean declaration ({not_lowered} slots across "
            f"{len(summary.not_lowered_other_decl_by_book)} books):"
        )
        for book, count in sorted(summary.not_lowered_other_decl_by_book.items()):
            lines.append(f"  {book}: {count}")
    lines.append("Per sentence form (compared / disagree | formula_missing / binder_missing / prose_as_formula / word_in_formula / link / joined):")
    sent_forms = sorted(k for k in summary.by_form if not k.startswith("just:"))
    for form in sent_forms:
        st = summary.by_form[form]
        lines.append(
            f"  {form}: {st.compared} compared, {st.disagree} disagree "
            f"(formula_missing={st.formula_missing}, binder_missing={st.binder_missing}, "
            f"prose_as_formula={st.prose_as_formula}, word_in_formula={st.word_in_formula}, "
            f"link={st.link_mismatch}, joined={st.joined_formulas})"
        )
        for sample in st.samples:
            lines.append(f"    sample: {sample}")
    lines.append("")
    lines.append("Per justification form (compared / disagree | range / tactic):")
    for form in sorted(k for k in summary.by_form if k.startswith("just:")):
        st = summary.by_form[form]
        lines.append(
            f"  {form}: {st.compared} compared, {st.disagree} disagree "
            f"(range={st.just_range}, tactic={st.tactic_label})"
        )
        for sample in st.samples:
            lines.append(f"    sample: {sample}")
    seen_forms = set(sent_forms)
    zero_forms = sorted(summary.known_forms - seen_forms)
    lines.append("")
    lines.append(f"Known sentence forms with no instance in compared shipped books ({len(zero_forms)}):")
    for zf in zero_forms:
        lines.append(f"  {zf}")
    if summary.files_failed:
        lines.append("")
        lines.append("Failed files:")
        for f, err in summary.files_failed:
            lines.append(f"  {f}: {err}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", type=Path, help="Specific Lean files to compare (default: all built shipped books)")
    parser.add_argument("--no-dev-justifications", action="store_true", help="Skip redundant `dev justifications` CLI check (use probe only)")
    parser.add_argument("--jobs", type=int, default=1, help="Parallel read-only file workers (default: 1)")
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--json-out", type=Path, default=None)
    parser.add_argument("--fail-on-disagree", action="store_true", help="Exit 1 if any disagreement or failure is found")
    args = parser.parse_args(argv)

    summary = ComparisonSummary()
    if args.files:
        targets = [p if p.is_absolute() else (CHECKER_DIR / p).resolve() for p in args.files]
    else:
        runnable, unbuilt, aggregators = discover_shipped_books()
        targets = runnable
        summary.files_skipped_unbuilt = [p.relative_to(CHECKER_DIR).as_posix() for p in unbuilt]
        summary.files_skipped_aggregator = [p.relative_to(CHECKER_DIR).as_posix() for p in aggregators]

    if args.jobs <= 1 or len(targets) <= 1:
        for idx, p in enumerate(targets, 1):
            rel = p.relative_to(CHECKER_DIR).as_posix() if p.is_relative_to(CHECKER_DIR) else str(p)
            print(f"[{idx}/{len(targets)}] comparing {rel}...", file=sys.stderr, flush=True)
            compare_one_file(
                p,
                summary,
                timeout=args.timeout,
                run_dev_justifications=not args.no_dev_justifications,
            )
    else:
        lock = threading.Lock()
        done_count = 0

        def _worker(p: Path) -> ComparisonSummary:
            nonlocal done_count
            local = ComparisonSummary()
            compare_one_file(
                p,
                local,
                timeout=args.timeout,
                run_dev_justifications=not args.no_dev_justifications,
            )
            with lock:
                done_count += 1
                rel = p.relative_to(CHECKER_DIR).as_posix() if p.is_relative_to(CHECKER_DIR) else str(p)
                print(f"[{done_count}/{len(targets)}] done {rel}", file=sys.stderr, flush=True)
            return local

        with command_pool(args.jobs) as pool:
            partials = list(pool.map(_worker, targets))
        for local in partials:
            summary.files_compared.extend(local.files_compared)
            summary.files_failed.extend(local.files_failed)
            summary.known_forms.update(local.known_forms)
            summary.just_total += local.just_total
            summary.just_range_disagree += local.just_range_disagree
            summary.tactic_label_disagree += local.tactic_label_disagree
            summary.just_cli_probe_mismatch += local.just_cli_probe_mismatch
            summary.other_decl_justs += local.other_decl_justs
            summary.other_decl_sents += local.other_decl_sents
            for book, count in local.not_lowered_other_decl_by_book.items():
                summary.not_lowered_other_decl_by_book[book] = (
                    summary.not_lowered_other_decl_by_book.get(book, 0) + count
                )
            summary.core_refusals += local.core_refusals
            summary.doc_refused_sentences += local.doc_refused_sentences
            summary.disagreements.extend(local.disagreements)
            for form, st in local.by_form.items():
                dst = summary.by_form.setdefault(form, FormStats())
                dst.compared += st.compared
                dst.disagree += st.disagree
                dst.just_range += st.just_range
                dst.tactic_label += st.tactic_label
                dst.formula_missing += st.formula_missing
                dst.binder_missing += st.binder_missing
                dst.prose_as_formula += st.prose_as_formula
                dst.link_mismatch += st.link_mismatch
                dst.joined_formulas += st.joined_formulas
                dst.word_in_formula += st.word_in_formula
                dst.slots_exact += st.slots_exact
                dst.slots_exact_matched += st.slots_exact_matched
                dst.slots_split += st.slots_split
                dst.slots_split_matched += st.slots_split_matched
                dst.split_parts += st.split_parts
                dst.split_parts_matched += st.split_parts_matched
                dst.split_words += st.split_words
                dst.split_words_clean += st.split_words_clean
                dst.slots_skipped_regions += st.slots_skipped_regions
                dst.slots_not_lowered_other_decl += st.slots_not_lowered_other_decl
                for sample in st.samples:
                    dst.add_sample(sample)

    print(format_summary(summary))
    if args.json_out is not None:
        payload: JsonObj = {
            "filesCompared": summary.files_compared,
            "filesSkippedUnbuilt": summary.files_skipped_unbuilt,
            "filesSkippedAggregator": summary.files_skipped_aggregator,
            "filesFailed": [{"file": f, "error": e} for f, e in summary.files_failed],
            "coreRefusals": summary.core_refusals,
            "docRefusedSentences": summary.doc_refused_sentences,
            "justifications": {
                "total": summary.just_total,
                "rangeDisagree": summary.just_range_disagree,
                "otherDeclJusts": summary.other_decl_justs,
                "tacticLabelDisagree": summary.tactic_label_disagree,
                "cliProbeMismatch": summary.just_cli_probe_mismatch,
            },
            "otherDeclSentences": summary.other_decl_sents,
            "notLoweredOtherDeclByBook": dict(sorted(summary.not_lowered_other_decl_by_book.items())),
            "byForm": {
                k: {
                    "compared": v.compared,
                    "disagree": v.disagree,
                    "justRange": v.just_range,
                    "tacticLabel": v.tactic_label,
                    "formulaMissing": v.formula_missing,
                    "binderMissing": v.binder_missing,
                    "proseAsFormula": v.prose_as_formula,
                    "linkMismatch": v.link_mismatch,
                    "joinedFormulas": v.joined_formulas,
                    "wordInFormula": v.word_in_formula,
                    "slotsExactRequired": v.slots_exact,
                    "slotsExactMatched": v.slots_exact_matched,
                    "slotsSplitRequired": v.slots_split,
                    "slotsSplitMatched": v.slots_split_matched,
                    "splitPartsRequired": v.split_parts,
                    "splitPartsMatched": v.split_parts_matched,
                    "splitWordsRequired": v.split_words,
                    "splitWordsClean": v.split_words_clean,
                    "slotsWithSkippedRegions": v.slots_skipped_regions,
                    "slotsNotLoweredOtherDecl": v.slots_not_lowered_other_decl,
                    "samples": v.samples,
                }
                for k, v in sorted(summary.by_form.items())
            },
            "slotTotals": {
                "exactRequired": sum(v.slots_exact for v in summary.by_form.values()),
                "exactMatched": sum(v.slots_exact_matched for v in summary.by_form.values()),
                "splitRequired": sum(v.slots_split for v in summary.by_form.values()),
                "splitMatched": sum(v.slots_split_matched for v in summary.by_form.values()),
                "splitPartsRequired": sum(v.split_parts for v in summary.by_form.values()),
                "splitPartsMatched": sum(v.split_parts_matched for v in summary.by_form.values()),
                "splitWordsRequired": sum(v.split_words for v in summary.by_form.values()),
                "splitWordsClean": sum(v.split_words_clean for v in summary.by_form.values()),
                "withSkippedRegions": sum(v.slots_skipped_regions for v in summary.by_form.values()),
                "notLoweredOtherDecl": sum(v.slots_not_lowered_other_decl for v in summary.by_form.values()),
            },
            "disagreements": sorted(summary.disagreements),
            "zeroInstanceForms": sorted(summary.known_forms - {k for k in summary.by_form if not k.startswith("just:")}),
        }
        args.json_out.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    total_disagree = (
        summary.just_range_disagree
        + summary.tactic_label_disagree
        + summary.just_cli_probe_mismatch
        + sum(v.disagree for k, v in summary.by_form.items() if not k.startswith("just:"))
        + len(summary.files_failed)
    )
    if args.fail_on_disagree and total_disagree > 0:
        return 1
    return 0 if not summary.files_failed else 1


if __name__ == "__main__":
    sys.exit(main())
