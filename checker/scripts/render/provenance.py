"""Tagged provenance claims, and the words in which a page says what was checked.

A producer makes a `CheckClaim` for a page; `page.contents_of` tells what the page shows; `head_of`, `book_head`,
`row_of` and `quoted_from` alone put the two in words, and `markup` says how they look.

Pure Python standard library (zero Lean, Lake, Mathlib, or checker imports), shared by
`arta-lean render` and the engine's future `arta render`.
"""
from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
import json
import re
from typing import Final, Literal

from render.hazards import HiddenText, display_hazards

CheckStatus = Literal["accepted", "defective", "unsupported", "inconclusive"]
_VALID_STATUSES: Final = frozenset(("accepted", "defective", "unsupported", "inconclusive"))
_HOME_PATH_RE: Final = re.compile(r"(?:^|[/\\])(?:Users|home)[/\\]", re.IGNORECASE)
_DRIVE_RE: Final = re.compile(r"^[A-Za-z]:")


def validate_source_label(label: str) -> str:
    """Validate a public HTML display label: relative, non-empty, no traversal, no local home path."""
    if not label or not label.strip():
        raise ValueError("source_label must be non-empty")
    if label.startswith(("/", "\\")) or _DRIVE_RE.match(label):
        raise ValueError(f"source_label must be a relative display label, not absolute: {label!r}")
    parts = re.split(r"[/\\]", label)
    if ".." in parts:
        raise ValueError(f"source_label must not contain '..': {label!r}")
    if _HOME_PATH_RE.search(label):
        raise ValueError(f"source_label must not leak a local user home path: {label!r}")
    return label


@dataclass(frozen=True)
class VerbatimCheckJson:
    """Validated carrier for verbatim `CheckResult.toJson` passthrough.

    Emitted as the exact nested JSON object under `"check"` (never double-quoted as a string) so
    `render_report["pages"][0]["check"] == json.loads(check_stdout)` holds verbatim including
    absolute `target`; only public HTML redacts paths via `source_label`.
    """
    raw_json: str
    status: CheckStatus
    scope: str
    target: str
    summary: str

    def __post_init__(self) -> None:
        if self.status not in _VALID_STATUSES:
            raise ValueError(f"invalid CheckResult status: {self.status!r}")
        try:
            parsed = json.loads(self.raw_json)
        except json.JSONDecodeError as exc:
            raise ValueError(f"VerbatimCheckJson.raw_json is not valid JSON: {exc}") from exc
        if not isinstance(parsed, dict):
            raise ValueError("VerbatimCheckJson.raw_json must decode to a JSON object")
        for field_name, expected in (
            ("status", self.status),
            ("scope", self.scope),
            ("target", self.target),
            ("summary", self.summary),
        ):
            actual = parsed.get(field_name)
            if actual != expected:
                raise ValueError(
                    f"VerbatimCheckJson.{field_name} mismatch: field={expected!r}, raw_json={actual!r}"
                )

    @classmethod
    def from_raw_json(cls, raw_json: str) -> VerbatimCheckJson:
        try:
            parsed = json.loads(raw_json)
        except json.JSONDecodeError as exc:
            raise ValueError(f"CheckResult JSON is invalid: {exc}") from exc
        if not isinstance(parsed, dict):
            raise ValueError("CheckResult JSON must be an object")
        status = parsed.get("status")
        scope = parsed.get("scope")
        target = parsed.get("target")
        summary = parsed.get("summary")
        if status not in _VALID_STATUSES:
            raise ValueError(f"CheckResult JSON missing valid status: {status!r}")
        if not (isinstance(scope, str) and isinstance(target, str) and isinstance(summary, str)):
            raise ValueError("CheckResult JSON must provide string scope, target, and summary")
        return cls(
            raw_json=raw_json,
            status=status,
            scope=scope,
            target=target,
            summary=summary,
        )


@dataclass(frozen=True)
class Assumed:
    """DECLARATION takes ITEM of SOURCE as given: the check found no proof of it."""
    declaration: str
    source: str
    item: str


@dataclass(frozen=True)
class Supposed:
    """The statement of DECLARATION supposes CONJECTURE."""
    declaration: str
    conjecture: str


@dataclass(frozen=True)
class TrustedChunks:
    """The files of notation and lemmas from outside the checker, called chunks, that a book may use and that its check
    took on trust, and what the check says that it did not look at in them."""
    names: tuple[str, ...]
    warning: str

    def __post_init__(self) -> None:
        if not self.names or not all((*self.names, self.warning)):
            raise ValueError("TrustedChunks requires names and the check's warning")


@dataclass(frozen=True)
class ArtaLeanCheckedClaim:
    """Tagged provenance claim from a sealed `accepted` Arta Lean check. `assumes` and `supposes` speak of every
    declaration of the file, whatever a page shows of it, `trusted_chunks` of all that it imports, and
    `project_opt_outs` of the check's settings that the project changes for every file, which no line of a page shows.
    A version or an edition is None where the program did not state it."""
    producer: Literal["arta-lean"]
    checker_version: str | None
    edition: str | None
    lean_version: str
    commit: str | None
    mode_label: str
    scope: str
    imports_scope: Literal["installed-imports"]
    prose_strict: bool
    junk_mode: Literal["fail", "report"]
    assumes: tuple[Assumed, ...]
    supposes: tuple[Supposed, ...]
    project_opt_outs: tuple[str, ...]
    trusted_chunks: TrustedChunks | None
    check: VerbatimCheckJson

    def __post_init__(self) -> None:
        if self.producer != "arta-lean":
            raise ValueError(f"ArtaLeanCheckedClaim.producer must be 'arta-lean', got {self.producer!r}")
        if self.imports_scope != "installed-imports":
            raise ValueError(
                "ArtaLeanCheckedClaim.imports_scope must be 'installed-imports'; "
                f"got {self.imports_scope!r}"
            )
        if self.junk_mode not in ("fail", "report"):
            raise ValueError(f"ArtaLeanCheckedClaim.junk_mode must be 'fail' or 'report', got {self.junk_mode!r}")
        if self.check.status != "accepted":
            raise ValueError(
                f"ArtaLeanCheckedClaim requires an accepted check verdict, got {self.check.status!r}"
            )
        if "" in (self.checker_version, self.edition, self.lean_version):
            raise ValueError("ArtaLeanCheckedClaim requires non-empty checker_version, edition, and lean_version")

    @classmethod
    def of_envelope(cls, envelope: Mapping[str, object], *, prose_strict: bool,
                    junk_mode: Literal["fail", "report"]) -> ArtaLeanCheckedClaim:
        """What the envelope of `arta-lean dev render-document`, asked with these options, supports. A field that it
        lacks is an error: what the file takes as given must not go unsaid."""
        def rows(field: str, names: tuple[str, ...]) -> list[list[str]]:
            listed = envelope.get(field)
            if not isinstance(listed, list):
                raise ValueError(f"the checker's envelope has no list {field!r}")
            found: list[list[str]] = []
            for row in listed:
                values = [row.get(name) for name in names] if isinstance(row, dict) else []
                texts = [value for value in values if isinstance(value, str) and value]
                if len(texts) != len(names):
                    raise ValueError(f"the checker's envelope: {field!r} has a row without {', '.join(names)}: {row!r}")
                found.append(texts)
            return found
        lean_version, check = envelope.get("leanVersion"), envelope.get("check")
        if not isinstance(lean_version, str):
            raise ValueError("the checker's envelope has no 'leanVersion'")
        if not isinstance(check, dict):
            raise ValueError("the checker's envelope has no record 'check'")
        record = VerbatimCheckJson.from_raw_json(json.dumps(check))
        opt_outs = check.get("optOuts")
        if not isinstance(opt_outs, list) or not all(
                isinstance(row, dict) and isinstance(row.get("text"), str) and "span" in row for row in opt_outs):
            raise ValueError("the checker's record has no list 'optOuts' that gives the text and the place of each")
        return cls(
            producer="arta-lean", checker_version=None, edition=None, lean_version=lean_version, commit=None,
            mode_label="author file", scope=record.scope, imports_scope="installed-imports",
            prose_strict=prose_strict, junk_mode=junk_mode,
            assumes=tuple(Assumed(*row) for row in rows("assumes", ("declaration", "source", "item"))),
            supposes=tuple(Supposed(*row) for row in rows("supposes", ("declaration", "conjecture"))),
            project_opt_outs=tuple(row["text"] for row in opt_outs if row["span"] is None),
            trusted_chunks=_trusted_chunks(check), check=record)


def _trusted_chunks(check: Mapping[str, object]) -> TrustedChunks | None:
    """What an accepted check discloses of the chunks from outside the checker. It lists those of every file, and warns of
    them where a book rests on them."""
    names, warning = check.get("externalChunks"), check.get("externalChunkWarning")
    if not isinstance(names, list) or not all(isinstance(name, str) for name in names):
        raise ValueError("the check's record has no list 'externalChunks'")
    if warning is None:
        return None
    if not isinstance(warning, str):
        raise ValueError(f"the check's record: 'externalChunkWarning' is no text: {warning!r}")
    if not names:
        raise ValueError("the check's record has an 'externalChunkWarning' and names no chunk")
    return TrustedChunks(tuple(names), warning)


@dataclass(frozen=True)
class EngineCheckedClaim:
    """Tagged provenance claim for the engine's future `arta render` (FinalRecord.lean:108-181)."""
    producer: Literal["arta-engine"]
    engine_version: str
    edition: str
    scope_kind: Literal["selected-statement", "whole-page"]
    selected_target: str | None
    book_kind: str
    proof_kind: Literal["exported", "written"]
    statement_sha256: str
    proof_sha256: str
    verdict: str
    requested_tier: str
    achieved_tier: str
    qualification: str
    assumptions: tuple[str, ...]
    statement_html_sha256: str | None
    statement_plain_sha256: str | None

    def __post_init__(self) -> None:
        if self.producer != "arta-engine":
            raise ValueError(f"EngineCheckedClaim.producer must be 'arta-engine', got {self.producer!r}")
        if self.scope_kind not in ("selected-statement", "whole-page"):
            raise ValueError(f"invalid EngineCheckedClaim.scope_kind: {self.scope_kind!r}")
        if self.scope_kind == "selected-statement" and not (self.selected_target and self.selected_target.strip()):
            raise ValueError(
                "EngineCheckedClaim with scope_kind='selected-statement' requires non-empty selected_target"
            )
        if self.proof_kind not in ("exported", "written"):
            raise ValueError(f"invalid EngineCheckedClaim.proof_kind: {self.proof_kind!r}")
        if not self.verdict.startswith("accepted"):
            raise ValueError(f"EngineCheckedClaim requires an accepted verdict, got {self.verdict!r}")
        if (self.verdict == "accepted") != (self.qualification == "unconditional"):
            raise ValueError(f"an engine's verdict names its qualification: "
                             f"{self.verdict!r} is not {self.qualification!r}")
        if not self.engine_version or not self.edition:
            raise ValueError("EngineCheckedClaim requires non-empty engine_version and edition")


@dataclass(frozen=True)
class DraftClaim:
    """Tagged provenance claim for an explicit unchecked draft preview."""
    producer: Literal["arta-lean", "arta-engine"]
    tool_version: str | None
    edition: str | None
    reason: Literal["unchecked-flag", "text-preview"]

    def __post_init__(self) -> None:
        if self.producer not in ("arta-lean", "arta-engine"):
            raise ValueError(f"invalid DraftClaim.producer: {self.producer!r}")
        if self.reason not in ("unchecked-flag", "text-preview"):
            raise ValueError(f"invalid DraftClaim.reason: {self.reason!r}")


@dataclass(frozen=True)
class TextOnlyClaim:
    """Tagged provenance claim for a chapter that has no command, only text, such as a preface."""
    producer: Literal["arta-lean", "arta-engine"]
    tool_version: str | None
    edition: str | None


CheckClaim = ArtaLeanCheckedClaim | EngineCheckedClaim | DraftClaim | TextOnlyClaim


# ---------------------------------------------------------------------------------------------
# What a page shows, so far as it speaks of its own check (`page.contents_of`).


@dataclass(frozen=True)
class Link:
    """Words that lead to a place on the page, or to a page of its book."""
    text: str
    href: str


Line = tuple[str | Link, ...]  # what a page says, in words and links


@dataclass(frozen=True)
class Quoted:
    """A result stated with its source in place of a proof. `kind` is its heading's word, `label` its number,
    or its title or name where it has none."""
    label: str
    kind: str
    source: str
    item: str
    href: str


@dataclass(frozen=True)
class Conjecture:
    label: str
    full_name: str
    href: str


@dataclass(frozen=True)
class Contents:
    """What a page shows. `code`: a declaration written in Lean, also under a number, or a line that names a proof
    ("… is proved by …"), which Lean has checked and no words give. `opt_outs`: where the author changed what the checker checks.
    `hidden`: the declarations that `--only` left out."""
    proofs: int
    quoted: tuple[Quoted, ...]
    conjectures: tuple[Conjecture, ...]
    definitions: int
    code: bool
    opt_outs: tuple[Link, ...]
    hidden: frozenset[str]

    @property
    def shows_only_text(self) -> bool:
        """Whether the page shows nothing that Lean could check."""
        return not (self.proofs or self.quoted or self.conjectures or self.definitions or self.code)


@dataclass(frozen=True)
class BookPage:
    title: str
    href: str
    claim: CheckClaim
    contents: Contents


# ---------------------------------------------------------------------------------------------
# The words. Each sentence follows from a field of the check's record or of the checker's document, and none
# from the comments of a file; what no field supports, a page does not say.


@dataclass(frozen=True)
class Head:
    """What a page says of its own check: a line, what the line means under headings, and the record behind it.
    `checked`: the line begins with what was checked, and under the checker's own settings. `read`: the check read all
    the text of the page, so the page may mark that text as read."""
    tone: Literal["checked", "partly", "draft"]
    line: Line
    explained: tuple[tuple[str, Line], ...]
    record: str
    read: bool

    def __post_init__(self) -> None:
        """A name that a claim brings from another file could make the page display otherwise than it reads."""
        said = "".join(piece if isinstance(piece, str) else piece.text
                       for line in (self.line, *(line for _, line in self.explained)) for piece in line)
        if hazards := display_hazards(said + self.record):
            raise HiddenText(f"what the page says of its check has display hazard(s): {'; '.join(hazards)}")


_NUMBERS: Final = ("no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven",
                   "twelve")
_TOOLS: Final = {"arta-lean": "Arta Lean", "arta-engine": "Arta Engine"}


def _count(count: int, one: str, many: str) -> str:
    """`one result is`, `six results are`, `1,005 results are`."""
    return f"{_NUMBERS[count] if count < len(_NUMBERS) else f'{count:,}'} {one if count == 1 else many}"


def _opening(text: str) -> str:
    """TEXT as a sentence begins."""
    return text[:1].upper() + text[1:]


def _listed(items: Sequence[str | Link]) -> Line:
    """`a`, `a and b`, `a, b and c`."""
    *most, last = items
    return (*[piece for item in most for piece in (", ", item)][1:], *([" and "] if most else []), last)


def _once(items: Iterable[str]) -> tuple[str, ...]:
    return tuple(dict.fromkeys(items))


def quoted_from(source: str, item: str) -> str:
    """What stands under every statement that a page quotes."""
    return f"Quoted from {source}, {item}. Not proved here."


@dataclass(frozen=True)
class _Taken:
    """What the declarations that pages show rest on and no page states, each result by its source and item; the
    conjectures that `supposing` of their statements suppose; and the chunks that a check took on trust."""
    results: tuple[tuple[str, str], ...]
    supposing: int
    conjectures: tuple[str | Link, ...]
    chunks: tuple[str, ...]


def _taken(pages: Sequence[tuple[ArtaLeanCheckedClaim, Contents]]) -> _Taken:
    stated = {(quoted.source, quoted.item) for _, contents in pages for quoted in contents.quoted}
    assumed = [(row.source, row.item) for claim, contents in pages for row in claim.assumes
               if row.declaration not in contents.hidden]
    supposed = [row for claim, contents in pages for row in claim.supposes if row.declaration not in contents.hidden]
    named = {conjecture.full_name: Link(conjecture.label, conjecture.href)
             for _, contents in pages for conjecture in contents.conjectures}
    return _Taken(tuple(key for key in dict.fromkeys(assumed) if key not in stated),
                  len({row.declaration for row in supposed}),
                  tuple(named.get(name, name.rpartition(".")[2]) for name in _once(row.conjecture for row in supposed)),
                  _once(name for claim, _ in pages if claim.trusted_chunks for name in claim.trusted_chunks.names))


def _unworded(contents: Contents) -> list[str]:
    """What a page without a proof has to check."""
    definitions = ["definition" if contents.definitions == 1 else "definitions"] if contents.definitions else []
    return definitions + (["Lean code"] if contents.code else [])


def _checked(contents: Contents, *, here: str) -> list[Line]:
    """Whether anything is proved HERE, "on this page" or "in this book", and what was checked where nothing is. Lean code
    may hold a proof, also one in words after `:= by`, so beside it no sentence denies one."""
    code = "Lean checked its Lean code"
    if contents.proofs:
        proofs = "proof" if contents.proofs == 1 else _count(contents.proofs, "proof", "proofs")
        return [(f"Arta checked every step of the {proofs} {here}.",), *([(f"{code}.",)] if contents.code else [])]
    definitions = "definition" if contents.definitions == 1 else "definitions"
    checked = [*([f"Arta checked its {definitions}"] if contents.definitions else []), *([code] if contents.code else [])]
    said: list[Line] = [(f"{', and '.join(checked)}.",)] if checked else []
    if contents.code:
        return said
    return [(f"Nothing is proved {here}.",), *([] if contents.quoted else said)]


def _given(taken: _Taken, *, unstated: str, this: str) -> list[Line]:
    """What is taken as given, results that are UNSTATED ("that this page does not state"), what is supposed, and what
    THIS, "this page" or "this book", may use and its check did not look into."""
    said: list[Line] = []
    if taken.results:
        results = _count(len(taken.results), f"result {unstated} is", f"results {unstated} are")
        said.append((f"{_opening(results)} taken as given, without proof: "
                     f"{'; '.join(f'{source}, {item}' for source, item in taken.results)}.",))
    if taken.conjectures:
        statements = _count(taken.supposing, "statement supposes", "statements suppose")
        conjectures = "a conjecture" if len(taken.conjectures) == 1 else "conjectures"
        said.append((f"{_opening(statements)} {conjectures}: ", *_listed(taken.conjectures), "."))
    if taken.chunks:
        said.append((f"The check took on trust {_count(len(taken.chunks), 'file', 'files')} that {this} may use: ",
                     *_listed(taken.chunks), "."))
    return said


def _text(sentences: Sequence[Line]) -> Line:
    return tuple(piece for index, sentence in enumerate(sentences) for piece in ((" ",) if index else ()) + sentence)


def _explained(contents: Contents, taken: _Taken, trusted: TrustedChunks | None) -> tuple[tuple[str, Line], ...]:
    """What the line at the head of a checked page means, for a reader who has not heard of Arta."""
    relied_on = _once([*(quoted.source for quoted in contents.quoted), *(source for source, _ in taken.results)])
    if contents.proofs:
        checked = ("Arta, a program that reads proofs written in words, went through every step. Each step follows from "
                   "what the statement supposes, the definitions, the steps before it, and other results. Lean, the proof "
                   "checker on which Arta is built, has checked a proof of each step and of each of those results"
                   + (", except of those that the line above names." if relied_on else "."))
    elif contents.code and not (contents.definitions or contents.quoted or contents.conjectures):
        checked = "Lean, a program that mathematicians use to check proofs, read this page and accepted it."
    else:
        checked = "Arta, a program that reads mathematics written in words, read this page and accepted it" + (
            ", and took what is quoted as given." if contents.quoted else ".") + (
            " Lean, the proof checker on which Arta is built, checked its Lean code." if contents.code else "")
    unchecked: list[Line] = [
        *([("Whether what is quoted or taken as given is true: for that, this page relies on ",
            *_listed(relied_on), ".")] if relied_on else []),
        *([("Whether what was taken on trust brings in proofs that this book should not use, or changes which steps the "
            f"check accepts. The check says of it: “{trusted.warning}”",)] if trusted else []),
        *([("Whether a conjecture is true. A result that rests on one supposes it in its statement.",)]
          if contents.conjectures or taken.conjectures else []),
        ("No program can tell whether a definition or a theorem says what it should: that is for you to judge. The "
         "author’s comments were not checked.",)]
    nothing = "Nothing else" if relied_on or taken.conjectures or trusted else "Nothing"
    return (("What was checked.", (checked,)), ("What was not.", _text(unchecked)),
            ("What is taken from elsewhere.", (
                "What this page uses from other files was checked by Lean with those files, and not again here. "
                f"{nothing} is assumed without proof, beyond the usual axioms of mathematics.",)))


def _tone(contents: Contents, passed_over: Sequence[str] = ()) -> Literal["checked", "partly"]:
    """The tone of what shows CONTENTS. No line of a page shows what its check PASSED OVER besides: what the project's
    settings switch off, and the chunks that it took on trust."""
    checked = contents.proofs or _unworded(contents) and not contents.quoted and not contents.conjectures
    return "checked" if checked and not contents.opt_outs and not passed_over else "partly"


def _of_project(project_opt_outs: Sequence[str]) -> list[Line]:
    """What the project, and no line of a page, changes of the check."""
    return [(f"The project changes the check’s settings for every file: {'; '.join(project_opt_outs)}.",)] \
        if project_opt_outs else []


def _record(*parts: str | None) -> str:
    """The check's record in one line, without what a claim does not state."""
    return "Record: " + " · ".join(part for part in parts if part)


def _program(claim: CheckClaim) -> str:
    version = claim.checker_version if isinstance(claim, ArtaLeanCheckedClaim) else \
        claim.engine_version if isinstance(claim, EngineCheckedClaim) else claim.tool_version
    return " ".join(part for part in (_TOOLS[claim.producer], version) if part)


def head_of(claim: CheckClaim, contents: Contents, *, source_label: str, source_sha256: str) -> Head:
    """What the page that shows CONTENTS says of its own check, on the strength of CLAIM."""
    file = f"{validate_source_label(source_label)}, SHA-256 {source_sha256[:12]}"
    if isinstance(claim, DraftClaim):
        return _draft_head(claim, file)
    if isinstance(claim, TextOnlyClaim):
        return _text_head(claim, contents, file)
    return _engine_head(claim, contents, file) if isinstance(claim, EngineCheckedClaim) else \
        _page_head(claim, contents, file)


def _draft_head(claim: DraftClaim, file: str) -> Head:
    why = {"unchecked-flag": "The page was made with the check switched off, to show how the text looks.",
           "text-preview": "The page was made from the text alone, and Arta did not check it."}[claim.reason]
    return Head("draft", ("A draft. Nothing on this page has been checked.",),
                (("What was checked.", (f"Nothing. {why}",)),), _record(_program(claim), claim.edition, file), read=False)


def _text_head(claim: TextOnlyClaim, contents: Contents, file: str) -> Head:
    if not contents.shows_only_text:
        raise ValueError("a page that shows a definition, a result or Lean code is not text only")
    return Head("partly", ("This chapter is text only. Arta checked nothing in it.",), (),
                _record(_program(claim), claim.edition, file), read=False)


def _engine_head(claim: EngineCheckedClaim, contents: Contents, file: str) -> Head:
    """The engine reads no proof text yet, so its claim says no more than its verdict on what it was given."""
    given: list[Line] = [(f"It takes as given, without proof: {'; '.join(claim.assumptions)}.",)] \
        if claim.assumptions else []
    if claim.scope_kind == "whole-page":
        line = _page_line([(f"Arta’s engine gave this page the verdict “{claim.verdict}”.",)], contents, given)
        tone = _tone(contents) if claim.verdict == "accepted" and not claim.assumptions else "partly"
    else:
        line = _text([(f"Arta’s engine gave the statement {claim.selected_target} on this page the verdict "
                       f"“{claim.verdict}”.",), ("That says nothing of the rest of the page.",), *given])
        tone = "partly"
    digests = (("statement", claim.statement_sha256), ("proof", claim.proof_sha256),
               ("statement HTML", claim.statement_html_sha256), ("statement plain", claim.statement_plain_sha256))
    return Head(tone, line, (), _record(
        _program(claim), claim.edition, claim.book_kind, f"proof: {claim.proof_kind}", f"verdict: {claim.verdict}",
        f"tier: {claim.achieved_tier} (requested {claim.requested_tier})", f"qualification: {claim.qualification}",
        file, *(f"{what} {digest[:12]}" for what, digest in digests if digest)), read=claim.scope_kind == "whole-page")


def _page_line(checked: Sequence[Line], contents: Contents, given: Sequence[Line]) -> Line:
    """What a page says of what it shows: what was CHECKED, what stands without a proof, what is GIVEN, and where the
    author changed the check's settings."""
    line = list(checked)
    count = len(contents.quoted)
    if count and (contents.proofs or contents.code):
        line.append((f"{_opening(_count(count, 'result is', 'results are'))} quoted without proof: ",
                     *_listed([Link(quoted.label, quoted.href) for quoted in contents.quoted]), "."))
    elif count:
        kinds = _once(quoted.kind for quoted in contents.quoted)
        one = kinds[0] if len(kinds) == 1 else "result"
        many = "corollaries" if one == "corollary" else f"{one}s"
        line.append((f"Its {_count(count, f'{one} is', f'{many} are')} quoted from ",
                     *_listed(_once(quoted.source for quoted in contents.quoted)), "."))
    if contents.conjectures:
        stated = _count(len(contents.conjectures), "conjecture is", "conjectures are")
        line.append((f"{_opening(stated)} stated without proof: ",
                     *_listed([Link(each.label, each.href) for each in contents.conjectures]), "."))
    line += given
    if contents.opt_outs:
        line.append(("The author changed the check’s settings at ", *_listed(contents.opt_outs), "."))
    return _text(line)


def _page_head(claim: ArtaLeanCheckedClaim, contents: Contents, file: str) -> Head:
    taken = _taken([(claim, contents)])
    line = _text([_page_line(_checked(contents, here="on this page"), contents,
                             _given(taken, unstated="that this page does not state", this="this page")),
                  *_of_project(claim.project_opt_outs)])
    return Head(_tone(contents, (*claim.project_opt_outs, *taken.chunks)), line,
                _explained(contents, taken, claim.trusted_chunks), _record(
        _program(claim), claim.edition, f"Lean {claim.lean_version}", claim.commit, claim.mode_label, claim.scope,
        "checked against installed imports", f"--junk={claim.junk_mode}",
        "--prose-strict" if claim.prose_strict else None, file,
        f"“{claim.check.summary}”" if claim.check.summary else None), read=True)


def book_head(pages: Sequence[BookPage]) -> Head:
    """What a book says of its pages' checks. The head of each page explains; a book's does not."""
    record = _book_record([page.claim for page in pages])
    drafts = sum(isinstance(page.claim, DraftClaim) for page in pages)
    if drafts:
        some = f"{_opening(_count(drafts, 'of', 'of'))} the {_count(len(pages), 'page', 'pages')} of this book " \
               f"{'has' if drafts == 1 else 'have'} not been checked."
        none = "No page of this book has been checked."
        return Head("draft", (f"A draft. {none if drafts == len(pages) else some}",), (), record, read=False)
    checked = [(page, page.claim) for page in pages if isinstance(page.claim, ArtaLeanCheckedClaim)]
    if len(checked) < sum(not isinstance(page.claim, TextOnlyClaim) for page in pages):
        return Head("partly", ("The head of each page says what was checked.",), (), record, read=False)
    shown = [(claim, replace(page.contents, conjectures=tuple(
        replace(each, href=page.href + each.href) for each in page.contents.conjectures))) for page, claim in checked]
    book = _together([contents for _, contents in shown], [Link(page.title, page.href) for page, _ in checked])
    line = _checked(book, here="in this book")
    if count := len(book.quoted):
        on = _count(sum(bool(page.contents.quoted) for page in pages), "page", "pages")
        line.append((f"{_opening(_count(count, 'result is', 'results are'))} quoted without proof, on {on}.",))
        line.append((Link("Cited Premises", f"#{CITED_PREMISES}"), f", below, lists {'it' if count == 1 else 'them'}, "
                     "with the result that this book names as its proof, where it names one."))
    if count := len(book.conjectures):
        on = _count(sum(bool(page.contents.conjectures) for page in pages), "page", "pages")
        line.append((f"{_opening(_count(count, 'conjecture is', 'conjectures are'))} stated without proof, on {on}.",))
    taken = _taken(shown)
    line += _given(taken, unstated="that no page of this book states", this="this book")
    if book.opt_outs:
        line.append((f"The author changed the check’s settings on {_count(len(book.opt_outs), 'page', 'pages')}: ",
                     *_listed(book.opt_outs), "."))
    project_opt_outs = _once(setting for claim, _ in shown for setting in claim.project_opt_outs)
    line += _of_project(project_opt_outs)
    return Head(_tone(book, (*project_opt_outs, *taken.chunks)), _text(line), (), record, read=False)


CITED_PREMISES: Final = "cited-premises"  # the anchor of a book's table of what its pages quote


def _together(contents: Sequence[Contents], pages: Sequence[Link]) -> Contents:
    """What the PAGES of a book show together: a result that several of them quote once, and for the author's
    changes to the check's settings the pages that have some."""
    quoted = {(quoted.source, quoted.item): quoted for each in contents for quoted in each.quoted}
    return Contents(
        proofs=sum(each.proofs for each in contents), quoted=tuple(quoted.values()),
        conjectures=tuple(conjecture for each in contents for conjecture in each.conjectures),
        definitions=sum(each.definitions for each in contents), code=any(each.code for each in contents),
        opt_outs=tuple(page for page, each in zip(pages, contents) if each.opt_outs), hidden=frozenset())


def _book_record(claims: Sequence[CheckClaim]) -> str:
    """The programs that made the claims of a book's pages, with the editions and versions that they state."""
    parts: list[str] = []
    for producer in _TOOLS:
        own = [claim for claim in claims if claim.producer == producer]
        checked = [claim for claim in own if isinstance(claim, ArtaLeanCheckedClaim)]
        parts += [*_once(map(_program, own)), *_once(claim.edition for claim in own if claim.edition),
                  *_once(f"Lean {claim.lean_version}" for claim in checked),
                  *(["checked against installed imports"] if checked else [])]
    return _record(*parts, f"{len(claims):,} {'page' if len(claims) == 1 else 'pages'}")


def row_of(claim: CheckClaim, contents: Contents) -> str:
    """What the table of a book says of one page's check."""
    if isinstance(claim, DraftClaim):
        return "nothing checked: a draft"
    if isinstance(claim, TextOnlyClaim):
        return "text only"
    if isinstance(claim, EngineCheckedClaim):
        return f"only {claim.selected_target} checked" if claim.scope_kind == "selected-statement" else \
            "checked by Arta’s engine"

    def counted(count: int, one: str) -> str:
        return f"{count:,} {one}{'' if count == 1 else 's'}"
    things = [] if contents.quoted and not contents.code else _unworded(contents)
    checked = counted(contents.proofs, "proof") if contents.proofs else " and ".join(things)
    return ", ".join([f"{checked} checked" if checked else "no proof",
                      *([f"{counted(len(contents.quoted), 'result')} quoted"] if contents.quoted else []),
                      *([counted(len(contents.conjectures), "conjecture")] if contents.conjectures else []),
                      *([f"{counted(len(claim.trusted_chunks.names), 'file')} taken on trust"]
                        if claim.trusted_chunks else []),
                      *(["settings changed"] if contents.opt_outs or claim.project_opt_outs else [])])
