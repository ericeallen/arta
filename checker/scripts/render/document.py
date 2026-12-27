"""The checker-written render document (`arta-render-doc/1`): its data, its one total parse, and
the emitter that accounts for every unit of it on the way to a page.

`parse_document` is the formatter's only input boundary. It decodes the JSON that
`arta-lean dev render-document` writes (`checker/ArtaRender/Document.lean`, whose definitions
these mirror one for one) and verifies, before any layout, what the checker's
`Document.verifyPartition` verifies before writing it: closed objects with exact keys and
nullability, top-level elements that partition the source's bytes in order, nested spans that
partition their parent's on UTF-8 boundaries, backtick fences around a notation span, disclosures
inside their element, and the SHA-256 of the bytes. Any fault is a `DocumentError` naming a
1-based source line. The formatter never opens the `.lean` file: the bytes are the elements'
own `text`.

`ElementEmitter` closes every unit of a parsed document exactly once, in reading order, as
emitted (visible), layout (whitespace, delimiters and the like) or omitted (not selected, or a
justification not shown), and checks that what was emitted reaches the final page.
"""
from __future__ import annotations

import bisect
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field, fields, is_dataclass, replace
import hashlib
from html.parser import HTMLParser
from itertools import zip_longest
import json
import re
from typing import Final, Literal, TypeVar, Union

from render.identifiers import NUMBER_SETS

SCHEMA_VERSION: Final = "arta-render-doc/1"


class DocumentError(ValueError):
    """A render document that is not a well-formed `arta-render-doc/1` for its own bytes."""

    def __init__(self, line: int, byte: int, message: str) -> None:
        super().__init__(f"line {line} (byte {byte}): {message}")
        self.line = line
        self.byte = byte
        self.detail = message


# ---------------------------------------------------------------------------------------------
# Data (mirrors `ArtaRender/Document.lean`).


@dataclass(frozen=True)
class ByteSpan:
    """Half-open raw UTF-8 byte range `[start, stop)` of the source, `start < stop`."""
    start: int
    stop: int


CommentKind = Literal["line", "block"]
OptOutKind = Literal["setOption", "waiver"]
FormulaRole = Literal["term", "binder", "type", "chainLink", "pattern", "notationSpan"]
SymbolRole = Literal["infixOp", "infixRel", "prefixOp", "postfixOp", "binderOp",
                     "openDelim", "closeDelim", "separator", "keyword", "other"]
FormulaNodeKind = Literal["app", "pow", "div", "image", "postfixScript", "restriction", "ringArrow", "propArrow",
                          "paren", "delim", "setBuilder", "matchExpr", "letExpr", "quant",
                          "infix", "prefix", "ascribe", "coe", "tacticBlock", "bigOperator", "group"]
TargetKind = Literal["decl", "localDisplay", "localHyp"]
ResultKind = Literal["theorem", "lemma", "proposition", "corollary", "example", "exercise",
                     "conjecture", "definition"]
ClauseKind = Literal["preamble", "noted", "conclusion", "structureHead", "structureField",
                     "structureAxiom", "definitionBody"]
ProofHeaderKind = Literal["proof", "proofOf", "caseHeading"]


@dataclass(frozen=True)
class OptOutNote:
    span: ByteSpan
    line: int
    opt_kind: OptOutKind
    tag: str
    name: str
    disclosure: str


# FormulaNode


@dataclass(frozen=True)
class IdentNode:
    span: ByteSpan
    name: str
    quoted: bool
    in_tactic: bool
    library: bool = False       # whether the name is known to be the library's, of a number set


@dataclass(frozen=True)
class ProjNode:
    span: ByteSpan
    field: str
    numeric: bool


@dataclass(frozen=True)
class NumNode:
    span: ByteSpan


@dataclass(frozen=True)
class StrNode:
    span: ByteSpan
    value: str


@dataclass(frozen=True)
class CharNode:
    span: ByteSpan
    value: str


@dataclass(frozen=True)
class QuotedNameNode:
    span: ByteSpan
    name: str


@dataclass(frozen=True)
class SymbolNode:
    span: ByteSpan
    role: SymbolRole
    prec: int | None


@dataclass(frozen=True)
class CommentNode:
    span: ByteSpan
    comment_kind: CommentKind


@dataclass(frozen=True)
class WhitespaceNode:
    span: ByteSpan


@dataclass(frozen=True)
class RawSourceNode:
    """Source the checker left unclassified because a choice's branches disagree."""
    span: ByteSpan


@dataclass(frozen=True)
class CompoundNode:
    span: ByteSpan
    node_kind: FormulaNodeKind
    op: str | None
    prec: int | None
    children: tuple[FormulaNode, ...]


FormulaNode = Union[IdentNode, ProjNode, NumNode, StrNode, CharNode, QuotedNameNode, SymbolNode,
                    CommentNode, WhitespaceNode, RawSourceNode, CompoundNode]
LeafNode = Union[IdentNode, ProjNode, NumNode, StrNode, CharNode, QuotedNameNode, SymbolNode,
                 CommentNode, WhitespaceNode, RawSourceNode]


def formula_leaves(node: FormulaNode) -> list[LeafNode]:
    """The written leaves of `node` in order, whitespace excluded."""
    if isinstance(node, CompoundNode):
        return [leaf for child in node.children for leaf in formula_leaves(child)]
    if isinstance(node, WhitespaceNode):
        return []
    return [node]


@dataclass(frozen=True)
class BigOperator:
    """What a `bigOperator` node writes: its sign, the range, the comma that ends the range, and the body.
    Blanks and comments stay where they were written, so `rest` is the body with any before it."""
    sign: SymbolNode
    range: tuple[FormulaNode, ...]
    comma: SymbolNode
    rest: tuple[FormulaNode, ...]
    body: FormulaNode


def big_operator(node: CompoundNode, raw: bytes) -> BigOperator | None:
    """The parts of the big operator `node`, or None if it lacks that shape: the sign that `op` names, a range,
    one comma and one body, blanks and comments aside."""
    def signs(text: str) -> list[int]:
        return [k for k, child in enumerate(node.children) if isinstance(child, SymbolNode)
                and raw[child.span.start:child.span.stop] == text.encode("utf-8")]

    def written(nodes: Sequence[FormulaNode]) -> list[FormulaNode]:
        return [child for child in nodes if not isinstance(child, (WhitespaceNode, CommentNode))]

    commas = signs(",")
    if node.op is None or node.prec is None or signs(node.op)[:1] != [0] or len(commas) != 1:
        return None
    sign, comma = node.children[0], node.children[commas[0]]
    range_, rest = node.children[1:commas[0]], node.children[commas[0] + 1:]
    if not (isinstance(sign, SymbolNode) and isinstance(comma, SymbolNode)) \
            or not written(range_) or written(rest) != list(rest[-1:]):
        return None
    return BigOperator(sign, range_, comma, rest, rest[-1])


@dataclass(frozen=True)
class PremiseKey:
    source: str
    item: str


@dataclass(frozen=True)
class ResolvedTarget:
    kind: TargetKind
    name: str
    module: str | None


# Inline


@dataclass(frozen=True)
class ProseInline:
    span: ByteSpan


@dataclass(frozen=True)
class FormulaInline:
    span: ByteSpan
    role: FormulaRole
    display: bool | None
    tree: FormulaNode


@dataclass(frozen=True)
class CitationInline:
    span: ByteSpan
    targets: tuple[ResolvedTarget, ...]


@dataclass(frozen=True)
class CommentTexInline:
    span: ByteSpan
    tex: str


@dataclass(frozen=True)
class CodeInline:
    span: ByteSpan


@dataclass(frozen=True)
class CommandPrefixInline:
    span: ByteSpan


@dataclass(frozen=True)
class CommentDelimInline:
    span: ByteSpan


@dataclass(frozen=True)
class CommentInline:
    span: ByteSpan
    comment_kind: CommentKind
    inline: tuple[Inline, ...]


@dataclass(frozen=True)
class WhitespaceInline:
    span: ByteSpan


Inline = Union[ProseInline, FormulaInline, CitationInline, CommentTexInline, CodeInline,
               CommandPrefixInline, CommentDelimInline, CommentInline, WhitespaceInline]


@dataclass(frozen=True)
class Justification:
    span: ByteSpan
    indent: int
    is_tactic: bool


# ResultPart and OtherPart (the parts both kinds share are one class each).


@dataclass(frozen=True)
class CommandPrefixPart:
    span: ByteSpan


@dataclass(frozen=True)
class DocCommentPart:
    span: ByteSpan
    inline: tuple[Inline, ...]


@dataclass(frozen=True)
class AttributesPart:
    span: ByteSpan


@dataclass(frozen=True)
class HeadingPart:
    span: ByteSpan
    lead: str
    inline: tuple[Inline, ...]


@dataclass(frozen=True)
class HeadingCitationPart:
    """The `(cited: Source, Item)` after a heading."""
    span: ByteSpan
    inline: tuple[Inline, ...]


@dataclass(frozen=True)
class StatementClausePart:
    span: ByteSpan
    clause_kind: ClauseKind
    indent: int
    label: str | None
    is_list_item: bool
    inline: tuple[Inline, ...]
    justification: Justification | None


@dataclass(frozen=True)
class ProofHeaderPart:
    span: ByteSpan
    header_kind: ProofHeaderKind
    indent: int
    inline: tuple[Inline, ...]


@dataclass(frozen=True)
class ProofStepPart:
    span: ByteSpan
    indent: int
    aligned: bool               # a link of a chain
    relation: ByteSpan | None   # of a chain's first claim: the sign in it that the links stand under
    inline: tuple[Inline, ...]
    justification: Justification | None
    children: tuple[ResultPart, ...]


@dataclass(frozen=True)
class RefusedSentencePart:
    span: ByteSpan
    indent: int
    form: str
    reason: str
    message: str


@dataclass(frozen=True)
class RawProofPart:
    span: ByteSpan


@dataclass(frozen=True)
class ProofSuffixPart:
    span: ByteSpan


@dataclass(frozen=True)
class CommentPart:
    span: ByteSpan
    comment_kind: CommentKind
    inline: tuple[Inline, ...]


@dataclass(frozen=True)
class WhitespacePart:
    span: ByteSpan


@dataclass(frozen=True)
class BodyPart:
    span: ByteSpan


ResultPart = Union[CommandPrefixPart, DocCommentPart, AttributesPart, HeadingPart, HeadingCitationPart,
                   StatementClausePart, ProofHeaderPart, ProofStepPart, RefusedSentencePart, RawProofPart,
                   ProofSuffixPart, CommentPart, WhitespacePart]
OtherPart = Union[CommandPrefixPart, DocCommentPart, AttributesPart, BodyPart, CommentPart, WhitespacePart]


@dataclass(frozen=True)
class ResultMeta:
    decl_kind: ResultKind
    full_name: str
    short_name: str
    module: str
    ref: str | None
    title: str | None
    conventions: tuple[str, ...]
    selectors: tuple[str, ...]
    cited_premise: PremiseKey | None
    anchor: str
    line: int


# Element


@dataclass(frozen=True)
class WhitespaceElement:
    span: ByteSpan
    text: str


@dataclass(frozen=True)
class CommentElement:
    span: ByteSpan
    text: str
    comment_kind: CommentKind
    is_license_header: bool
    inline: tuple[Inline, ...]


@dataclass(frozen=True)
class ModuleDocElement:
    span: ByteSpan
    text: str
    inline: tuple[Inline, ...]


@dataclass(frozen=True)
class HeaderItemElement:
    span: ByteSpan
    text: str
    line: int


@dataclass(frozen=True)
class SetupElement:
    span: ByteSpan
    text: str
    line: int
    disclosures: tuple[OptOutNote, ...]


@dataclass(frozen=True)
class OptOutElement:
    span: ByteSpan
    text: str
    note: OptOutNote


@dataclass(frozen=True)
class CommandCodeElement:
    span: ByteSpan
    text: str
    line: int
    disclosures: tuple[OptOutNote, ...]


@dataclass(frozen=True)
class StandingElement:
    span: ByteSpan
    text: str
    line: int
    disclosures: tuple[OptOutNote, ...]
    inline: tuple[Inline, ...]


@dataclass(frozen=True)
class ConventionElement:
    span: ByteSpan
    text: str
    line: int
    disclosures: tuple[OptOutNote, ...]
    inline: tuple[Inline, ...]


@dataclass(frozen=True)
class DischargeElement:
    span: ByteSpan
    text: str
    line: int
    premise: PremiseKey
    proved_by_module: str
    proved_by_full_name: str
    disclosures: tuple[OptOutNote, ...]
    inline: tuple[Inline, ...]


@dataclass(frozen=True)
class ResultElement:
    span: ByteSpan
    text: str
    metadata: ResultMeta
    disclosures: tuple[OptOutNote, ...]
    parts: tuple[ResultPart, ...]


@dataclass(frozen=True)
class OtherDeclElement:
    span: ByteSpan
    text: str
    line: int
    keyword: str
    name: str
    anchor: str | None
    disclosures: tuple[OptOutNote, ...]
    parts: tuple[OtherPart, ...]


Element = Union[WhitespaceElement, CommentElement, ModuleDocElement, HeaderItemElement, SetupElement,
                OptOutElement, CommandCodeElement, StandingElement, ConventionElement, DischargeElement,
                ResultElement, OtherDeclElement]


@dataclass(frozen=True)
class Document:
    """A parsed and verified render document. `raw` is the source's bytes, the elements' texts
    joined; every nested span slices it."""
    module: str
    namespace: str | None
    source_label: str
    source_bytes: int
    source_sha256: str
    elements: tuple[Element, ...]
    raw: bytes = field(repr=False, compare=False)
    _newlines: tuple[int, ...] = field(repr=False, compare=False)

    @property
    def holds_only_text(self) -> bool:
        """Whether the file has no command at all: only its imports, comments and white space."""
        return all(isinstance(element, (HeaderItemElement, ModuleDocElement, CommentElement, WhitespaceElement))
                   for element in self.elements)

    def slice(self, span: ByteSpan) -> str:
        """The source text of `span`."""
        return self.raw[span.start:span.stop].decode("utf-8")

    def line_of(self, byte: int) -> int:
        """The 1-based source line holding byte offset `byte`."""
        return 1 + bisect.bisect_left(self._newlines, byte)

    def line_before(self, byte: int) -> str:
        """What stands before byte offset `byte` on its source line: as many characters as the
        column there, which is how the checker counts a step's `indent`."""
        return self.raw[self.raw.rfind(b"\n", 0, byte) + 1:byte].decode("utf-8")


def disclosures_of(element: Element) -> tuple[OptOutNote, ...]:
    """Every opt-out or waiver an element carries, its own note for a standalone opt-out."""
    if isinstance(element, OptOutElement):
        return (element.note,)
    if isinstance(element, (SetupElement, CommandCodeElement, StandingElement, ConventionElement,
                            DischargeElement, ResultElement, OtherDeclElement)):
        return element.disclosures
    return ()


def element_line(document: Document, element: Element) -> int:
    """The line an element starts on, as the checker recorded it where it did."""
    if isinstance(element, ResultElement):
        return element.metadata.line
    if isinstance(element, (HeaderItemElement, SetupElement, CommandCodeElement, StandingElement,
                            ConventionElement, DischargeElement, OtherDeclElement)):
        return element.line
    if isinstance(element, OptOutElement):
        return element.note.line
    return document.line_of(element.span.start)


# ---------------------------------------------------------------------------------------------
# The total parse.

_T = TypeVar("_T")
_JsonObject = Mapping[str, object]


class _Decoder:
    """Closed-object decoding with the byte of the innermost span read so far, for error lines. The names in `library`
    are known to be the library's."""

    def __init__(self, raw: bytes, library: frozenset[str] = frozenset()) -> None:
        self.raw = raw
        self.library = library
        self.newlines = tuple(i for i, b in enumerate(raw) if b == 0x0A)
        self.anchor = 0

    def fail(self, message: str, byte: int | None = None) -> DocumentError:
        at = self.anchor if byte is None else byte
        return DocumentError(1 + bisect.bisect_left(self.newlines, at), at, message)

    def obj(self, ctx: str, value: object, keys: Sequence[str]) -> _JsonObject:
        if not isinstance(value, dict):
            raise self.fail(f"{ctx}: expected an object, got {type(value).__name__}")
        actual = set(value)
        own = value.get("span")
        if isinstance(own, dict) and isinstance(own.get("start"), int) and not isinstance(own.get("start"), bool) \
                and 0 <= own["start"] <= len(self.raw):
            self.anchor = own["start"]
        missing = [k for k in keys if k not in actual]
        extra = sorted(actual - set(keys))
        if missing:
            raise self.fail(f"{ctx}: missing required key {missing[0]!r}")
        if extra:
            raise self.fail(f"{ctx}: unexpected key {extra[0]!r}")
        return value

    def nat(self, ctx: str, value: object) -> int:
        if isinstance(value, bool) or not isinstance(value, int):
            raise self.fail(f"{ctx}: expected a natural number, got {json.dumps(value)[:40]}")
        if value < 0:
            raise self.fail(f"{ctx}: expected a natural number, got {value}")
        return value

    def boolean(self, ctx: str, value: object) -> bool:
        if not isinstance(value, bool):
            raise self.fail(f"{ctx}: expected a Boolean, got {json.dumps(value)[:40]}")
        return value

    def string(self, ctx: str, value: object) -> str:
        if not isinstance(value, str):
            raise self.fail(f"{ctx}: expected a string, got {json.dumps(value)[:40]}")
        return value

    def nonempty(self, ctx: str, value: object) -> str:
        text = self.string(ctx, value)
        if not text:
            raise self.fail(f"{ctx}: must be non-empty")
        return text

    def nested(self, ctx: str, value: object, decode: Callable[[str, object], _T]) -> _T:
        """Decode a child; an error inside it with no span of its own names its parent's line."""
        saved = self.anchor
        decoded = decode(ctx, value)
        self.anchor = saved
        return decoded

    def option(self, ctx: str, value: object, decode: Callable[[str, object], _T]) -> _T | None:
        return None if value is None else self.nested(ctx, value, decode)

    def array(self, ctx: str, value: object, decode: Callable[[str, object], _T]) -> tuple[_T, ...]:
        if not isinstance(value, list):
            raise self.fail(f"{ctx}: expected an array, got {type(value).__name__}")
        return tuple(self.nested(f"{ctx}[{i}]", item, decode) for i, item in enumerate(value))

    def enum(self, ctx: str, value: object, allowed: tuple[str, ...]) -> str:
        text = self.string(ctx, value)
        if text not in allowed:
            raise self.fail(f"{ctx}: invalid value {text!r}")
        return text

    def kind(self, ctx: str, value: object) -> tuple[str, _JsonObject]:
        if not isinstance(value, dict):
            raise self.fail(f"{ctx}: expected an object, got {type(value).__name__}")
        return self.string(f"{ctx}.kind", value.get("kind")), value

    def span(self, ctx: str, value: object) -> ByteSpan:
        if value is None:
            raise self.fail(f"{ctx}: span must not be null")
        obj = self.obj(ctx, value, ("start", "end"))
        start = self.nat(f"{ctx}.start", obj["start"])
        stop = self.nat(f"{ctx}.end", obj["end"])
        if start < len(self.raw) or start == 0:
            self.anchor = min(start, len(self.raw))
        return ByteSpan(start, stop)

    def blank(self, ctx: str, value: object) -> ByteSpan:
        """The span of a whitespace unit, which a page does not show: it covers nothing written."""
        span = self.span(ctx, value)
        if written := self.raw[span.start:span.stop].strip(b" \t\r\n"):
            raise self.fail(f"{ctx}: whitespace covers {written.decode('utf-8', 'replace')[:40]!r}")
        return span


_COMMENT_KINDS: Final = ("line", "block")
_OPT_KINDS: Final = ("setOption", "waiver")
_ROLES: Final = ("term", "binder", "type", "chainLink", "pattern", "notationSpan")
_SYMBOL_ROLES: Final = ("infixOp", "infixRel", "prefixOp", "postfixOp", "binderOp",
                        "openDelim", "closeDelim", "separator", "keyword", "other")
_NODE_KINDS: Final = ("app", "pow", "div", "image", "postfixScript", "restriction", "ringArrow", "propArrow",
                      "paren", "delim", "setBuilder", "matchExpr", "letExpr", "quant",
                      "infix", "prefix", "ascribe", "coe", "tacticBlock", "bigOperator", "group")
_TARGET_KINDS: Final = ("decl", "localDisplay", "localHyp")
_RESULT_KINDS: Final = ("theorem", "lemma", "proposition", "corollary", "example", "exercise",
                        "conjecture", "definition")
_CLAUSE_KINDS: Final = ("preamble", "noted", "conclusion", "structureHead", "structureField",
                        "structureAxiom", "definitionBody")
_HEADER_KINDS: Final = ("proof", "proofOf", "caseHeading")


def _comment_kind(d: _Decoder, ctx: str, value: object) -> CommentKind:
    return "line" if d.enum(ctx, value, _COMMENT_KINDS) == "line" else "block"


def _opt_out_note(d: _Decoder, ctx: str, value: object) -> OptOutNote:
    o = d.obj(ctx, value, ("span", "line", "optKind", "tag", "name", "disclosure"))
    span = d.span(f"{ctx}.span", o["span"])
    kind: OptOutKind = "setOption" if d.enum(f"{ctx}.optKind", o["optKind"], _OPT_KINDS) == "setOption" \
        else "waiver"
    return OptOutNote(span, d.nat(f"{ctx}.line", o["line"]), kind,
                      d.nonempty(f"{ctx}.tag", o["tag"]), d.nonempty(f"{ctx}.name", o["name"]),
                      d.nonempty(f"{ctx}.disclosure", o["disclosure"]))


def _formula_node(d: _Decoder, ctx: str, value: object) -> FormulaNode:
    kind, raw = d.kind(ctx, value)
    c = f"{ctx}.{kind}"
    if kind == "ident":
        o = d.obj(c, raw, ("kind", "span", "name", "quoted", "inTactic"))
        name = d.string(f"{c}.name", o["name"])
        return IdentNode(d.span(f"{c}.span", o["span"]), name, d.boolean(f"{c}.quoted", o["quoted"]),
                         d.boolean(f"{c}.inTactic", o["inTactic"]), name in d.library)
    if kind == "proj":
        o = d.obj(c, raw, ("kind", "span", "field", "numeric"))
        return ProjNode(d.span(f"{c}.span", o["span"]), d.string(f"{c}.field", o["field"]),
                        d.boolean(f"{c}.numeric", o["numeric"]))
    if kind == "num":
        o = d.obj(c, raw, ("kind", "span"))
        return NumNode(d.span(f"{c}.span", o["span"]))
    if kind == "str":
        o = d.obj(c, raw, ("kind", "span", "value"))
        return StrNode(d.span(f"{c}.span", o["span"]), d.string(f"{c}.value", o["value"]))
    if kind == "char":
        o = d.obj(c, raw, ("kind", "span", "value"))
        return CharNode(d.span(f"{c}.span", o["span"]), d.string(f"{c}.value", o["value"]))
    if kind == "quotedName":
        o = d.obj(c, raw, ("kind", "span", "name"))
        return QuotedNameNode(d.span(f"{c}.span", o["span"]), d.string(f"{c}.name", o["name"]))
    if kind == "symbol":
        o = d.obj(c, raw, ("kind", "span", "role", "prec"))
        role = d.enum(f"{c}.role", o["role"], _SYMBOL_ROLES)
        return SymbolNode(d.span(f"{c}.span", o["span"]), _as_symbol_role(role),
                          d.option(f"{c}.prec", o["prec"], d.nat))
    if kind == "comment":
        o = d.obj(c, raw, ("kind", "span", "commentKind"))
        return CommentNode(d.span(f"{c}.span", o["span"]), _comment_kind(d, f"{c}.commentKind", o["commentKind"]))
    if kind == "whitespace":
        o = d.obj(c, raw, ("kind", "span"))
        return WhitespaceNode(d.blank(f"{c}.span", o["span"]))
    if kind == "rawSource":
        o = d.obj(c, raw, ("kind", "span"))
        return RawSourceNode(d.span(f"{c}.span", o["span"]))
    if kind == "node":
        o = d.obj(c, raw, ("kind", "nodeKind", "op", "prec", "span", "children"))
        span = d.span(f"{c}.span", o["span"])
        node_kind = _as_node_kind(d.enum(f"{c}.nodeKind", o["nodeKind"], _NODE_KINDS))
        return CompoundNode(span, node_kind, d.option(f"{c}.op", o["op"], d.string),
                            d.option(f"{c}.prec", o["prec"], d.nat),
                            d.array(f"{c}.children", o["children"], lambda x, v: _formula_node(d, x, v)))
    raise d.fail(f"{ctx}: invalid FormulaNode kind {kind!r}")


def _as_symbol_role(text: str) -> SymbolRole:
    roles: dict[str, SymbolRole] = {
        "infixOp": "infixOp", "infixRel": "infixRel", "prefixOp": "prefixOp", "postfixOp": "postfixOp",
        "binderOp": "binderOp", "openDelim": "openDelim", "closeDelim": "closeDelim",
        "separator": "separator", "keyword": "keyword", "other": "other"}
    return roles[text]


def _as_node_kind(text: str) -> FormulaNodeKind:
    kinds: dict[str, FormulaNodeKind] = {
        "app": "app", "pow": "pow", "div": "div", "image": "image", "postfixScript": "postfixScript",
        "restriction": "restriction", "ringArrow": "ringArrow", "propArrow": "propArrow",
        "paren": "paren", "delim": "delim",
        "setBuilder": "setBuilder", "matchExpr": "matchExpr", "letExpr": "letExpr", "quant": "quant",
        "infix": "infix", "prefix": "prefix", "ascribe": "ascribe", "coe": "coe",
        "tacticBlock": "tacticBlock", "bigOperator": "bigOperator", "group": "group"}
    return kinds[text]


def _as_clause_kind(text: str) -> ClauseKind:
    kinds: dict[str, ClauseKind] = {
        "preamble": "preamble", "noted": "noted", "conclusion": "conclusion", "structureHead": "structureHead",
        "structureField": "structureField", "structureAxiom": "structureAxiom", "definitionBody": "definitionBody"}
    return kinds[text]


def _as_result_kind(text: str) -> ResultKind:
    kinds: dict[str, ResultKind] = {
        "theorem": "theorem", "lemma": "lemma", "proposition": "proposition", "corollary": "corollary",
        "example": "example", "exercise": "exercise", "conjecture": "conjecture", "definition": "definition"}
    return kinds[text]


def _as_role(text: str) -> FormulaRole:
    roles: dict[str, FormulaRole] = {"term": "term", "binder": "binder", "type": "type",
                                     "chainLink": "chainLink", "pattern": "pattern",
                                     "notationSpan": "notationSpan"}
    return roles[text]


def _target(d: _Decoder, ctx: str, value: object) -> ResolvedTarget:
    o = d.obj(ctx, value, ("kind", "name", "module"))
    kind_text = d.enum(f"{ctx}.kind", o["kind"], _TARGET_KINDS)
    kind: TargetKind = "decl" if kind_text == "decl" else "localDisplay" if kind_text == "localDisplay" \
        else "localHyp"
    name = d.nonempty(f"{ctx}.name", o["name"])
    module = d.option(f"{ctx}.module", o["module"], d.string)
    if kind == "decl" and not module:
        raise d.fail(f"{ctx}: a declaration target needs a non-empty module")
    if kind != "decl" and module is not None:
        raise d.fail(f"{ctx}: a {kind} target must have module null")
    return ResolvedTarget(kind, name, module)


def _inline(d: _Decoder, ctx: str, value: object) -> Inline:
    kind, raw = d.kind(ctx, value)
    c = f"{ctx}.{kind}"
    if kind == "prose":
        return ProseInline(d.span(f"{c}.span", d.obj(c, raw, ("kind", "span"))["span"]))
    if kind == "formula":
        o = d.obj(c, raw, ("kind", "span", "role", "display", "tree"))
        span = d.span(f"{c}.span", o["span"])
        return FormulaInline(span, _as_role(d.enum(f"{c}.role", o["role"], _ROLES)),
                             d.option(f"{c}.display", o["display"], d.boolean),
                             d.nested(f"{c}.tree", o["tree"], lambda x, v: _formula_node(d, x, v)))
    if kind == "citation":
        o = d.obj(c, raw, ("kind", "span", "targets"))
        span = d.span(f"{c}.span", o["span"])
        targets = d.array(f"{c}.targets", o["targets"], lambda x, v: _target(d, x, v))
        if not targets:
            raise d.fail(f"{c}: a citation needs at least one target")
        return CitationInline(span, targets)
    if kind == "commentTex":
        o = d.obj(c, raw, ("kind", "span", "tex"))
        return CommentTexInline(d.span(f"{c}.span", o["span"]), d.string(f"{c}.tex", o["tex"]))
    if kind == "code":
        return CodeInline(d.span(f"{c}.span", d.obj(c, raw, ("kind", "span"))["span"]))
    if kind == "commandPrefix":
        return CommandPrefixInline(d.span(f"{c}.span", d.obj(c, raw, ("kind", "span"))["span"]))
    if kind == "commentDelim":
        return CommentDelimInline(d.span(f"{c}.span", d.obj(c, raw, ("kind", "span"))["span"]))
    if kind == "comment":
        o = d.obj(c, raw, ("kind", "span", "commentKind", "inline"))
        span = d.span(f"{c}.span", o["span"])
        return CommentInline(span, _comment_kind(d, f"{c}.commentKind", o["commentKind"]),
                             d.array(f"{c}.inline", o["inline"], lambda x, v: _inline(d, x, v)))
    if kind == "whitespace":
        return WhitespaceInline(d.blank(f"{c}.span", d.obj(c, raw, ("kind", "span"))["span"]))
    raise d.fail(f"{ctx}: invalid Inline kind {kind!r}")


def _inlines(d: _Decoder, ctx: str, value: object) -> tuple[Inline, ...]:
    return d.array(ctx, value, lambda x, v: _inline(d, x, v))


def _function_in_one(raw: bytes, inlines: tuple[Inline, ...]) -> tuple[Inline, ...]:
    """The `inlines` of a defining sentence, with the function that it gives by its values in one formula. After `Define`
    the checker lists the names of `Define f x y : A → B by f x y a = …` one by one. Together they are the term `f x y`,
    as they are in the equation, and a row of the notation table prints a term."""
    if not inlines or raw[inlines[0].span.start:inlines[0].span.stop].strip() != b"Define":
        return inlines
    nodes: list[FormulaNode] = []
    for inline in inlines[1:]:
        if isinstance(inline, FormulaInline) and inline.role == "binder" and isinstance(inline.tree, IdentNode):
            nodes.append(inline.tree)
        elif isinstance(inline, WhitespaceInline):
            nodes.append(WhitespaceNode(inline.span))
        elif isinstance(inline, CommentInline):
            nodes.append(CommentNode(inline.span, inline.comment_kind))
        else:
            break
    names = [at for at, node in enumerate(nodes) if isinstance(node, IdentNode)]
    if len(names) < 2:
        return inlines

    def node(kind: FormulaNodeKind, children: Sequence[FormulaNode]) -> CompoundNode:
        return CompoundNode(ByteSpan(children[0].span.start, children[-1].span.stop), kind, None, None, tuple(children))

    function, first, stop = names[0], names[1], names[-1] + 1
    arguments = nodes[first:stop]
    applied = node("app", (*nodes[function:first], arguments[0] if len(arguments) == 1 else node("group", arguments)))
    return (*inlines[:1 + function], FormulaInline(applied.span, "pattern", None, applied), *inlines[1 + stop:])


def _justification(d: _Decoder, ctx: str, value: object) -> Justification:
    o = d.obj(ctx, value, ("span", "indent", "isTactic"))
    return Justification(d.span(f"{ctx}.span", o["span"]), d.nat(f"{ctx}.indent", o["indent"]),
                         d.boolean(f"{ctx}.isTactic", o["isTactic"]))


def _shared_part(d: _Decoder, c: str, kind: str, raw: _JsonObject
                 ) -> CommandPrefixPart | DocCommentPart | AttributesPart | CommentPart | WhitespacePart | None:
    if kind == "commandPrefix":
        return CommandPrefixPart(d.span(f"{c}.span", d.obj(c, raw, ("kind", "span"))["span"]))
    if kind == "docComment":
        o = d.obj(c, raw, ("kind", "span", "inline"))
        return DocCommentPart(d.span(f"{c}.span", o["span"]), _inlines(d, f"{c}.inline", o["inline"]))
    if kind == "attributes":
        return AttributesPart(d.span(f"{c}.span", d.obj(c, raw, ("kind", "span"))["span"]))
    if kind == "comment":
        o = d.obj(c, raw, ("kind", "span", "commentKind", "inline"))
        span = d.span(f"{c}.span", o["span"])
        return CommentPart(span, _comment_kind(d, f"{c}.commentKind", o["commentKind"]),
                           _inlines(d, f"{c}.inline", o["inline"]))
    if kind == "whitespace":
        return WhitespacePart(d.blank(f"{c}.span", d.obj(c, raw, ("kind", "span"))["span"]))
    return None


def _result_part(d: _Decoder, ctx: str, value: object) -> ResultPart:
    kind, raw = d.kind(ctx, value)
    c = f"{ctx}.{kind}"
    shared = _shared_part(d, c, kind, raw)
    if shared is not None:
        return shared
    if kind == "heading":
        o = d.obj(c, raw, ("kind", "span", "lead", "inline"))
        span = d.span(f"{c}.span", o["span"])
        return HeadingPart(span, d.string(f"{c}.lead", o["lead"]), _inlines(d, f"{c}.inline", o["inline"]))
    if kind == "headingCitation":
        o = d.obj(c, raw, ("kind", "span", "inline"))
        return HeadingCitationPart(d.span(f"{c}.span", o["span"]), _inlines(d, f"{c}.inline", o["inline"]))
    if kind == "statementClause":
        o = d.obj(c, raw, ("kind", "span", "clauseKind", "indent", "label", "isListItem", "inline",
                           "justification"))
        span = d.span(f"{c}.span", o["span"])
        clause = d.enum(f"{c}.clauseKind", o["clauseKind"], _CLAUSE_KINDS)
        inlines = _inlines(d, f"{c}.inline", o["inline"])
        return StatementClausePart(span, _as_clause_kind(clause), d.nat(f"{c}.indent", o["indent"]),
                                   d.option(f"{c}.label", o["label"], d.string),
                                   d.boolean(f"{c}.isListItem", o["isListItem"]),
                                   _function_in_one(d.raw, inlines) if clause == "definitionBody" else inlines,
                                   d.option(f"{c}.justification", o["justification"],
                                            lambda x, v: _justification(d, x, v)))
    if kind == "proofHeader":
        o = d.obj(c, raw, ("kind", "span", "headerKind", "indent", "inline"))
        span = d.span(f"{c}.span", o["span"])
        header = d.enum(f"{c}.headerKind", o["headerKind"], _HEADER_KINDS)
        header_kind: ProofHeaderKind = "proof" if header == "proof" else "proofOf" if header == "proofOf" \
            else "caseHeading"
        return ProofHeaderPart(span, header_kind, d.nat(f"{c}.indent", o["indent"]),
                               _inlines(d, f"{c}.inline", o["inline"]))
    if kind == "proofStep":
        o = d.obj(c, raw, ("kind", "span", "indent", "aligned", "relation", "inline", "justification", "children"))
        span = d.span(f"{c}.span", o["span"])
        return ProofStepPart(span, d.nat(f"{c}.indent", o["indent"]), d.boolean(f"{c}.aligned", o["aligned"]),
                             d.option(f"{c}.relation", o["relation"], d.span),
                             _inlines(d, f"{c}.inline", o["inline"]),
                             d.option(f"{c}.justification", o["justification"],
                                      lambda x, v: _justification(d, x, v)),
                             d.array(f"{c}.children", o["children"], lambda x, v: _result_part(d, x, v)))
    if kind == "refusedSentence":
        o = d.obj(c, raw, ("kind", "span", "indent", "form", "reason", "message"))
        span = d.span(f"{c}.span", o["span"])
        return RefusedSentencePart(span, d.nat(f"{c}.indent", o["indent"]), d.string(f"{c}.form", o["form"]),
                                   d.nonempty(f"{c}.reason", o["reason"]),
                                   d.nonempty(f"{c}.message", o["message"]))
    if kind == "rawProof":
        return RawProofPart(d.span(f"{c}.span", d.obj(c, raw, ("kind", "span"))["span"]))
    if kind == "proofSuffix":
        return ProofSuffixPart(d.span(f"{c}.span", d.obj(c, raw, ("kind", "span"))["span"]))
    raise d.fail(f"{ctx}: invalid ResultPart kind {kind!r}")


def _other_part(d: _Decoder, ctx: str, value: object) -> OtherPart:
    kind, raw = d.kind(ctx, value)
    c = f"{ctx}.{kind}"
    shared = _shared_part(d, c, kind, raw)
    if shared is not None:
        return shared
    if kind == "body":
        return BodyPart(d.span(f"{c}.span", d.obj(c, raw, ("kind", "span"))["span"]))
    raise d.fail(f"{ctx}: invalid OtherPart kind {kind!r}")


def _premise(d: _Decoder, ctx: str, value: object) -> PremiseKey:
    o = d.obj(ctx, value, ("source", "item"))
    return PremiseKey(d.nonempty(f"{ctx}.source", o["source"]), d.nonempty(f"{ctx}.item", o["item"]))


def _metadata(d: _Decoder, ctx: str, value: object) -> ResultMeta:
    o = d.obj(ctx, value, ("declKind", "fullName", "shortName", "module", "ref", "title", "conventions",
                           "selectors", "citedPremise", "anchor", "line"))
    kind_text = d.enum(f"{ctx}.declKind", o["declKind"], _RESULT_KINDS)
    return ResultMeta(_as_result_kind(kind_text), d.nonempty(f"{ctx}.fullName", o["fullName"]),
                      d.nonempty(f"{ctx}.shortName", o["shortName"]), d.nonempty(f"{ctx}.module", o["module"]),
                      d.option(f"{ctx}.ref", o["ref"], d.string), d.option(f"{ctx}.title", o["title"], d.string),
                      d.array(f"{ctx}.conventions", o["conventions"], d.string),
                      d.array(f"{ctx}.selectors", o["selectors"], d.string),
                      d.option(f"{ctx}.citedPremise", o["citedPremise"], lambda x, v: _premise(d, x, v)),
                      d.nonempty(f"{ctx}.anchor", o["anchor"]), d.nat(f"{ctx}.line", o["line"]))


def _notes(d: _Decoder, ctx: str, value: object) -> tuple[OptOutNote, ...]:
    return d.array(ctx, value, lambda x, v: _opt_out_note(d, x, v))


def _element(d: _Decoder, ctx: str, value: object) -> Element:
    kind, raw = d.kind(ctx, value)
    c = f"{ctx}.{kind}"

    def head(keys: tuple[str, ...]) -> tuple[_JsonObject, ByteSpan, str]:
        o = d.obj(c, raw, ("kind", "span", "text", *keys))
        return o, d.span(f"{c}.span", o["span"]), d.string(f"{c}.text", o["text"])

    if kind == "whitespace":
        o, _, text = head(())
        return WhitespaceElement(d.blank(f"{c}.span", o["span"]), text)
    if kind == "comment":
        o, span, text = head(("commentKind", "isLicenseHeader", "inline"))
        return CommentElement(span, text, _comment_kind(d, f"{c}.commentKind", o["commentKind"]),
                              d.boolean(f"{c}.isLicenseHeader", o["isLicenseHeader"]),
                              _inlines(d, f"{c}.inline", o["inline"]))
    if kind == "moduleDoc":
        o, span, text = head(("inline",))
        return ModuleDocElement(span, text, _inlines(d, f"{c}.inline", o["inline"]))
    if kind == "headerItem":
        o, span, text = head(("line",))
        return HeaderItemElement(span, text, d.nat(f"{c}.line", o["line"]))
    if kind == "setup":
        o, span, text = head(("line", "disclosures"))
        return SetupElement(span, text, d.nat(f"{c}.line", o["line"]), _notes(d, f"{c}.disclosures", o["disclosures"]))
    if kind == "optOut":
        o, span, text = head(("note",))
        return OptOutElement(span, text, _opt_out_note(d, f"{c}.note", o["note"]))
    if kind == "commandCode":
        o, span, text = head(("line", "disclosures"))
        return CommandCodeElement(span, text, d.nat(f"{c}.line", o["line"]),
                                  _notes(d, f"{c}.disclosures", o["disclosures"]))
    if kind in ("standing", "convention"):
        o, span, text = head(("line", "disclosures", "inline"))
        args = (span, text, d.nat(f"{c}.line", o["line"]), _notes(d, f"{c}.disclosures", o["disclosures"]),
                _inlines(d, f"{c}.inline", o["inline"]))
        return StandingElement(*args) if kind == "standing" else ConventionElement(*args)
    if kind == "discharge":
        o, span, text = head(("line", "premise", "provedByModule", "provedByFullName", "disclosures", "inline"))
        return DischargeElement(span, text, d.nat(f"{c}.line", o["line"]), _premise(d, f"{c}.premise", o["premise"]),
                                d.nonempty(f"{c}.provedByModule", o["provedByModule"]),
                                d.nonempty(f"{c}.provedByFullName", o["provedByFullName"]),
                                _notes(d, f"{c}.disclosures", o["disclosures"]),
                                _inlines(d, f"{c}.inline", o["inline"]))
    if kind == "result":
        o, span, text = head(("metadata", "disclosures", "parts"))
        return ResultElement(span, text, _metadata(d, f"{c}.metadata", o["metadata"]),
                             _notes(d, f"{c}.disclosures", o["disclosures"]),
                             d.array(f"{c}.parts", o["parts"], lambda x, v: _result_part(d, x, v)))
    if kind == "otherDecl":
        o, span, text = head(("line", "keyword", "name", "anchor", "disclosures", "parts"))
        return OtherDeclElement(span, text, d.nat(f"{c}.line", o["line"]), d.nonempty(f"{c}.keyword", o["keyword"]),
                                d.nonempty(f"{c}.name", o["name"]), d.option(f"{c}.anchor", o["anchor"], d.string),
                                _notes(d, f"{c}.disclosures", o["disclosures"]),
                                d.array(f"{c}.parts", o["parts"], lambda x, v: _other_part(d, x, v)))
    raise d.fail(f"{ctx}: invalid Element kind {kind!r}")


def _raw_bytes(top: object) -> bytes:
    """The source bytes as the elements' texts give them, read leniently so that a decode error
    can name a line; the strict decode and the partition check follow."""
    if not isinstance(top, dict) or not isinstance(top.get("elements"), list):
        return b""
    texts = (e.get("text") for e in top["elements"] if isinstance(e, dict))
    return "".join(t for t in texts if isinstance(t, str)).encode("utf-8")


def parse_document(data: str | bytes) -> Document:
    """The one total parse of an `arta-render-doc/1` JSON document, verified against its own bytes.
    Raises `DocumentError` naming a 1-based line on any fault."""
    try:
        top = json.loads(data)
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        raise DocumentError(1, 0, f"not JSON: {exc}") from exc
    raw = _raw_bytes(top)
    document = _document(_Decoder(raw), top)
    library = frozenset(name for name in NUMBER_SETS if name.encode() in raw) - _names_that_may_be_bound(document)
    return _document(_Decoder(raw, library), top) if library else document


def _document(d: _Decoder, top: object) -> Document:
    o = d.obj("Document", top, ("schema", "module", "namespace", "sourceLabel", "sourceBytes",
                                "sourceSha256", "elements"))
    schema = d.string("Document.schema", o["schema"])
    if schema != SCHEMA_VERSION:
        raise d.fail(f"unexpected schema {schema!r}, expected {SCHEMA_VERSION!r}", 0)
    module = d.nonempty("Document.module", o["module"])
    namespace = d.option("Document.namespace", o["namespace"], d.string)
    label = d.nonempty("Document.sourceLabel", o["sourceLabel"])
    size = d.nat("Document.sourceBytes", o["sourceBytes"])
    digest = d.string("Document.sourceSha256", o["sourceSha256"])
    elements = d.array("Document.elements", o["elements"], lambda x, v: _element(d, x, v))
    document = Document(module, namespace, label, size, digest, elements, d.raw, d.newlines)
    _verify(d, document)
    return document


# ---------------------------------------------------------------------------------------------
# Names of number sets. A document says how a name is spelled and not what constant it stands for, and a text may call
# something of its own `Nat`. So a name is the library's for certain only in a document that uses it for a type and
# nowhere else.

_OPERATORS: Final = frozenset({"infixOp", "infixRel", "prefixOp", "postfixOp"})
# In Lean code, which a document keeps as text, only what directly follows a colon is known to be a type. The last part
# of `Small.Nat` counts, since `Nat` may stand for that name too, and `Nat.succ` is another name.
_NAMED_IN_CODE: Final = re.compile(rf"(?<!:)(?<!: )(?<![\w'!?])(?:{'|'.join(NUMBER_SETS)})(?![\w'!?]|\.\w)")


def _names_that_may_be_bound(document: Document) -> frozenset[str]:
    """The last part of every name that `document` writes elsewhere than in a type: there it may be a variable, a field or
    a declaration. A comment gives no name a meaning, and a justification gives none beyond itself."""
    def names(node: object) -> Iterator[str]:
        match node:
            case CommentElement() | ModuleDocElement() | DocCommentPart() | CommentPart() | CommentInline() \
                    | Justification() | RawProofPart():
                pass
            case FormulaInline(role=role, tree=tree):
                yield from _names_outside_types(tree, document, role == "type")
            case SetupElement() | CommandCodeElement() | CommandPrefixPart() | BodyPart() | RefusedSentencePart() \
                    | ProofSuffixPart():
                yield from _NAMED_IN_CODE.findall(document.slice(node.span))
            case ResultMeta(full_name=name):
                yield from _NAMED_IN_CODE.findall(name)
            case tuple():
                for item in node:
                    yield from names(item)
            case _ if is_dataclass(node):
                for member in fields(node):
                    yield from names(getattr(node, member.name))
    return frozenset(names(document.elements))


def _names_outside_types(node: FormulaNode, document: Document, within: bool) -> Iterator[str]:
    """The last part of each name in `node`, a part of a formula, but those in types. A type begins after a colon or `∈`,
    goes on over parentheses and the operators between its terms, and ends at any other sign. `node` may stand `within`
    a type: there `∀ n : A, B` is one after its comma too, and the `n` of `(n : A) → B` is a variable."""
    if isinstance(node, IdentNode):
        *space, name = node.name.split(".")
        if space or not within:
            yield name
    elif isinstance(node, RawSourceNode):
        yield from _NAMED_IN_CODE.findall(document.slice(node.span))
    elif isinstance(node, CompoundNode):
        written = [child for child in node.children if not isinstance(child, (WhitespaceNode, CommentNode))]
        in_type, of_all = within, document.raw.startswith("∀".encode(), node.span.start)
        for part, following in zip_longest(written, written[1:]):
            if isinstance(part, SymbolNode):
                sign = document.slice(part.span)
                in_type = sign in (":", "∈") or within and of_all and sign == "," \
                    or in_type and (sign == "(" or part.role in _OPERATORS)
            else:
                named = following is not None and document.raw.startswith(b":", following.span.start)
                yield from _names_outside_types(part, document, in_type and not named)


# ---------------------------------------------------------------------------------------------
# Partition verification (the checker's `Document.verifyPartition`, line for line).


def _boundary(raw: bytes, i: int) -> bool:
    return i == len(raw) or (i < len(raw) and (raw[i] < 0x80 or raw[i] >= 0xC0))


def _check_span(d: _Decoder, ctx: str, s: ByteSpan, lo: int, hi: int) -> None:
    if not (lo <= s.start < s.stop <= hi <= len(d.raw)):
        raise d.fail(f"{ctx}: span [{s.start}, {s.stop}) out of bounds [{lo}, {hi})", min(s.start, len(d.raw)))
    if not _boundary(d.raw, s.start):
        raise d.fail(f"{ctx}: span start {s.start} is not a UTF-8 character boundary", s.start)
    if not _boundary(d.raw, s.stop):
        raise d.fail(f"{ctx}: span end {s.stop} is not a UTF-8 character boundary", s.stop)


def _verify_formula(d: _Decoder, node: FormulaNode, expected: ByteSpan) -> None:
    if node.span != expected:
        raise d.fail(f"FormulaNode span [{node.span.start}, {node.span.stop}) does not match expected "
                     f"[{expected.start}, {expected.stop})", min(node.span.start, len(d.raw)))
    _check_span(d, "FormulaNode", node.span, expected.start, expected.stop)
    if isinstance(node, CompoundNode):
        cur = node.span.start
        for child in node.children:
            if child.span.start != cur:
                raise d.fail(f"FormulaNode.node child starts at {child.span.start}, expected {cur}", cur)
            _verify_formula(d, child, child.span)
            cur = child.span.stop
        if cur != node.span.stop:
            raise d.fail(f"FormulaNode.node children ended at {cur}, expected {node.span.stop}", cur)
        if node.node_kind == "bigOperator" and big_operator(node, d.raw) is None:
            raise d.fail("FormulaNode.bigOperator is not its sign, a range, one comma and a body", node.span.start)
        if node.node_kind == "propArrow":
            written = [c for c in node.children if not isinstance(c, (WhitespaceNode, CommentNode))]
            if not (node.op == "→" and node.prec == 25 and len(written) == 3
                    and isinstance(written[1], SymbolNode)
                    and d.raw[written[1].span.start:written[1].span.stop] == "→".encode("utf-8")):
                raise d.fail("FormulaNode.propArrow is not an antecedent, →, and a consequent", node.span.start)


def _verify_inlines(d: _Decoder, ctx: str, inlines: Sequence[Inline], lo: int, hi: int) -> None:
    cur = lo
    for inl in inlines:
        s = inl.span
        if s.start != cur:
            raise d.fail(f"{ctx}: Inline starts at {s.start}, expected {cur}", cur)
        _check_span(d, ctx, s, lo, hi)
        if isinstance(inl, FormulaInline):
            if inl.role == "notationSpan":
                k = 0
                while s.start + k < s.stop and d.raw[s.start + k] == 0x60:
                    k += 1
                if k == 0 or s.start + 2 * k >= s.stop:
                    raise d.fail(f"{ctx}: notationSpan [{s.start}, {s.stop}) lacks matching backtick fences", s.start)
                if any(d.raw[s.stop - k + i] != 0x60 for i in range(k)):
                    raise d.fail(f"{ctx}: notationSpan [{s.start}, {s.stop}) closing backtick fence mismatch", s.start)
                _verify_formula(d, inl.tree, ByteSpan(s.start + k, s.stop - k))
            else:
                _verify_formula(d, inl.tree, s)
        elif isinstance(inl, CommentInline):
            _verify_inlines(d, f"{ctx}.comment", inl.inline, s.start, s.stop)
        cur = s.stop
    if cur != hi:
        raise d.fail(f"{ctx}: Inline partition ended at {cur}, expected {hi}", cur)


def _verify_parts(d: _Decoder, ctx: str, parts: Sequence[ResultPart], lo: int, hi: int) -> None:
    cur = lo
    for part in parts:
        s = part.span
        if s.start != cur:
            raise d.fail(f"{ctx}: ResultPart starts at {s.start}, expected {cur}", cur)
        _check_span(d, ctx, s, lo, hi)
        if isinstance(part, (DocCommentPart, HeadingPart, HeadingCitationPart, ProofHeaderPart, CommentPart)):
            _verify_inlines(d, f"{ctx}.{type(part).__name__}", part.inline, s.start, s.stop)
        elif isinstance(part, StatementClausePart):
            j = part.justification
            if j is None:
                _verify_inlines(d, f"{ctx}.statementClause", part.inline, s.start, s.stop)
            else:
                _check_span(d, f"{ctx}.statementClause.justification", j.span, s.start, s.stop)
                if j.span.stop != s.stop:
                    raise d.fail(f"{ctx}.statementClause justification ends at {j.span.stop}, expected {s.stop}",
                                 j.span.stop)
                _verify_inlines(d, f"{ctx}.statementClause", part.inline, s.start, j.span.start)
        elif isinstance(part, ProofStepPart):
            j = part.justification
            inline_stop = j.span.start if j is not None else \
                part.children[0].span.start if part.children else s.stop
            _verify_inlines(d, f"{ctx}.proofStep.inline", part.inline, s.start, inline_stop)
            if part.relation is not None:
                _verify_relation(d, f"{ctx}.proofStep", part, part.relation)
            pcur = inline_stop
            if j is not None:
                _check_span(d, f"{ctx}.proofStep.justification", j.span, s.start, s.stop)
                pcur = j.span.stop
            if part.children:
                _verify_parts(d, f"{ctx}.proofStep.children", part.children, pcur, s.stop)
            elif pcur != s.stop:
                raise d.fail(f"{ctx}.proofStep ended at {pcur}, expected {s.stop}", pcur)
        cur = s.stop
    if cur != hi:
        raise d.fail(f"{ctx}: ResultPart partition ended at {cur}, expected {hi}", cur)


def _has_symbol_at(tree: FormulaNode, span: ByteSpan) -> bool:
    """Whether `tree` writes one sign, a leaf of its own, at `span`."""
    return isinstance(tree, SymbolNode) and tree.span == span \
        or isinstance(tree, CompoundNode) and any(_has_symbol_at(child, span) for child in tree.children)


def _verify_relation(d: _Decoder, ctx: str, step: ProofStepPart, relation: ByteSpan) -> None:
    if step.aligned:
        raise d.fail(f"{ctx} is a link of a chain and its first claim at once", step.span.start)
    if not any(isinstance(inline, FormulaInline) and _has_symbol_at(inline.tree, relation) for inline in step.inline):
        raise d.fail(f"{ctx} relation [{relation.start}, {relation.stop}) is no sign of the step's formulas",
                     relation.start)


def _verify_heading_citation(d: _Decoder, result: ResultElement) -> None:
    """A citation stands right after the heading, exactly where the metadata names a cited premise.
    The page sets it with the heading, so a clause marked as one would leave the statement."""
    written = [part for part in result.parts if not isinstance(part, (WhitespacePart, CommentPart))]
    for before, part in zip([None, *written], written):
        if isinstance(part, HeadingCitationPart) and not isinstance(before, HeadingPart):
            raise d.fail("Element.result: a citation does not follow the heading", part.span.start)
    citation = next((part for part in written if isinstance(part, HeadingCitationPart)), None)
    if citation is not None and result.metadata.cited_premise is None:
        raise d.fail("Element.result: the metadata of a cited result names no cited premise", citation.span.start)
    if citation is None and result.metadata.cited_premise is not None:
        raise d.fail("Element.result: a result with a cited premise has no citation after its heading",
                     result.span.start)


def _verify_other_parts(d: _Decoder, parts: Sequence[OtherPart], lo: int, hi: int) -> None:
    cur = lo
    for part in parts:
        s = part.span
        if s.start != cur:
            raise d.fail(f"OtherPart starts at {s.start}, expected {cur}", cur)
        _check_span(d, "OtherPart", s, lo, hi)
        if isinstance(part, (DocCommentPart, CommentPart)):
            _verify_inlines(d, f"OtherPart.{type(part).__name__}", part.inline, s.start, s.stop)
        cur = s.stop
    if cur != hi:
        raise d.fail(f"OtherPart partition ended at {cur}, expected {hi}", cur)


def _verify(d: _Decoder, doc: Document) -> None:
    raw = d.raw
    if doc.source_bytes != len(raw):
        raise d.fail(f"Document.sourceBytes ({doc.source_bytes}) != the elements' bytes ({len(raw)})", 0)
    if hashlib.sha256(raw).hexdigest() != doc.source_sha256:
        raise d.fail(f"Document.sourceSha256 ({doc.source_sha256}) does not match the elements' bytes", 0)
    if not raw:
        if doc.elements:
            raise d.fail("an empty file must have no elements", 0)
        return
    cur = 0
    for element in doc.elements:
        s = element.span
        if s.start != cur:
            raise d.fail(f"Element starts at {s.start}, expected {cur}", min(cur, len(raw)))
        _check_span(d, "Element", s, 0, len(raw))
        if element.text.encode("utf-8") != raw[s.start:s.stop]:
            raise d.fail(f"Element.text does not match its span [{s.start}, {s.stop})", s.start)
        for note in disclosures_of(element):
            _check_span(d, "OptOutNote", note.span, s.start, s.stop)
        if isinstance(element, OptOutElement) and element.note.span != s:
            raise d.fail("Element.optOut note.span does not equal the element's span", s.start)
        if isinstance(element, (CommentElement, ModuleDocElement, StandingElement, ConventionElement,
                                DischargeElement)):
            _verify_inlines(d, f"Element.{type(element).__name__}", element.inline, s.start, s.stop)
        elif isinstance(element, ResultElement):
            _verify_parts(d, "Element.result", element.parts, s.start, s.stop)
            _verify_heading_citation(d, element)
        elif isinstance(element, OtherDeclElement):
            _verify_other_parts(d, element.parts, s.start, s.stop)
        cur = s.stop
    if cur != len(raw):
        raise d.fail(f"Element partition ended at {cur}, expected {len(raw)}", cur)


# ---------------------------------------------------------------------------------------------
# ElementEmitter: every unit closed once, in order, and every emitted fragment on the page.


class DroppedContentError(ValueError):
    """A unit of the document was not accounted for, was emitted empty, or did not reach the page."""


UnitId = tuple[int, ...]
UnitKind = Literal["element", "part", "inline", "justification", "disclosure"]


@dataclass(frozen=True)
class Unit:
    uid: UnitId
    kind: UnitKind
    name: str            # the variant, `ResultElement`, `ProseInline`, …
    span: ByteSpan
    may_layout: bool     # whether this unit carries nothing a reader must see


@dataclass(frozen=True)
class EmittedFragment:
    uid: UnitId
    fragment: str
    visible: str


_LAYOUT_ONLY: Final = frozenset({"WhitespaceElement", "WhitespacePart", "WhitespaceInline",
                                 "CommentDelimInline", "HeaderItemElement"})
_MARKDOWN_MARKS: Final = re.compile(r"[\s*#>|:+-]*")
_PLACEHOLDER: Final = re.compile("\x00([0-9]+)\x00")
_LATEX_COMMENT: Final = re.compile(r"(?<!\\)%[^\n]*")
# What LaTeX shows no reader: an environment's delimiters and arguments, a command's name and
# numeric argument (`\penalty9000`), a length (`\hspace{2\fontdimen2\font}`, `\setlength`), a
# grouping brace, a cell separator. An escaped special (`\%`, `\{`) shows as itself; a command that
# separates words, as a block tag does in HTML, shows as a space.
_LATEX_MARKUP: Final = re.compile(r"\\(?:begin|end)\{[^{}]*\}(?:\{[^{}]*\}|\[[^\]]*\])*|\\[hv]space\*?\{[^{}]*\}"
                                  r"|\\setlength\{[^{}]*\}\{[^{}]*\}"
                                  r"|\\([{}%$&#_])|\\([A-Za-z@]+)\*?(?:\[[^\]]*\])?-?[0-9]*"
                                  r"|\\[\\,;:! ]|[&~]|[{}]")
_LATEX_BRACE: Final = re.compile(r"\\.|[{}]", re.S)
_LATEX_MEASURED: Final = r"\settowidth"
_LATEX_WORD_BREAKS: Final = frozenset({"par", "noindent", "newline", "linebreak", "quad", "qquad", "enspace",
                                       "item", "hline", "section", "subsection", "subsubsection", "paragraph",
                                       "textbackslash", "textasciitilde", "textasciicircum"})


def _latex_shown(match: re.Match[str]) -> str:
    escaped, command = match.group(1), match.group(2)
    if escaped is not None:
        return escaped
    if command is not None:
        return " " if command in _LATEX_WORD_BREAKS else ""
    return "" if match.group(0) in "{}" else " "


def _argument_stop(text: str, start: int) -> int:
    """Where the TeX argument whose brace opens at `start` ends."""
    depth = 0
    for brace in _LATEX_BRACE.finditer(text, start):
        depth += {"{": 1, "}": -1}.get(brace[0], 0)
        if depth == 0:
            return brace.end()
    raise ValueError(f"a TeX argument without its closing brace: {text[start:start + 60]!r}")


def _without_measured(text: str) -> str:
    """LaTeX without each `\\settowidth{length}{text}`, whose text is measured and not set."""
    while (at := text.find(_LATEX_MEASURED + "{")) >= 0:
        text = text[:at] + text[_argument_stop(text, _argument_stop(text, at + len(_LATEX_MEASURED))):]
    return text


# Tags at whose boundary a browser separates words: a table's cells, a list's items, paragraphs.
_BLOCK_TAGS: Final = frozenset({"address", "article", "aside", "blockquote", "br", "dd", "details", "div",
                                "dl", "dt", "figcaption", "figure", "footer", "h1", "h2", "h3", "h4", "h5",
                                "h6", "header", "hr", "li", "main", "nav", "ol", "p", "pre", "section",
                                "summary", "table", "tbody", "td", "tfoot", "th", "thead", "tr", "ul"})


class _Text(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.parts: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag in _BLOCK_TAGS:
            self.parts.append(" ")

    def handle_endtag(self, tag: str) -> None:
        if tag in _BLOCK_TAGS:
            self.parts.append(" ")

    def handle_data(self, data: str) -> None:
        self.parts.append(data)


def visible_text(fragment: str, *, latex: bool = False) -> str:
    """What a reader sees of `fragment`: HTML without tags or comments, or LaTeX without comments
    and markup; a formula's placeholder counts as visible. Whitespace is collapsed."""
    text = _PLACEHOLDER.sub(lambda m: f"\u27e6{m.group(1)}\u27e7", fragment)
    if latex:
        text = _LATEX_MARKUP.sub(_latex_shown, _without_measured(_LATEX_COMMENT.sub("", text)))
    else:
        parser = _Text()
        parser.feed(text)
        parser.close()
        text = "".join(parser.parts)
    return " ".join(text.split())


def has_visible_content(fragment: str, *, latex: bool = False) -> bool:
    return bool(visible_text(fragment, latex=latex))


def _contains_in_order(haystack: str, needles: Sequence[str]) -> int | None:
    """The index of the first needle not found in order in `haystack`, or None."""
    cursor = 0
    for index, needle in enumerate(needles):
        if not needle:
            continue
        found = haystack.find(needle, cursor)
        if found < 0:
            return index
        cursor = found + len(needle)
    return None


def _inline_units(inlines: Sequence[Inline], path: UnitId) -> Iterator[Unit]:
    for i, inl in enumerate(inlines):
        uid = (*path, i)
        name = type(inl).__name__
        if isinstance(inl, CommentInline):
            empty = all(isinstance(x, (CommentDelimInline, WhitespaceInline)) for x in inl.inline)
            yield Unit(uid, "inline", name, inl.span, empty)
            yield from _inline_units(inl.inline, uid)
        else:
            yield Unit(uid, "inline", name, inl.span, name in _LAYOUT_ONLY)


def _inside(inner: ByteSpan, outer: ByteSpan) -> bool:
    return outer.start <= inner.start and inner.stop <= outer.stop


def _part_units(parts: Sequence[ResultPart | OtherPart], path: UnitId,
                notes: Sequence[OptOutNote]) -> Iterator[Unit]:
    for i, part in enumerate(parts):
        uid = (*path, i)
        name = type(part).__name__
        if isinstance(part, (DocCommentPart, CommentPart)):
            empty = all(isinstance(x, (CommentDelimInline, WhitespaceInline)) for x in part.inline)
            yield Unit(uid, "part", name, part.span, empty)
            yield from _inline_units(part.inline, uid)
        elif isinstance(part, (AttributesPart, CommandPrefixPart)):
            # Bare attributes and a prefix such as `set_option maxHeartbeats … in` are layout; an
            # opt-out or waiver inside them reaches the page through its disclosure.
            yield Unit(uid, "part", name, part.span, True)
        elif isinstance(part, (HeadingPart, HeadingCitationPart, ProofHeaderPart)):
            yield Unit(uid, "part", name, part.span, False)
            yield from _inline_units(part.inline, uid)
        elif isinstance(part, StatementClausePart):
            yield Unit(uid, "part", name, part.span, False)
            yield from _inline_units(part.inline, uid)
            if part.justification is not None:
                yield Unit((*uid, len(part.inline)), "justification", "Justification", part.justification.span, False)
        elif isinstance(part, ProofStepPart):
            yield Unit(uid, "part", name, part.span, False)
            yield from _inline_units(part.inline, uid)
            if part.justification is not None:
                yield Unit((*uid, len(part.inline)), "justification", "Justification", part.justification.span, False)
            yield from _part_units(part.children, (*uid, len(part.inline) + 1), notes)
        else:
            yield Unit(uid, "part", name, part.span, name in _LAYOUT_ONLY)


def document_units(document: Document) -> tuple[Unit, ...]:
    """Every unit of `document` in reading order: elements, parts, inline leaves, justifications
    and disclosures. A unit's id is its path of indices; a container precedes what it holds."""
    units: list[Unit] = []
    for i, element in enumerate(document.elements):
        uid: UnitId = (i,)
        name = type(element).__name__
        notes = disclosures_of(element)
        if isinstance(element, CommentElement):
            empty = all(isinstance(x, (CommentDelimInline, WhitespaceInline)) for x in element.inline)
            units.append(Unit(uid, "element", name, element.span, element.is_license_header or empty))
        elif isinstance(element, SetupElement):
            units.append(Unit(uid, "element", name, element.span, not element.disclosures))
        else:
            units.append(Unit(uid, "element", name, element.span, name in _LAYOUT_ONLY))
        for n, note in enumerate(notes):
            units.append(Unit((i, -1 - n), "disclosure", "OptOutNote", note.span, False))
        if isinstance(element, CommentElement) and element.is_license_header:  # a page leaves out its words too
            units.extend(replace(unit, may_layout=True) for unit in _inline_units(element.inline, (i, 0)))
        elif isinstance(element, (CommentElement, ModuleDocElement, StandingElement, ConventionElement,
                                  DischargeElement)):
            units.extend(_inline_units(element.inline, (i, 0)))
        elif isinstance(element, (ResultElement, OtherDeclElement)):
            units.extend(_part_units(element.parts, (i, 0), notes))
    return tuple(units)


class ElementEmitter:
    """Closes every unit of one document once, in reading order, by `emit`, `layout` or `omit`,
    and checks through `wrap` and `finalize` that every emitted fragment reaches the page."""

    def __init__(self, units: Sequence[Unit], *, latex: bool = False) -> None:
        self.units: Mapping[UnitId, Unit] = {u.uid: u for u in units}
        self.order: tuple[UnitId, ...] = tuple(u.uid for u in units)
        self.closed: dict[UnitId, str] = {}
        self.latex = latex
        self.top: list[EmittedFragment] = []

    @classmethod
    def of_document(cls, document: Document, *, latex: bool = False) -> ElementEmitter:
        return cls(document_units(document), latex=latex)

    def unit(self, uid: UnitId) -> Unit:
        unit = self.units.get(uid)
        if unit is None:
            raise DroppedContentError(f"unknown unit {uid}")
        return unit

    def _close(self, uid: UnitId, how: str) -> Unit:
        unit = self.unit(uid)
        if uid in self.closed:
            raise DroppedContentError(f"unit {uid} ({unit.name}) closed twice: {self.closed[uid]}, then {how}")
        self.closed[uid] = how
        return unit

    def emit(self, uid: UnitId, fragment: str) -> EmittedFragment:
        """A visible unit, written as `fragment`, which must show something."""
        return self.emit_pieces(uid, (fragment,))[0]

    def emit_pieces(self, uid: UnitId, pieces: Sequence[str]) -> list[EmittedFragment]:
        """A visible unit that its container sets in several places, as a calculation sets its first
        formula on both sides of a column: each piece shows something and must reach the page."""
        unit = self.unit(uid)
        emitted = [EmittedFragment(uid, piece, visible_text(piece, latex=self.latex)) for piece in pieces]
        for piece in emitted:
            if not piece.visible:
                raise DroppedContentError(f"unit {uid} ({unit.name}, bytes {unit.span.start}-{unit.span.stop}) "
                                          f"emitted with no visible content: {piece.fragment[:80]!r}")
        self._close(uid, "emit")
        if len(uid) == 1:
            self.top.extend(emitted)
        return emitted

    def layout(self, uid: UnitId, reason: str) -> None:
        """A unit that carries nothing a reader must see: whitespace, delimiters, bare attributes."""
        unit = self.unit(uid)
        if not unit.may_layout:
            raise DroppedContentError(f"unit {uid} ({unit.name}, bytes {unit.span.start}-{unit.span.stop}) "
                                      f"may not be treated as layout ({reason})")
        self._close(uid, f"layout: {reason}")

    def marks(self, uid: UnitId, text: str) -> None:
        """A piece `text` of a comment that holds only marks of Markdown, which a reader sees as what they
        make: a list, a table's cells, an emphasis."""
        if not _MARKDOWN_MARKS.fullmatch(text):
            raise DroppedContentError(f"unit {uid} ({self.unit(uid).name}) holds {text.strip()!r}, "
                                      "which the page does not show")
        self._close(uid, "Markdown marks")

    def omit(self, uid: UnitId, reason: Literal["not selected", "justifications hidden"]) -> None:
        """A unit not shown: an element outside `--only` with all it holds, or a hidden justification."""
        unit = self.unit(uid)
        if reason == "justifications hidden" and unit.kind != "justification":
            raise DroppedContentError(f"unit {uid} ({unit.name}) is not a justification")
        if reason == "not selected" and len(uid) != 1:
            raise DroppedContentError(f"unit {uid} ({unit.name}) is not an element")
        self._close(uid, f"omit: {reason}")
        if reason == "not selected":
            for other in self.order:
                if len(other) > 1 and other[0] == uid[0]:
                    self._close(other, "omit: inside an unselected element")

    def wrap(self, uid: UnitId, assembled: str, children: Sequence[EmittedFragment]) -> EmittedFragment:
        """Emit container `uid` as `assembled`, which must hold every child's visible text in order."""
        visible = visible_text(assembled, latex=self.latex)
        missing = _contains_in_order(visible, [c.visible for c in children])
        if missing is not None:
            child = children[missing]
            raise DroppedContentError(f"unit {child.uid} ({self.unit(child.uid).name}) emitted "
                                      f"{child.visible[:60]!r} but container {uid} lost it")
        return self.emit(uid, assembled)

    def joined(self, assembled: str, parts: Sequence[EmittedFragment]) -> EmittedFragment:
        """A group of closed units that is no unit itself, as a calculation's rows are. It holds each
        part as that was written, in order, so that no part can show for another."""
        missing = _contains_in_order(assembled, [part.fragment for part in parts])
        if missing is not None:
            part = parts[missing]
            raise DroppedContentError(f"unit {part.uid} ({self.unit(part.uid).name}) emitted "
                                      f"{part.visible[:60]!r} but its group changed or lost it")
        return EmittedFragment(parts[0].uid, assembled, visible_text(assembled, latex=self.latex))

    def finalize(self, page: str) -> None:
        """Every unit closed, and every top-level fragment's visible text on `page`, in order."""
        open_units = [uid for uid in self.order if uid not in self.closed]
        if open_units:
            unit = self.units[open_units[0]]
            raise DroppedContentError(f"{len(open_units)} unit(s) never accounted for, first {unit.uid} "
                                      f"({unit.name}, bytes {unit.span.start}-{unit.span.stop})")
        visible = visible_text(page, latex=self.latex)
        missing = _contains_in_order(visible, [f.visible for f in self.top])
        if missing is not None:
            fragment = self.top[missing]
            raise DroppedContentError(f"element {fragment.uid} ({self.units[fragment.uid].name}) emitted "
                                      f"{fragment.visible[:60]!r} but the final page lost it")
