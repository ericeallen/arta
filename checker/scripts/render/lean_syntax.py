"""Formulas read from Lean's parse: the trees `ParseTrees.lean` writes, as the renderer's terms.

Lean's parse settles what the text reader (`lean_terms`) can only reconstruct, the precedences
of every operator, Mathlib's and a file's own. Each tree node of a kind this module knows becomes
the same `Term` the text reader would build, so the typesetter and its table are unchanged; a
node of a kind it does not know is `Unsupported`, and the formula is left to the text reader.

The page asks for a formula by its text. `LeanFormulas` finds it by the text's tokens: the source
a node spans, without its spaces and comments, is the key it is filed under, so a slot's text is
matched exactly, wherever the file's layout put it, and never by position arithmetic. A key two
nodes file differently (a notation Lean reads two ways, by context) is not trusted.

A sentence's words and slots come from its parse too (`sentence_segments`): ArtaReader's grammar
says which of a sentence's parts are formulas, which the text reader (`sentences`) can only guess
from its stop phrases. A binding, `Let x : T = t`, keeps the text reader's layout; its parts are
still read from the parse.
"""

from __future__ import annotations

import json
import re
import subprocess
from bisect import bisect_right
from pathlib import Path
from collections import Counter
from collections.abc import Callable, Iterator
from dataclasses import dataclass, replace, field
from typing import Final, Union

from render.options import OptionSetting, ParsedOptions
from render.sentences import Binding, Formula, Segment, Words, segments as text_segments
from render.source_comments import comments_in, token_comments, without_comments
from render.surface import Part, _parts, with_label_math
from render.lean_terms import (
    DeclaredNotation,
    InfixRule,
    notation_of,
    HOM_ARROWS, POSTFIX, Anon, App, Ascribe, Binder, Char, Coe, Delim, Hole, Hom, IfThenElse, Index, Infix,
    Match, MatchAlternative, ModEq,
    Do, NamedArg, Name, Num, ParseError, PatternBinder, Postfix, Prefix, Proj, Quant, Quotation, QuotedName,
    SetBuilder, SetLit, Str, StructInst, Term, Tuple, parse_term,
)


class Unsupported(ParseError):
    """A node of a kind this module does not translate."""


# ---------------------------------------------------------------------------------------------
# The trees.

Span = Union[tuple[int, int], None]


@dataclass(frozen=True)
class Atom:
    text: str
    span: Span


@dataclass(frozen=True)
class Ident:
    name: str
    span: Span


@dataclass(frozen=True)
class Node:
    kind: str
    span: Span
    args: tuple[Syntax, ...]


Syntax = Union[Atom, Ident, Node, None]


def _span(value: object) -> Span:
    if isinstance(value, list) and len(value) == 2:
        return int(value[0]), int(value[1])
    return None


def from_json(value: object) -> Syntax:
    if not isinstance(value, dict):
        return None
    if "t" in value:
        return Atom(str(value["t"]).strip(), _span(value.get("r")))
    if "i" in value:
        return Ident(str(value["i"]), _span(value.get("r")))
    args = value.get("a", [])
    return Node(str(value["k"]), _span(value.get("r")),
                tuple(from_json(a) for a in (args if isinstance(args, list) else [])))


def read_trees(lines: str) -> list[Syntax]:
    """The commands of a `ParseTrees.lean` output, one JSON tree a line."""
    return [from_json(record) for record in map(json.loads, filter(str.strip, lines.splitlines()))
            if not (isinstance(record, dict) and "declared" in record)]


class StaleTrees(ValueError):
    """Saved command ranges do not cover the supplied source."""


def validate_tree_tail(source: str, trees: list[Syntax]) -> None:
    """A saved parse cannot vouch for commands appended since it was written."""
    end = max((tree.span[1] for tree in trees if tree is not None and tree.span is not None),
              default=0)
    data = source.encode('utf-8')
    if end > len(data):
        raise StaleTrees('FAILED: saved trees extend beyond source')
    tail = data[end:].decode('utf-8')
    if without_comments(tail, token_comments(tail, ())).strip():
        raise StaleTrees('FAILED: source has text after the last parsed command; regenerate --trees')


def read_declared(lines: str) -> DeclaredNotation | None:
    """The notation a `ParseTrees.lean` output's last line reports, from each declaration in the
    file's scope: an operator's symbol and precedence, a nullary notation's symbol. An operator
    declared twice, in two scopes, has the rule of the file's use, which the report puts first.
    `None` for a parse written before Lean reported declarations."""
    report = next((line for line in lines.splitlines() if line.startswith('{"declared"')), None)
    if report is None:
        return None
    infix: dict[str, InfixRule] = {}
    nullary: list[str] = []
    for entry in json.loads(report)["declared"]:
        if "infix" in entry:
            infix.setdefault(entry["infix"], InfixRule(entry["prec"], entry["rhs"]))
        else:
            nullary.append(entry["nullary"])
    return notation_of(infix, nullary)


def subtrees(stx: Syntax) -> Iterator[Node | Ident]:
    """`stx`'s nodes and identifiers, outermost first."""
    if isinstance(stx, Ident):
        yield stx
    if isinstance(stx, Node):
        yield stx
        for arg in stx.args:
            yield from subtrees(arg)


def parsed_token_spans(source: str, trees: list[Syntax]) -> tuple[tuple[int, int], ...]:
    """Lean's leaves in character offsets, including every literal chunk and identifier.

    Protect all tokens so extensible syntax needs no literal-kind or prefix inventory.
    Interpolation holes remain gaps between the literal chunks' own leaf ranges.
    """
    offsets = [0]
    for char in source:
        offsets.append(offsets[-1] + len(char.encode('utf-8')))
    characters = {byte: char for char, byte in enumerate(offsets)}

    def leaves(tree: Syntax) -> Iterator[tuple[int, int]]:
        if isinstance(tree, (Atom, Ident)) and tree.span is not None:
            start, end = tree.span
            if start not in characters or end not in characters or start > end:
                raise ValueError('FAILED: invalid parsed token source position')
            if start < end:
                yield characters[start], characters[end]
        elif isinstance(tree, Node):
            for arg in tree.args:
                yield from leaves(arg)

    return tuple(sorted({span for tree in trees for span in leaves(tree)}))


def parsed_options(source: str, trees: list[Syntax]) -> ParsedOptions:
    """Every ArtaReader setting in any syntax category, including nested `in`s.

    The saved format already carries kind, identifier and byte positions. Refuse an
    incomplete option node rather than falling back to a lexical inventory.
    """
    data = source.encode("utf-8")
    found: list[OptionSetting] = []
    for tree in trees:
        for node in subtrees(tree):
            if (not isinstance(node, Node) or not node.args
                    or not isinstance(node.args[0], Atom) or node.args[0].text != "set_option"):
                continue
            if len(node.args) < 4 or not isinstance(node.args[1], Ident):
                raise ValueError("FAILED: cannot inventory parsed set_option: incomplete syntax")
            keyword, name = node.args[:2]
            assert isinstance(keyword, Atom) and isinstance(name, Ident)
            value = node.args[3]
            if keyword.span is None or name.span is None or value is None or value.span is None:
                raise ValueError("FAILED: cannot inventory parsed set_option: missing source position")
            if not name.name.startswith("arta."):
                continue
            start, end = keyword.span[0], value.span[1]
            if not 0 <= start < name.span[0] < end <= len(data):
                raise ValueError("FAILED: cannot inventory parsed set_option: invalid source position")
            start_char = len(data[:start].decode("utf-8"))
            end_char = len(data[:end].decode("utf-8"))
            tag = "option" if data[value.span[0]:value.span[1]] == b'"error"' else "opt-out"
            found.append(OptionSetting(start_char, end_char, 1 + data.count(b"\n", 0, start),
                                       name.name, tag, source[start_char:end_char]))
    return ParsedOptions(source, tuple(sorted(found, key=lambda setting: setting.start)))


# ---------------------------------------------------------------------------------------------
# Trees to terms.

# The last component of a kind, `«term_=_»` of `Mathlib.«term_=_»`: notation's shape is in it.
_LAST: Final = re.compile(r"(?:^|\.)(«[^»]*»|[^.«]+)$")

# Prefix notation: `¬ p`, Lean's Boolean `!b`, `-x`, the coercions, `√x`.
_PREFIX: Final[dict[str, Callable[[Term], Term]]] = {
    "¬": lambda t: Prefix("¬", t), "!": lambda t: Prefix("!", t), "-": lambda t: Prefix("-", t),
    "↑": Coe, "⇑": lambda t: Coe(t, "⇑"), "↥": lambda t: Coe(t, "↥"),
    "√": lambda t: App(Name("Real.sqrt"), (t,)),
    "⋃₀": lambda t: App(Name("Set.sUnion"), (t,)),
}
_DELIMITERS: Final = {"‖": "‖", "|": "|", "⌊": "⌋", "⌈": "⌉", "‹": "›"}
_QUANTIFIERS: Final = {"∀", "∃", "∃!", "∀ᶠ", "∃ᶠ", "∀ᵐ", "Σ"}
_BIG: Final = {"∑", "∏", "∑'", "∏'", "∑ᶠ", "∏ᶠ", "⋃", "⋂", "∫", "∫⁻"}
_BINDER_RELATIONS: Final = {
    "∈", "∉", "<", ">", "≤", "≥", "≠", "⊆", "⊂", "⊇", "⊃",
    "⊈", "⊄", "⊉", "⊅", "≰", "≱", "≮", "≯", "∤", "≢"}
# Kinds that are never terms: tactics, commands, ArtaReader's sentences.
_NOT_TERMS: Final = ("Lean.Parser.Tactic.", "Lean.Parser.Command.", "Arta.", "Mathlib.Tactic.",
                     "Lean.Parser.Term.basicFun", "Lean.Parser.Term.typeSpec", "group", "null")
# Operators that are another's notation for one thing: `∘ₗ` is the composition of linear maps.
_SAME_AS: Final = {"∘ₗ": "∘"}
# Brackets after a term that apply it, as the text reader reads `p⟮T⟯`.
_APPLIED: Final = frozenset({"⟮"})
_WORD: Final = re.compile(r"^[^\W\d]\w*$")


def _last(kind: str) -> str:
    match = _LAST.search(kind)
    name = match.group(1) if match else kind
    return name[1:-1] if name.startswith("«") else name


def _children(node: Node) -> tuple[Syntax, ...]:
    """`node`'s arguments with the `null` nodes that only group them spread out."""
    found: list[Syntax] = []
    for arg in node.args:
        if isinstance(arg, Node) and arg.kind == "null":
            found.extend(_children(arg))
        else:
            found.append(arg)
    return tuple(found)


def _terms(node: Node) -> list[Syntax]:
    """`node`'s children that are not its atoms or its hygiene."""
    return [a for a in _children(node) if not isinstance(a, Atom) and not _is_hygiene(a)]


def _atoms(node: Node) -> list[str]:
    return [a.text for a in _children(node) if isinstance(a, Atom)]


def _is_hygiene(stx: Syntax) -> bool:
    return isinstance(stx, Node) and stx.kind in ("Lean.Parser.Term.hygienicLParen", "hygieneInfo")


def _name(stx: Syntax) -> str:
    """A bound name: an identifier, `_`, or a `binderIdent` around one."""
    if isinstance(stx, Ident):
        return _plain(stx.name)
    if isinstance(stx, Node) and stx.kind in ("Lean.binderIdent", "Lean.Parser.Term.hole"):
        inner = _children(stx)
        if len(inner) == 1:
            return "_" if isinstance(inner[0], Atom) else _name(inner[0])
    raise Unsupported(f"a bound name of kind {_kind(stx)}")


def _grouped(binders: list[Binder | PatternBinder]) -> list[Binder | PatternBinder]:
    """Bare names written together, `∀ x y, p`, as one group, as the text reader groups them."""
    found: list[Binder | PatternBinder] = []
    for binder in binders:
        previous = found[-1] if found else None
        if isinstance(binder, Binder) and isinstance(previous, Binder) \
                and binder.rel is None and previous.rel is None:
            found[-1] = Binder(previous.names + binder.names, None, None)
        else:
            found.append(binder)
    return found


def _plain(name: str) -> str:
    """A name as its text writes it: Lean quotes a part it would not read back, `«x»`."""
    return name.replace("«", "").replace("»", "")


def _kind(stx: Syntax) -> str:
    if isinstance(stx, Node):
        return stx.kind
    return type(stx).__name__


@dataclass
class Translator:
    """Trees to terms, each node translated once. `data` is the source the trees' spans index,
    which a quotation's text is read from."""
    memo: dict[int, Term | Unsupported] = field(default_factory=dict)
    data: bytes = b""

    def formula(self, stx: Syntax) -> Term:
        """A formula: a term that is not itself a proof."""
        return self.term(stx)

    def term(self, stx: Syntax) -> Term:
        if isinstance(stx, Ident):
            return Name(_plain(stx.name))
        if not isinstance(stx, Node):
            raise Unsupported(f"a {_kind(stx)} where a term should be")
        key = id(stx)
        if key not in self.memo:
            try:
                self.memo[key] = self.node(stx)
            except Unsupported as error:
                self.memo[key] = error
        found = self.memo[key]
        if isinstance(found, Unsupported):
            raise found
        return found

    def node(self, node: Node) -> Term:
        kind = node.kind
        special = _SPECIAL.get(kind)
        if special is not None:
            return special(self, node)
        return self.by_shape(node)

    def by_shape(self, node: Node) -> Term:
        """Notation recognized by its shape: `term_op_` infix, `termop_` prefix, `term_op`
        postfix, a delimited `term‖_‖`, a constant `termℝ`."""
        args = [a for a in node.args if not _is_hygiene(a)]
        texts = [a.text if isinstance(a, Atom) else None for a in args]
        if node.kind.startswith(_NOT_TERMS):
            raise Unsupported(f"kind {node.kind}")
        if len(args) == 1 and texts[0] is not None:
            return Name(texts[0])
        if len(args) == 4 and texts[1] is not None and texts[2] == "_" \
                and texts[0] is None and texts[3] is None:
            # Source-declared indexed symbols keep `_` out of Lean's global token table.
            return Infix(texts[1] + "_", self.term(args[0]), self.term(args[3]))
        if len(args) == 3 and texts[1] is not None and texts[0] is None and texts[2] is None:
            # Lean's parse has settled the operands, so an operator the typesetter does not know
            # is still read; it is set in monospace with its operands bracketed.
            op = _SAME_AS.get(texts[1], texts[1])
            return Infix(op, self.term(args[0]), self.term(args[2]))
        if len(args) == 2 and texts[0] is not None and texts[1] is None and texts[0] in _PREFIX:
            return _PREFIX[texts[0]](self.term(args[1]))
        if len(args) == 2 and texts[0] is None and texts[1] is not None:
            if texts[1] in POSTFIX or texts[1] == "!":
                return Postfix(texts[1], self.term(args[0]))
            raise Unsupported(f"postfix {texts[1]}")
        if len(args) == 3 and texts[0] in _DELIMITERS and texts[1] is None and texts[2] is not None:
            close = texts[2]
            if close.rstrip("₊") != _DELIMITERS[texts[0]]:
                raise Unsupported(f"delimiters {texts[0]} {close}")
            return Delim(texts[0] + ("₊" if close.endswith("₊") else ""), (self.term(args[1]),))
        if len(args) == 5 and texts[1] in HOM_ARROWS and texts[3] == "]":
            return Hom(HOM_ARROWS[texts[1]], self.term(args[2]), self.term(args[0]), self.term(args[4]))
        if len(args) == 6 and texts[1] in {"≡", "≢"} and (texts[3] or "").startswith("[") and texts[5] == "]":
            return ModEq(self.term(args[0]), self.term(args[2]), (texts[3] or "")[1:].strip(),
                         self.term(args[4]), texts[1] or "≡")
        return self.mixfix(node)

    def mixfix(self, node: Node) -> Term:
        """A notation of a file's own or a library's, by its tokens: `⟪u, v⟫`, `[a, b]`,
        `ℳ(T, v, w)` as `ℳ` applied to its three arguments, `dim V` as `dim` applied."""
        parts = [a for a in _children(node) if not _is_hygiene(a)]
        atoms = [a.text for a in parts if isinstance(a, Atom)]
        items = [a for a in parts if not isinstance(a, Atom)]
        if not atoms or not items:
            raise Unsupported(f"kind {node.kind}")
        first, last = atoms[0], atoms[-1]
        separated = all(a == "," for a in atoms[1:-1])
        if isinstance(parts[0], Atom) and isinstance(parts[-1], Atom) and separated:
            if first in ("⟪", "[", "![") and last == {"⟪": "⟫", "[": "]", "![": "]"}[first]:
                return Delim(first, tuple(self.term(a) for a in items))
            if first.endswith("(") and len(first) > 1 and last == ")":  # `ℳ(T, v, w)`, as written
                return App(Name(first[:-1]), tuple(self.term(a) for a in items))
        if len(atoms) == 1 and isinstance(parts[0], Atom) and _WORD.match(first):
            return App(Name(first), tuple(self.term(a) for a in items))
        if not isinstance(parts[0], Atom) and len(atoms) >= 2 and isinstance(parts[1], Atom) \
                and isinstance(parts[-1], Atom) and all(a == "," for a in atoms[1:-1]) \
                and first in _APPLIED:  # `p⟮T⟯`, the polynomial p at the operator T
            return App(self.term(parts[0]), tuple(self.term(a) for a in items[1:]))
        raise Unsupported(f"kind {node.kind}")

    # -- binders

    def binder_group(self, stx: Syntax) -> list[Binder | PatternBinder]:
        """A bracketed or bare binder of `∀`, `fun`, `∃`: `x`, `(x y : T)`, `{x : T}`; `[C]` binds
        no name and is dropped, as the text reader drops it. A lambda's tuple pattern stays
        one destructuring binder, including nested tuples."""
        if isinstance(stx, Ident) or (isinstance(stx, Node) and stx.kind in (
                "Lean.binderIdent", "Lean.Parser.Term.hole")):
            return [Binder((_name(stx),), None, None)]
        if not isinstance(stx, Node):
            raise Unsupported("a binder")
        if stx.kind == "Lean.Parser.Term.instBinder":
            return []
        if stx.kind == "Lean.Parser.Term.tuple":
            return [PatternBinder(Tuple(tuple(self.term(a) for a in _terms(stx))))]
        if stx.kind in ("Lean.Parser.Term.explicitBinder", "Lean.Parser.Term.implicitBinder",
                        "Lean.Parser.Term.strictImplicitBinder"):
            names_node, type_node = stx.args[1], stx.args[2]
            names = tuple(_name(n) for n in _children(names_node)) \
                if isinstance(names_node, Node) else ()
            bound = _terms(type_node) if isinstance(type_node, Node) else []
            if len(bound) > 1:
                raise Unsupported("a binder with a default")
            return [Binder(names, ":" if bound else None, self.term(bound[0]) if bound else None)]
        if stx.kind == "Lean.Parser.Term.typeAscription":  # `fun (x : T) => …`
            inner = _terms(stx)
            if len(inner) != 2:
                raise Unsupported("a binder ascription")
            return [Binder((_name(inner[0]),), ":", self.term(inner[1]))]
        if stx.kind == "Lean.Parser.Term.paren":
            inner = _terms(stx)
            if len(inner) == 1:
                return self.binder_group(inner[0])
        raise Unsupported(f"a binder of kind {stx.kind}")

    def binders(self, groups: Syntax, type_spec: Syntax) -> tuple[Binder | PatternBinder, ...]:
        """`∀`'s and `fun`'s binders: groups, then a type for the bare names, `∀ x y : T`."""
        found: list[Binder | PatternBinder] = []
        for group in _children(groups) if isinstance(groups, Node) else ():
            found.extend(self.binder_group(group))
        typed = _terms(type_spec) if isinstance(type_spec, Node) else []
        found = _grouped(found)
        if typed:
            spec = typed[0]
            type_ = _terms(spec)[0] if isinstance(spec, Node) and spec.kind == \
                "Lean.Parser.Term.typeSpec" else spec
            ordinary = [b for b in found if isinstance(b, Binder)]
            if len(ordinary) != len(found) or not all(b.rel is None for b in ordinary):
                raise Unsupported("a type after bracketed binders")
            found = [Binder(tuple(n for b in ordinary for n in b.names), ":", self.term(type_))]
        return tuple(found)

    def predicate(self, names: tuple[str, ...], pred: Syntax) -> Binder:
        """`x ∈ s` in a binder: `binderPred∈_` and its kin."""
        if not isinstance(pred, Node) or not _last(pred.kind).startswith("binderPred"):
            raise Unsupported("a binder predicate")
        rel = _atoms(pred)
        terms = _terms(pred)
        if len(rel) == 3 and rel[0] == "≢" and rel[1] in {"[MOD", "[ZMOD"} \
                and rel[2] == "]" and len(terms) == 2:
            return Binder(names, rel[0], self.term(terms[0]),
                          (rel[1][1:], self.term(terms[1])))
        if len(rel) != 1 or rel[0] not in _BINDER_RELATIONS:
            raise Unsupported("a binder relation")
        return Binder(names, rel[0], self.term(_terms(pred)[0]))

    def extended(self, stx: Syntax) -> tuple[Binder, ...]:
        """Batteries' extended binders, `x`, `x : T`, `x ∈ s`, of `∑'`, `∫` and set-builder."""
        if not isinstance(stx, Node):
            raise Unsupported("extended binders")
        if stx.kind == "Batteries.ExtendedBinder.extBinders":
            return tuple(b for part in _terms(stx) for b in self.extended(part))
        if stx.kind == "Batteries.ExtendedBinder.extBinderParenthesized":
            return self.extended(_terms(stx)[0])
        if stx.kind != "Batteries.ExtendedBinder.extBinder":
            raise Unsupported(f"extended binder {stx.kind}")
        name = _name(stx.args[0])
        rest = _terms(stx)[1:]
        if not rest:
            return (Binder((name,), None, None),)
        bound = rest[0]
        if isinstance(bound, Node) and bound.kind == "group":
            return (Binder((name,), ":", self.term(_terms(bound)[0])),)
        return (self.predicate((name,), bound),)

    def explicit(self, stx: Syntax) -> tuple[Binder, ...]:
        """`∃`'s binders: `x y : T`, `(x : T) (y : U)`, `x`."""
        if not isinstance(stx, Node):
            raise Unsupported("explicit binders")
        if stx.kind == "Lean.explicitBinders":
            return tuple(b for part in _terms(stx) for b in self.explicit(part))
        if stx.kind in ("Lean.unbracketedExplicitBinders", "Lean.bracketedExplicitBinders"):
            names_node = next(a for a in stx.args if isinstance(a, Node) and a.kind == "null"
                              and all(not isinstance(c, Atom) for c in _children(a)))
            names = tuple(_name(n) for n in _children(names_node))
            typed = [t for t in _terms(stx) if t is not names_node and not (
                isinstance(t, Node) and t.kind == "Lean.binderIdent")]
            return (Binder(names, ":" if typed else None, self.term(typed[0]) if typed else None),)
        raise Unsupported(f"explicit binder {stx.kind}")


# ---------------------------------------------------------------------------------------------
# The kinds translated one by one.


def _proof(t: Translator, node: Node) -> Term:
    # A written proof is part of its surrounding formula, including proof-valued arguments
    # and constructor fields. Keep the complete source fallback rather than deleting it.
    raise Unsupported("an embedded proof")


def _app(t: Translator, node: Node) -> Term:
    fn, args = node.args[0], _children(node.args[1]) if isinstance(node.args[1], Node) else ()
    head = t.term(fn)
    translated = tuple(t.term(a) for a in args)
    if not translated:
        return head
    return App(head.fn, head.args + translated) if isinstance(head, App) else App(head, translated)


def _named(t: Translator, node: Node) -> Term:
    inner = _terms(node)
    return NamedArg(_name(inner[0]), t.term(inner[1]))


def _paren(t: Translator, node: Node) -> Term:
    inner = _terms(node)
    if len(inner) != 1:
        raise Unsupported("parentheses")
    return t.term(inner[0])


def _ascription(t: Translator, node: Node) -> Term:
    inner = _terms(node)
    if len(inner) == 1:
        return t.term(inner[0])
    return Ascribe(t.term(inner[0]), t.term(inner[1]))


def _tuple(t: Translator, node: Node) -> Term:
    return Tuple(tuple(t.term(a) for a in _terms(node)))


def _anonymous(t: Translator, node: Node) -> Term:
    return Anon(tuple(t.term(a) for a in _terms(node)))


def _set(t: Translator, node: Node) -> Term:
    return SetLit(tuple(t.term(a) for a in _terms(node)))


def _proj(t: Translator, node: Node) -> Term:
    target, field_ = node.args[0], node.args[2]
    if isinstance(field_, Node) and field_.kind == "fieldIdx":
        return Proj(t.term(target), _atoms(field_)[0])
    if isinstance(field_, Ident):
        return Proj(t.term(target), _plain(field_.name))
    raise Unsupported("a projection")


def _literal(make: Callable[[str], Term]) -> Callable[[Translator, Node], Term]:
    def read(t: Translator, node: Node) -> Term:
        atoms = _atoms(node)
        if len(atoms) != 1:
            raise Unsupported("a literal")
        return make(atoms[0])
    return read


def _string(text: str) -> Term:
    # Lean permits escapes and string gaps that JSON does not. Keep their written
    # spelling, as the text reader does, rather than interpreting the literal.
    return Str(text[1:-1] if text.startswith('"') and text.endswith('"') else text)


def _char(text: str) -> Term:
    return Char(text[1:-1])


def _hole(t: Translator, node: Node) -> Term:
    return Hole("_")


def _dot_ident(t: Translator, node: Node) -> Term:
    inner = _terms(node)
    if _atoms(node) != ["."] or len(inner) != 1:
        raise Unsupported("a leading-dot identifier")
    return Name("." + _name(inner[0]))


def _quoted_name(t: Translator, node: Node) -> Term:
    """`` `x `` (one atom, `name`) or ``` ``x ``` (backquotes before an identifier)."""
    parts: list[str] = []
    for part in _children(node):
        if isinstance(part, Atom):
            parts.append(part.text)
        elif isinstance(part, Ident):
            parts.append(part.name)
        elif isinstance(part, Node) and part.kind == "name":
            parts.extend(_atoms(part))
        else:
            raise Unsupported("a name literal")
    text = "".join(parts)
    if not text.startswith("`") or len(text.lstrip("`")) == 0:
        raise Unsupported("a name literal")
    return QuotedName(text)


def _struct_instance(t: Translator, node: Node) -> Term:
    """`{ x := a, y := b }` and `{ s with x := a }`, each field's value read as a term."""
    if _atoms(node)[:1] != ["{"] or _atoms(node)[-1:] != ["}"] or ":" in _atoms(node) \
            or ".." in _atoms(node):
        raise Unsupported("a structure instance with an ellipsis or a type")
    base: Term | None = None
    if len(node.args) > 1 and isinstance(node.args[1], Node) and node.args[1].args:
        written = _terms(node.args[1])
        if len(written) != 1:
            raise Unsupported("a structure instance's source")
        base = t.term(written[0])
    fields: list[tuple[str, Term]] = []
    for part in subtrees(node):
        if not isinstance(part, Node) or part.kind != "Lean.Parser.Term.structInstField":
            continue
        lval, *rest = _terms(part)
        if not isinstance(lval, Node) or lval.kind != "Lean.Parser.Term.structInstLVal":
            raise Unsupported("a structure instance's field")
        names = [_plain(x.name) for x in subtrees(lval) if isinstance(x, Ident)]
        defs = [d for r in rest for d in subtrees(r)
                if isinstance(d, Node) and d.kind == "Lean.Parser.Term.structInstFieldDef"]
        if not names or len(defs) != 1:
            raise Unsupported("a structure instance's field without its value")
        values = _terms(defs[0])
        if len(values) != 1:
            raise Unsupported("a structure instance's field value")
        fields.append((".".join(names), t.term(values[0])))
    if not fields:
        raise Unsupported("a structure instance without fields")
    return StructInst(base, tuple(fields))


def _do(t: Translator, node: Node) -> Term:
    """A `do` block, its program as written after `do`."""
    first = node.args[0] if node.args else None
    if not (isinstance(first, Atom) and first.text == "do" and first.span and node.span and t.data):
        raise Unsupported("a do block")
    text = t.data[first.span[1]:node.span[1]].decode("utf-8", "replace").strip()
    if not text:
        raise Unsupported("a do block")
    return Do(text)


def _quotation(t: Translator, node: Node) -> Term:
    """A quoted ArtaReader sentence, `⟪Suppose p⟫`, its text as written."""
    parts = node.args
    first, last = parts[0] if parts else None, parts[-1] if parts else None
    if not (isinstance(first, Atom) and isinstance(last, Atom) and first.span and last.span
            and t.data):
        raise Unsupported("a quotation")
    return Quotation(t.data[first.span[1]:last.span[0]].decode("utf-8", "replace").strip())


def _index(t: Translator, node: Node) -> Term:
    inner = [part for part in _terms(node) if not (
        isinstance(part, Node) and part.kind == "group" and not part.args)]
    atoms = _atoms(node)
    if len(inner) != 2 or atoms not in (["[", "]", "?"], ["[", "]", "!"]):
        raise Unsupported("an optional or defaulting indexed access")
    return Index(t.term(inner[0]), t.term(inner[1]), "?" if atoms[-1] == "?" else "!")


def _match(t: Translator, node: Node) -> Term:
    inner = _terms(node)
    if len(inner) < 2 or not isinstance(inner[-1], Node) or \
            inner[-1].kind != "Lean.Parser.Term.matchAlts":
        raise Unsupported("a match's discriminants and alternatives")
    discriminants: list[Term] = []
    for discr in inner[:-1]:
        if not isinstance(discr, Node) or discr.kind != "Lean.Parser.Term.matchDiscr":
            raise Unsupported("a match's discriminant")
        values = _terms(discr)
        if len(values) != 1:
            raise Unsupported("a named match discriminant")
        discriminants.append(t.term(values[0]))
    return Match(tuple(discriminants), _alternatives(t, inner[-1], len(discriminants)))


def _alternatives(t: Translator, alts: Node, discriminants: int) -> tuple[MatchAlternative, ...]:
    """A match's alternatives, each pattern group with one pattern for each of `discriminants`."""
    alternatives: list[MatchAlternative] = []
    for alt in _terms(alts):
        if not isinstance(alt, Node) or alt.kind != "Lean.Parser.Term.matchAlt":
            raise Unsupported("a match alternative")
        parts = _children(alt)
        if len(parts) < 4 or not isinstance(parts[0], Atom) or parts[0].text != "|" or \
                not isinstance(parts[-2], Atom) or parts[-2].text != "=>":
            raise Unsupported("a match alternative's patterns and body")
        groups: list[tuple[Term, ...]] = []
        patterns: list[Term] = []
        expecting_pattern = True
        for part in parts[1:-2]:
            if isinstance(part, Atom):
                if expecting_pattern or part.text not in (",", "|"):
                    raise Unsupported("a match pattern separator")
                if part.text == "|":
                    groups.append(tuple(patterns))
                    patterns = []
                expecting_pattern = True
            else:
                if not expecting_pattern:
                    raise Unsupported("a match pattern separator")
                patterns.append(t.term(part))
                expecting_pattern = False
        if expecting_pattern:
            raise Unsupported("a match pattern")
        groups.append(tuple(patterns))
        if any(len(group) != discriminants for group in groups):
            raise Unsupported("a match pattern for each discriminant")
        alternatives.append(MatchAlternative(tuple(groups), t.term(parts[-1])))
    if not alternatives:
        raise Unsupported("a match needs an alternative")
    return tuple(alternatives)


def _finsupp(t: Translator, node: Node) -> Term:
    """Mathlib's `fun₀ | i => a | j => b`, a finitely supported function by its values."""
    alts = _terms(node)
    if _atoms(node) != ["fun₀"] or len(alts) != 1 or not isinstance(alts[0], Node):
        raise Unsupported("a fun₀")
    return Match((), _alternatives(t, alts[0], 1), "fun₀")


def _cdot(t: Translator, node: Node) -> Term:
    return Hole("·")


def _arrow(t: Translator, node: Node) -> Term:
    inner = _terms(node)
    return Infix("→", t.term(inner[0]), t.term(inner[1]))


def _explicit(t: Translator, node: Node) -> Term:  # `@f`
    return t.term(_terms(node)[0])


def _type(t: Translator, node: Node) -> Term:
    atoms = _atoms(node)
    return Name(atoms[0]) if len(atoms) == 1 and not _terms(node) else _unsupported(node)


def _unsupported(node: Node) -> Term:
    raise Unsupported(f"kind {node.kind}")


def _if(t: Translator, node: Node) -> Term:
    inner = _terms(node)
    if len(inner) == 4:  # `if h : c then a else b`: the name is the proof's
        inner = inner[1:]
    if len(inner) != 3:
        raise Unsupported("if-then-else")
    return IfThenElse(t.term(inner[0]), t.term(inner[1]), t.term(inner[2]))


def _forall(t: Translator, node: Node) -> Term:
    # (forall "∀" (null binders) (null typeSpec?) "," body), and Mathlib's `Π`, a copy of it
    return Quant(_atoms(node)[0], t.binders(node.args[1], node.args[2]), t.term(node.args[4]))


def _arta_times(t: Translator, node: Node) -> Term:
    """ArtaReader's multiplication, `a ⋅ b` (`ArtaReader/Notation.lean`)."""
    inner = _terms(node)
    if _atoms(node) != ["⋅"] or len(inner) != 2:
        raise Unsupported("ArtaReader's ⋅")
    return Infix("⋅", t.term(inner[0]), t.term(inner[1]))


def _parenthesized_application(t: Translator, node: Node) -> Term:
    """ArtaReader's `f(x, y)`, application with its arguments in brackets, as the text reader reads
    it."""
    fn, *args = _terms(node)
    if not args:
        raise Unsupported("an application without arguments")
    return App(t.term(fn), tuple(t.term(a) for a in args))


def _fun(t: Translator, node: Node) -> Term:
    basic = node.args[1]
    if not isinstance(basic, Node) or basic.kind != "Lean.Parser.Term.basicFun":
        raise Unsupported("a `fun` by cases")
    # (basicFun (null binders) (null typeSpec?) "=>" body)
    return Quant("fun", t.binders(basic.args[0], basic.args[1]), t.term(basic.args[3]))


def _quantifier_pred(t: Translator, node: Node) -> Term:
    # (term∀__,_ "∀" binderIdent binderPred "," body), and ∃'s
    symbol = _atoms(node)[0]
    inner = _terms(node)
    return Quant(symbol, (t.predicate((_name(inner[0]),), inner[1]),), t.term(inner[2]))


def _exists(t: Translator, node: Node) -> Term:
    # (term∃_,_ "∃" explicitBinders "," body), and the same shape of ∃! and of the dependent sum Σ
    symbol = _atoms(node)[0]
    inner = _terms(node)
    if symbol not in _QUANTIFIERS or len(inner) != 2:
        raise Unsupported(f"quantifier {symbol}")
    return Quant(symbol, t.explicit(inner[0]), t.term(inner[1]))


def _big_extended(t: Translator, node: Node) -> Term:
    # (term∑'_,_ "∑'" extBinders "," body), (term∫_,_∂_ "∫" extBinders "," body "∂" μ)
    symbol = _atoms(node)[0]
    inner = _terms(node)
    if symbol not in _BIG:
        raise Unsupported(f"big operator {symbol}")
    measure = t.term(inner[2]) if len(inner) == 3 and "∂" in _atoms(node) else None
    if len(inner) != (3 if measure is not None else 2):
        raise Unsupported(f"big operator {symbol}")
    return Quant(symbol, t.extended(inner[0]), t.term(inner[1]), measure)


def _big(t: Translator, node: Node) -> Term:
    # (bigsum "∑" (bigOpBinders (bigOpBinder x (null (group ":" T) | binderPred))) (null with?) "," body)
    symbol = _atoms(node)[0]
    binders_node, filter_node, body = node.args[1], node.args[2], node.args[4]
    if isinstance(filter_node, Node) and _children(filter_node):
        raise Unsupported("a big operator's `with` filter")
    found: list[Binder] = []
    for binder in _terms(binders_node) if isinstance(binders_node, Node) else ():
        if not isinstance(binder, Node) or binder.kind != "BigOperators.bigOpBinder":
            raise Unsupported("a big operator's binder")
        target = binder.args[0]
        name = _name(target)
        rest = _terms(binder)[1:]
        if not rest:
            found.append(Binder((name,), None, None))
        elif isinstance(rest[0], Node) and rest[0].kind == "group":
            found.append(Binder((name,), ":", t.term(_terms(rest[0])[0])))
        else:
            found.append(t.predicate((name,), rest[0]))
    return Quant(symbol, tuple(found), t.term(body))


def _set_builder(t: Translator, node: Node) -> Term:
    # («term{_|_}» "{" extBinder "|" pred "}"), Mathlib's binder-predicate form alike
    inner = _terms(node)
    if len(inner) != 2:
        raise Unsupported("set-builder notation")
    binders = t.extended(inner[0]) if isinstance(inner[0], Node) and \
        inner[0].kind.startswith("Batteries.ExtendedBinder") else (Binder((_name(inner[0]),), None, None),)
    if len(binders) != 1:
        raise Unsupported("set-builder notation with several binders")
    return SetBuilder(binders[0], t.term(inner[1]))


def _subtype(t: Translator, node: Node) -> Term:
    # (Lean.Parser.Term.subtype "{" x (null typeSpec?) "//" p "}")
    inner = _terms(node)
    name = _name(inner[0])
    if len(inner) == 3:
        spec = inner[1]
        type_ = _terms(spec)[0] if isinstance(spec, Node) else spec
        return SetBuilder(Binder((name,), ":", t.term(type_)), t.term(inner[2]), subtype=True)
    return SetBuilder(Binder((name,), None, None), t.term(inner[1]), subtype=True)


def _abs(t: Translator, node: Node) -> Term:
    # («term|___|» (group "|") a (group) "|")
    inner = _terms(node)
    terms = [a for a in inner if not (isinstance(a, Node) and a.kind == "group")]
    if len(terms) != 1:
        raise Unsupported("an absolute value")
    return Delim("|", (t.term(terms[0]),))


def _eventually(t: Translator, node: Node) -> Term:
    # (term∀ᶠ_In_,_ "∀ᶠ" extBinders "in" F "," body)
    symbol = _atoms(node)[0]
    inner = _terms(node)
    if symbol not in ("∀ᶠ", "∃ᶠ") or len(inner) != 3:
        raise Unsupported(f"quantifier {symbol}")
    return Quant(symbol, t.extended(inner[0]) + (Binder((), "in", t.term(inner[1])),),
                 t.term(inner[2]))


def _choice(t: Translator, node: Node) -> Term:
    """Lean's alternatives where two notations parse one text: the one this module translates,
    if they agree (as `{p}` the singleton and `{p}` a structure instance do not)."""
    found: list[Term] = []
    for alternative in node.args:
        try:
            found.append(t.term(alternative))
        except Unsupported:
            continue
    if not found or any(f != found[0] for f in found):
        raise Unsupported("an ambiguous notation")
    return found[0]


_SPECIAL: Final[dict[str, Callable[[Translator, Node], Term]]] = {
    "Lean.Parser.Term.app": _app,
    "Lean.Parser.Term.namedArgument": _named,
    "Lean.Parser.Term.paren": _paren,
    "Lean.Parser.Term.typeAscription": _ascription,
    "Lean.Parser.Term.tuple": _tuple,
    "Lean.Parser.Term.anonymousCtor": _anonymous,
    "«term{_}»": _set,
    "«term{}»": _set,
    "Lean.Parser.Term.proj": _proj,
    "num": _literal(Num),
    "scientific": _literal(Num),
    "str": _literal(_string),
    "char": _literal(_char),
    "Lean.Parser.Term.hole": _hole,
    "Lean.Parser.Term.dotIdent": _dot_ident,
    "Lean.Parser.Term.quotedName": _quoted_name,
    "Lean.Parser.Term.doubleQuotedName": _quoted_name,
    "Lean.Parser.Term.structInst": _struct_instance,
    "Arta.Certify.Quote.quotation": _quotation,
    "Lean.Parser.Term.do": _do,
    "Lean.Parser.Term.match": _match,
    "«term__[_]_?»": _index,
    "«term__[_]_!»": _index,
    "Lean.cdot": _cdot,
    "Lean.Parser.Term.cdot": _cdot,
    "Lean.Parser.Term.arrow": _arrow,
    "Lean.Parser.Term.explicit": _explicit,
    "Lean.Parser.Term.type": _type,
    "Lean.Parser.Term.sort": _type,
    "termIfThenElse": _if,
    "termDepIfThenElse": _if,
    "Lean.Parser.Term.forall": _forall,
    "PiNotation.piNotation": _forall,
    "Finsupp.fun₀": _finsupp,
    "Arta.«term_⋅_»": _arta_times,
    "Arta.parenthesizedApplication": _parenthesized_application,
    "Lean.Parser.Term.fun": _fun,
    "Lean.«term∀__,_»": _quantifier_pred,
    "Lean.«term∃__,_»": _quantifier_pred,
    "«term∃_,_»": _exists,
    "Mathlib.Notation.«term∃!_,_»": _exists,
    "«termΣ_,_»": _exists,
    "BigOperators.bigsum": _big,
    "BigOperators.bigprod": _big,
    "«term∑'_,_»": _big_extended,
    "«term∏'_,_»": _big_extended,
    "«term∑ᶠ_,_»": _big_extended,
    "«term∏ᶠ_,_»": _big_extended,
    "MeasureTheory.«term∫_,_∂_»": _big_extended,
    "MeasureTheory.«term∫_,_»": _big_extended,
    "Set.«term⋃_,_»": _big_extended,
    "Set.«term⋂_,_»": _big_extended,
    "«term⋃_,_»": _big_extended,
    "«term⋂_,_»": _big_extended,
    "«term{_|_}»": _set_builder,
    "Mathlib.«term{_|_}»": _set_builder,
    "Set.«term{_|_}»": _set_builder,
    "Lean.Parser.Term.subtype": _subtype,
    "choice": _choice,
    "Lean.Parser.Term.byTactic": _proof,
    "«term‹_›»": _proof,
    "«term|___|»": _abs,
    "Filter.«term∀ᶠ_In_,_»": _eventually,
    "Filter.«term∃ᶠ_In_,_»": _eventually,
}


# ---------------------------------------------------------------------------------------------
# Sentences: their words and formulas, as Lean parsed them.

# A sentence's parts that are not its text: its justifications and the blocks under it.
_SKIPPED: Final = frozenset({"Arta.justification", "Lean.Parser.Tactic.tacticSeq",
                             "Lean.Parser.Term.byTactic"})
# A quoted sentence is one value of a formula: its words are the quotation's, not the page's.
_QUOTATIONS: Final = frozenset({"Arta.Certify.Quote.quotation"})
# Parts that are words through and through: a citation's numbers, a reason, a display's label.
_WORDS: Final = frozenset({"Arta.citation", "Arta.followedFrom",
                          "Arta.Numbering.bookNumber", "Arta.Theories.sourceNumber"})
# Sentences whose text layout the page sets itself, `Let x = t ∈ T` (`sentences.Binding`).
_BINDINGS: Final = frozenset({"Arta.letSentence",
                              "Arta.defineSentence", "Arta.defineBySentence"})
# What joins bound names to their bound in one slot, `u, v ∈ V`.
_BOUND_BY: Final = frozenset({"∈", ":", "∉", "<", ">", "≤", "≥", "⊆", "="})


@dataclass(frozen=True)
class _Piece:
    formula: bool
    start: int
    stop: int
    ident: bool = False
    text: str = ""


def _pieces(stx: Syntax, skipped: list[tuple[int, int]]) -> list[_Piece]:
    """`stx`'s words and formulas in order, by the source they span; what is not its text is
    left out, its spans recorded in `skipped`."""
    if stx is None:
        return []
    if stx.span is None:
        return [] if isinstance(stx, (Atom, Ident)) else \
            [p for a in stx.args for p in _pieces(a, skipped)]
    start, stop = stx.span
    if isinstance(stx, Atom):
        # A capital letter a phrase fixes in its wording, `is a subspace of V`, is the variable.
        variable = len(stx.text) == 1 and stx.text.isupper()
        return [_Piece(variable, start, stop, text=stx.text)]
    if isinstance(stx, Ident):
        return [_Piece(True, start, stop, ident=True)]
    kind = stx.kind
    if kind in _SKIPPED:
        skipped.append((start, stop))
        return []
    if kind in _WORDS:
        return [_Piece(False, start, stop)]
    if kind in {"Arta.operationUnary", "Arta.operationPair",
                "Arta.operationDifference", "Arta.operationScale"}:
        # These library-declared verbs parse as identifiers, but name an operation,
        # not a mathematical operand (ArtaReader/Operations.lean).
        verb, *operands = stx.args
        if isinstance(verb, Ident) and verb.span is not None:
            return [_Piece(False, *verb.span)] + [
                piece for operand in operands for piece in _pieces(operand, skipped)]
    if kind == "scientific":  # a result's number, `By 3.21` or `6.12 implies`, is words
        return [_Piece(False, start, stop)]
    if kind == "Arta.citedList":
        # Its names are one slot, `By first, second,`, but none is bound with the claim that
        # follows: `By member_empty, False` cites one name and claims False.
        return [replace(piece, ident=False) for piece in _bound_slots(
            [p for a in stx.args for p in _pieces(a, skipped)])]
    if kind == "Arta.Preamble.supposition" and _supposes_not(stx):
        return [_Piece(False, start, stop)]
    if kind == "Arta.chainStep":  # `= c`: the link's relation and its term, one slot
        found = [p for a in stx.args for p in _pieces(a, skipped)]
        if len(found) >= 2 and not found[0].formula and found[1].formula:
            return [_Piece(True, found[0].start, found[1].stop)] + found[2:]
        return found
    if kind == "Arta.inductionTarget":
        # `, y` or `and y`: a further value an induction is on, its words a separator that no
        # list of bound names reads as its comma (`_bound_slots`).
        found = [p for a in stx.args for p in _pieces(a, skipped)]
        values = [p for p in found if p.formula]
        if values and values[0].start > start:
            return [_Piece(False, start, values[0].start)] + values
        return found
    # A term notation a library declares, `-∞` of Arta.Almanac.Degrees, is a formula, though its
    # kind is in ArtaReader's namespace: Lean names a `notation` term `«term…»`.
    if kind.startswith(("Arta.", "token.")) and not _last(kind).startswith("term") \
            or kind in ("null", "group"):
        label = _label(stx)
        rest = stx.args[3:] if label is not None else stx.args
        found = [p for a in rest for p in _pieces(a, skipped)]
        return ([label] if label is not None else []) + found
    return [_Piece(True, start, stop)]


def _supposes_not(stx: Node) -> bool:
    """`Suppose not` (ArtaReader.Structure): the word `not`, which only Lean's grammar reads as a name."""
    first = stx.args[0] if stx.args else None
    return isinstance(first, Ident) and first.name == "not"


def _label(stx: Node) -> _Piece | None:
    """A sentence's label, `(a)` or `(3.66)`, which is words."""
    first = stx.args[:3]
    if len(first) == 3 and isinstance(first[0], Atom) and first[0].text == "(" \
            and isinstance(first[2], Atom) and first[2].text == ")" \
            and first[0].span is not None and first[2].span is not None:
        return _Piece(False, first[0].span[0], first[2].span[1])
    return None


def _bound_slots(pieces: list[_Piece]) -> list[_Piece]:
    """Bound names and their bound as one slot: `u, v ∈ V`, `S ∈ (W → V)`, `w ∈ W`."""
    out: list[_Piece] = []
    i = 0
    while i < len(pieces):
        piece = pieces[i]
        if not piece.ident:
            out.append(piece)
            i += 1
            continue
        j = i
        while j + 2 < len(pieces) and pieces[j + 1].text == "," and pieces[j + 2].ident:
            j += 2
        if j + 2 < len(pieces) and pieces[j + 1].text in _BOUND_BY and pieces[j + 2].formula:
            j += 2
        elif j + 1 < len(pieces) and pieces[j + 1].formula and not pieces[j + 1].ident:
            j += 1  # a binder predicate, `∈ W`, parsed as one node
        if j == i:
            out.append(piece)
        else:
            out.append(_Piece(True, piece.start, pieces[j].stop))
        i = j + 1
    return out


def _text(data: bytes, start: int, stop: int, skipped: list[tuple[int, int]]) -> str:
    """The source between `start` and `stop`, without what was skipped, its comments, or its
    breaks."""
    kept, at = [], start
    for a, b in sorted(skipped):
        if b <= at or a >= stop:
            continue
        kept.append(data[at:max(a, at)])
        at = max(at, b)
    kept.append(data[at:stop])
    text = b"".join(kept).decode("utf-8", "replace")
    return " ".join(without_comments(text).split())


def sentence_segments(sentence: Node, data: bytes, bound: bool = True) -> list[Segment]:
    """A sentence's words and formulas as Lean parsed it: each formula a slot of the sentence's
    form, the words the source between them, its justifications and blocks left out; with
    `bound`, bound names and their bound one slot (`u, v ∈ V`)."""
    skipped: list[tuple[int, int]] = []
    pieces = _pieces(sentence, skipped)
    pieces = _bound_slots(pieces) if bound else pieces
    if not pieces:
        return []
    found: list[Segment] = []
    at = pieces[0].start
    for piece in pieces:
        if not piece.formula:
            continue
        words = _text(data, at, piece.start, skipped)
        if words:
            found.append(Words(words + " "))
        found.append(Formula(_text(data, piece.start, piece.stop, skipped)))
        at = piece.stop
    last = max(p.stop for p in pieces)
    tail = _text(data, at, last, skipped)
    if tail:
        found.append(Words(("" if not found or tail[0] in ",.;:" else " ") + tail))
    return _spaced(found)


def _spaced(found: list[Segment]) -> list[Segment]:
    """Words as the page joins them: a space after a word before a formula, none before a
    comma."""
    out: list[Segment] = []
    for segment in found:
        if isinstance(segment, Words) and out and isinstance(out[-1], Formula) \
                and not segment.text.startswith((",", ".", ";", ":", " ")):
            segment = Words(" " + segment.text)
        out.append(segment)
    return out


def proof_sentences(tree: Syntax) -> Iterator[Node]:
    """The sentences of every proof block in `tree`, nested blocks' too."""
    for node in subtrees(tree):
        if isinstance(node, Node) and node.kind == "Lean.Parser.Tactic.tacticSeq1Indented":
            for element in _children(node):
                if isinstance(element, Node) and element.kind.startswith("Arta."):
                    yield element


# ---------------------------------------------------------------------------------------------
# Formulas by their text.

_LINK: Final = re.compile(r"^(=|≠|<|>|≤|≥|∈|∉|⊆|⊂|∣|≡|↔|→)\s+(.*)$", re.S)
_BOUND: Final = re.compile(r"^\s*([^\s,∈:()]+)\s+(∈|:)\s+(.+)$", re.S)


def token_key(text: str) -> str:
    """`text` without its comments and spaces: two texts of one formula have one key."""
    return "".join(without_comments(text).split())


def _surface_words(stx: Syntax, grammar: bool = False) -> list[tuple[int, int]]:
    """Only grammar atoms are prose. Operators in ordinary Lean terms remain mathematics.
    Phrases discard their source-less constant/placement metadata; fixed names keep their
    written identifier and never expand to the arguments the elaborator suppresses.
    """
    if isinstance(stx, Atom):
        # A phrase may fix a variable in its wording, `is a subspace of V` over the file's V:
        # a capital letter is never one of its words.
        variable = len(stx.text) == 1 and stx.text.isupper()
        return [stx.span] if grammar and stx.span is not None and not variable else []
    if not isinstance(stx, Node) or stx.kind in _SKIPPED or stx.kind in _QUOTATIONS:
        return []
    args = stx.args
    if stx.kind == "Arta.Ellipsis.family":
        # The introducer is prose, but the family's commas and ellipsis are mathematical
        # notation. This also applies beneath another word formula's grammar context.
        return [span for arg in args for span in _surface_words(
            arg, isinstance(arg, Atom) and arg.text in ("the", "list"))]
    if stx.kind == "Arta.Phrases.phrase":
        args = args[:1] + args[3:]
    if stx.kind == "Arta.Structures.withPhrase":
        # Its labels are one raw atom, `the additive identity, … of V`, whose carrier is a term.
        return [span for arg in args for span in (
            _label_words(arg) if isinstance(arg, Atom) and arg.span is not None
            else _surface_words(arg, True))]
    # A noun binder's `be` and its noun's declared words are prose, `let F be ℝ or ℂ` as much as
    # `let V be a vector space over F`; a noun's holes are terms, whose atoms stay mathematics.
    own_grammar = stx.kind.startswith(("Arta.WordFormulas.", "Arta.Phrases.")) or stx.kind in (
        "Arta.NounBinders.nounBe", "Arta.Structures.nounPhrase",
        # `X, with the additive identity, …, is a vector space over F`: its words and noun.
        "Arta.Structures.withPhrase",
        # A labelled list's lead, `the following hold:`.
        "Arta.LabelledLists.listHead")
    # A keyword's `token.` node, `for` of `(for all j ∈ Fin m, …)`, holds its word as an atom.
    return [span for arg in args for span in _surface_words(
        arg, own_grammar or (grammar and (stx.kind in ("null", "group") or stx.kind.startswith("token."))))]


def _check_trees_read(data: bytes, trees: list[Syntax]) -> None:
    """Refuse parse trees of another text: every atom is the source bytes at its span. A file
    edited while Lean read it
    has spans that fall anywhere, inside a character or, worse, silently on the wrong words."""
    for tree in trees:
        stack = [tree]
        while stack:
            item = stack.pop()
            if isinstance(item, Node):
                stack.extend(item.args)
            elif isinstance(item, Atom) and item.span is not None \
                    and data[item.span[0]:item.span[1]] != item.text.encode("utf-8"):
                raise LeanFailed(f"the parse does not match the file's text at byte {item.span[0]}, "
                                 f"where Lean read {item.text!r}: the file changed after Lean read "
                                 "it, so render it again")


def _label_words(atom: Atom) -> list[tuple[int, int]]:
    """A `with` clause's atom, as byte spans of its prose: all of it but its mathematics."""
    assert atom.span is not None
    spans: list[tuple[int, int]] = []
    cursor = 0
    for left, right in with_label_math(atom.text):
        spans.append((cursor, left))
        cursor = right
    spans.append((cursor, len(atom.text)))
    start = atom.span[0]
    return [(start + len(atom.text[:a].encode("utf-8")), start + len(atom.text[:b].encode("utf-8")))
            for a, b in spans if a < b]


def _form_labels(stx: Syntax, data: bytes) -> dict[str, tuple[tuple[int, int], ...]]:
    """Index actual list labels in each form, including forms with no labels.

    A parenthesized term is never an itemLabel. Keep that distinction even for
    `(a)` and for the arbitrary word labels that definitions and structures allow.
    """
    forms: dict[str, tuple[tuple[int, int], ...]] = {}

    def visit(node: Syntax) -> tuple[tuple[int, int], ...]:
        if not isinstance(node, Node) or node.kind in _SKIPPED or node.kind in _QUOTATIONS:
            return ()
        if node.kind == "Arta.LabelledLists.itemLabel" and node.span is not None:
            return (node.span,)
        labels = tuple(span for arg in node.args for span in visit(arg))
        if node.span is not None and (labels or node.kind == "Arta.Theorems.statement"
                                     or node.kind.startswith(("Arta.Preamble.", "Arta.Definitions.",
                                                              "Arta.Structures.", "Arta.Standing."))):
            start, end = node.span
            key = token_key(data[start:end].decode("utf-8"))
            forms[key] = tuple((len(token_key(data[start:a].decode("utf-8"))),
                                len(token_key(data[start:b].decode("utf-8")))) for a, b in labels)
        return labels

    visit(stx)
    return forms


@dataclass
class LeanFormulas:
    """A file's formulas as Lean parsed them, by their text; the text reader for the rest.

    `read` and `segments` are what the page calls for each formula and each sentence. `counts`
    says how each was read: a formula `lean` from the parse, `text` by the text reader where the
    parse has no node of that text or one this module does not translate, `ambiguous` where two
    nodes of one text differ; a sentence `sentence by lean`, or `sentence by text` for a binding
    or a sentence the parse does not have at its line."""
    by_key: dict[str, Term | None]
    sentences: dict[int, list[Segment] | None] = field(default_factory=dict)
    counts: Counter[str] = field(default_factory=Counter)
    unsupported: Counter[str] = field(default_factory=Counter)
    surface: dict[str, tuple[Part, ...]] = field(default_factory=dict)
    slashes: dict[str, frozenset[int]] = field(default_factory=dict)
    labels: dict[str, tuple[tuple[int, int], ...]] = field(default_factory=dict)

    @classmethod
    def of(cls, source: str, trees: list[Syntax]) -> LeanFormulas:
        data = source.encode("utf-8")
        _check_trees_read(data, trees)
        translator = Translator(data=data)
        by_key: dict[str, Term | None] = {}
        unsupported: Counter[str] = Counter()
        for tree in trees:
            for node in subtrees(tree):
                if node.span is None or (isinstance(node, Node) and node.kind == "null"):
                    continue
                try:
                    term = translator.formula(node)
                except Unsupported as error:
                    unsupported[str(error)] += 1
                    continue
                key = token_key(data[node.span[0]:node.span[1]].decode("utf-8", "replace"))
                if key in by_key and by_key[key] != term:
                    by_key[key] = None
                elif key not in by_key:
                    by_key[key] = term
        formulas = cls(by_key, unsupported=unsupported)
        for tree in trees:
            formulas.labels.update(_form_labels(tree, data))
            for node in subtrees(tree):
                if not isinstance(node, Node) or node.span is None:
                    continue
                words = _surface_words(node)
                if not words:
                    continue
                start, stop = node.span
                source = data[start:stop].decode("utf-8")
                offsets = {start + len(source[:i].encode("utf-8")): i for i in range(len(source) + 1)}
                spans = [(offsets[a], offsets[b]) for a, b in words if a in offsets and b in offsets]
                if spans:
                    formulas.surface[token_key(source)] = _parts(source, spans)
        formulas.slashes = _written_slashes(trees, data)
        starts = [0] + [i + 1 for i, byte in enumerate(data) if byte == 0x0A]
        for tree in trees:
            for sentence in proof_sentences(tree):
                if sentence.span is not None:
                    line = bisect_right(starts, sentence.span[0])
                    if line not in formulas.sentences:
                        formulas.sentences[line] = formulas.split(sentence, data)
        return formulas

    def split(self, node: Node, data: bytes) -> list[Segment] | None:
        """A sentence's words and formulas from its parse; `None` for a binding (`Let`, `Define`),
        whose layout the page sets from its text."""
        if node.kind == "Arta.defineBySentence":
            return self.define_by(node, data)
        if node.kind in _BINDINGS:
            return None
        return self.chains(sentence_segments(node, data)) or None

    def segments(self, text: str, line: int) -> list[Segment]:
        """Only reuse a complete sentence's parse for its complete written text.

        The page also asks for physical rows and an aligned row's left and right parts.
        Those fragments must not expand into the full sentence at their starting line.
        Their layout comes from the text reader; formulas still use exact parsed-node lookup
        through `read`, just as they do in a complete sentence.
        """
        found = self.sentences.get(line)
        if found is None or comments_in(text) or token_key(_joined(found)) != token_key(text):
            self.counts["sentence by text"] += 1  # a binding, or not the sentence found here
            return text_segments(text)
        self.counts["sentence by lean"] += 1
        return found

    def define_by(self, node: Node, data: bytes) -> list[Segment] | None:
        """`Define M : T by p using 3.35`: the binding, its property, and what it cites."""
        found = sentence_segments(node, data, bound=False)
        formulas = [s for s in found if isinstance(s, Formula)]
        if len(formulas) != 3:
            return None
        name, type_, property_ = formulas
        tail = found[found.index(property_) + 1:]
        head: list[Segment] = [Words("Define "), Binding(name.source, type_.source, None),
                               Words(" by "), property_]
        return head + tail

    def chains(self, found: list[Segment]) -> list[Segment]:
        """A chain's links, `a = b`, `= c`, `= d`, as the one formula a text sets, `a = b = c = d`,
        its term built from the links' terms as the text reader builds it."""
        out: list[Segment] = []
        for segment in found:
            previous = out[-1] if out else None
            link = _LINK.match(segment.source) if isinstance(segment, Formula) else None
            if link and isinstance(segment, Formula) and isinstance(previous, Formula):
                head, rhs = self.lookup(previous.source), self.lookup(link.group(2))
                if head is not None and rhs is not None:
                    joined = f"{previous.source} {segment.source}"
                    self.by_key[token_key(joined)] = Infix(link.group(1), head, rhs)
                    out[-1] = Formula(joined)
                    continue
            out.append(segment)
        return out

    def read(self, text: str) -> Term:
        found = self.lookup(text)
        if found is not None:
            self.counts["lean"] += 1
            return found
        bound = _BOUND.match(text)
        if bound:  # `Choose x ∈ T such that`: ArtaReader's binder, its bound a term of Lean's
            name, rest = self.lookup(bound.group(1)), self.lookup(bound.group(3))
            if isinstance(name, Name) and rest is not None:
                self.counts["lean"] += 1
                return Infix("∈", name, rest)
        self.counts["ambiguous" if self.by_key.get(token_key(text), 0) is None else "text"] += 1
        return parse_term(text)

    def lookup(self, text: str) -> Term | None:
        return self.by_key.get(token_key(text))


def _written_slashes(trees: list[Syntax], data: bytes) -> dict[str, frozenset[int]]:
    """Each formula's slashes that are not Lean's division, by the count of non-space characters
    before them: Axler's quotient space `V / U` is a notation of the book's own. Once it is open,
    every slash parses as a `choice` between it and division, and the parse does not say which
    one elaboration chose. The page sets such a slash as written; only division is a fraction."""
    slashes: set[int] = set()
    for tree in trees:
        for node in subtrees(tree):
            if not isinstance(node, Node):
                continue
            declared = _last(node.kind) == "term_/_" and node.kind != "«term_/_»"
            for atom in node.args:
                if not isinstance(atom, Atom) or atom.span is None:
                    continue
                if declared and atom.text == "/":
                    slashes.add(atom.span[0])
                elif node.kind.startswith("Arta.Definitions.") and atom.text != "/":
                    # A definition's left side is one raw atom, its notation not yet declared:
                    # `Define V / U = …` declares the slash it writes.
                    slashes.update(atom.span[0] + i for i, byte in enumerate(atom.text.encode("utf-8"))
                                   if byte == 0x2F)
    if not slashes:
        return {}
    found: dict[str, set[int]] = {}
    for tree in trees:
        for node in subtrees(tree):
            spans = [node.span] + ([a.span for a in node.args if isinstance(a, Atom)]
                                   if isinstance(node, Node) else [])
            for span in spans:
                if span is not None:
                    _record_slashes(found, slashes, span, data)
    return {key: frozenset(value) for key, value in found.items()}


def _record_slashes(found: dict[str, set[int]], slashes: set[int], span: tuple[int, int],
                    data: bytes) -> None:
    """Under the key of the text `span` covers, the positions of the written slashes inside it."""
    start, stop = span
    inside = [at for at in slashes if start <= at < stop]
    if inside:
        key = token_key(data[start:stop].decode("utf-8", "replace"))
        found.setdefault(key, set()).update(
            len(token_key(data[start:at].decode("utf-8", "replace"))) for at in inside)


def _joined(found: list[Segment]) -> str:
    return "".join(s.text if isinstance(s, Words) else s.source if isinstance(s, Formula)
                   else f"{s.names} : {s.type or ''}" for s in found)


def text_reader(text: str) -> Term:
    """The reader of a file being edited, which has no parse yet."""
    return parse_term(text)


# ---------------------------------------------------------------------------------------------
# Running Lean.

PARSE_TREES: Final = Path(__file__).with_name("ParseTrees.lean")


class LeanFailed(Exception):
    """Lean is unavailable, or the file's imports or commands could not elaborate."""


def lake_project(file: Path) -> Path:
    """The Lake project a file belongs to: the nearest directory above it with a lakefile."""
    for directory in file.resolve().parents:
        if (directory / "lakefile.lean").exists() or (directory / "lakefile.toml").exists():
            return directory
    raise LeanFailed(f"{file}: not inside a Lake project")


def lean_trees(file: Path, project: Path | None = None) -> str:
    """`file`'s parse trees, as `ParseTrees.lean` writes them, elaborated in `project`'s build
    (by default the file's own)."""
    root = (project or lake_project(file)).resolve()
    target = file.resolve()
    try:
        relative = target.relative_to(root)
    except ValueError as error:
        raise LeanFailed(f"{file}: not inside {root}") from error
    module = ".".join(relative.with_suffix("").parts)
    command = ["lake", "env", "lean", "--run", str(PARSE_TREES), str(relative),
               module]
    try:
        done = subprocess.run(command, cwd=root, capture_output=True, text=True, check=False)
    except FileNotFoundError as error:
        raise LeanFailed(f"cannot run Lean: {error}") from error
    if done.returncode != 0:
        detail = done.stderr
        raise LeanFailed(f"{file}: Lean gave no parse (exit {done.returncode}):\n{detail.strip()}")
    return done.stdout
