"""Typeset the checker's formula trees without replacing written mathematics by equivalent notation.

`formula_tex` walks a `FormulaNode` (`render.document`): every leaf's spelling is the source's own
bytes, sliced by its span, and every structural decision comes from the node kind the checker
assigned from Lean's syntax kind. Nothing here tokenizes or parses Lean. Every written token is set,
including every type ascription, coercion and cast. Layout adds only what a written group needs
to read as it parses, around the same written tokens: the parentheses of a set's image, `T '' E`
as T(E); of a power's applied base, `f x ^ n` as (f x)ⁿ; of a numeric projection's, `p.1 ^ 2` as
(p.1)²; of a base that already carries a script, `a⁻¹ ^ 2` as (a⁻¹)²; of a big operator or its
body, where a reader could not see how far the body goes (`added_brackets`); and of a claim such as
"for every x, …", which a reader would take to hold what follows it (`closing_parentheses`). It drops only the
parentheses that group a whole exponent, image operand, restriction operand or limit, or the whole
top or bottom of a fraction: the script, the image's own parentheses or the bar shows what they
group. A big operator's range stands at its sign, and an integral ends in dt: `token_check` has the
table of the places that stand for signs. One constant is displayed by rule:
`EuclideanTuple n F` as Fⁿ. An explicit notation table (`--table`) replaces matched subtrees
(`table_check.table_replacements`).

Each node kind on which layout may add or drop a parenthesis or reorder is assigned by an exact
Lean syntax kind in the writer (`ArtaCli/RenderDocument.lean`): `pow`, `image`, `postfixScript`,
`restriction`, `app` (for `EuclideanTuple`), `paren`, and a numeric `proj`. A `bigOperator` alone is
known by the tokens of its notation, since books declare ranges of their own.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Collection, Mapping, Sequence
from dataclasses import dataclass
from functools import partial
from typing import Final, Literal

from render.document import (BigOperator, ByteSpan, CharNode, CommentInline, CommentNode, CompoundNode, FormulaInline,
                             FormulaNode, IdentNode, Inline, NumNode, ProjNode, ProseInline, QuotedNameNode,
                             RawSourceNode, StrNode, SymbolNode, WhitespaceInline, WhitespaceNode, big_operator,
                             formula_leaves)
from render.forms import (CLOSING_BRACKETS, OPERAND_SYMBOLS, SIGNS_OF_LOGIC, forms, loose_claims, loose_word,
                          on_the_line, pieces, signs_of_types, with_types)
from render.forms import Replacement as Replacement  # which `table_check` takes from here
from render.leaf_tex import BREAK_NAME, ENDS_IN_WORD, KEYWORDS, SLASHED_RELATIONS, WRITTEN_SCRIPTS, leaf_tex
from render.reading import confirmed
from render.sentence import ALONE, Beside
from render.token_check import (ADDED_PARENTHESES, BINDER, BINDER_TYPE, BOTH_AND, COMMA_CONNECTIVE_TEX, COMMA_NOR_TEX,
                                CONNECTIVE_TEX, COPULA_NEGATION, COPULA_NEGATIONS, DIFFERENTIAL, EITHER_OR,
                                EUCLIDEAN_TUPLE, EXISTENTIAL, EXISTENTIAL_OF_SEVERAL, FOR_ALL_COMMA_TEX, IMAGE,
                                IMPLICATION, LEADING_IFF_TEX, LIST_COMMA_TEX, LOWERED, LOWER_LIMIT, MARK,
                                NEGATED_EXISTENTIAL, NEGATED_EXISTENTIAL_OF_SEVERAL, NEITHER_NOR, NEXT_ROW,
                                NEXT_VARIABLE, NOR_TEX, NOT_THE_CASE, POWER_OF_A_FIELD, RAISED, RANGE, SIDE_OF_A_BAR,
                                SLASHED_RELATION, SUCH_THAT_TEX, THEN_TEX, TYPED_BINDER, TYPED_BINDER_IN_TEX, UNIVERSAL,
                                UPPER_LIMIT, Emission, Place, Placed, ProsePiece, binder_pieces, binds_several,
                                check_tokens, is_binder_in_brackets, is_bound_name, is_trivia,
                                number_set, only_groups, only_names, significant, writes)

_CONNECTIVES: Final = frozenset({"∧", "∨", "↔"})
PartMode = Literal["normal", "bracket", "unbracketed", "keep_sign"]
BracketWord = Literal["both", "either"]
_BRACKET_WORDS: Final[dict[str, BracketWord]] = {"∧": "both", "∨": "either"}
_PRIMES: Final = frozenset({"ʹ"})
# No line break here: `\\nobreak` in print and no HTML chunk boundary (markup.py).
NOBREAK: Final = r"\artanobreak"
# A line may break here, its end ragged in print or between HTML MathML chunks (markup.py).
# Print penalties prefer an operator or relation outside brackets, then an application's
# argument boundary, then an operator, comma or argument inside a bracketed group. HTML
# uses the same boundaries where each resulting chunk remains balanced TeX.
BREAK: Final = r"\artabreak"
BREAK_BETWEEN: Final = r"\artabreakbetween"
BREAK_INSIDE: Final = r"\artabreakinside"
PRINT_MARKS: Final = (NOBREAK, BREAK, BREAK_BETWEEN, BREAK_INSIDE, BREAK_NAME)
# A formula or bracketed group longer than this may not fit its available width, so it offers
# candidate breaks; the typesetter measures the actual line. Small atoms such as `(ℓ + 1)` stay whole.
LONG_FORMULA: Final = 40
# A group this short fits any cell, so a function and its argument in it stay whole: `(d j)`.
SHORT_GROUP: Final = 20
_CLOSERS: Final = frozenset({")", "]", "}", "⟩", "⦄", "⟫", ".."})
_OPENERS: Final = frozenset({"(", "[", "{", "⟨", "⟪", "![", "⦃", ".."})
# What a line may break after besides an infix operator: a function's `↦`, a field's `:=`, an
# alternative's `=>`.
_BREAK_AFTER: Final = frozenset({"↦", ":=", "=>"})
_BRACKETED: Final = frozenset({"paren", "delim", "setBuilder"})


def _first_leaf(node: FormulaNode) -> FormulaNode:
    while isinstance(node, CompoundNode) and node.children:
        node = node.children[0]
    return node


def _last_leaf(node: FormulaNode) -> FormulaNode:
    while isinstance(node, CompoundNode) and node.children:
        node = node.children[-1]
    return node


def _ungrouped(nodes: Sequence[FormulaNode], raw: bytes) -> tuple[Sequence[FormulaNode], tuple[FormulaNode, ...]]:
    """`nodes` without each pair of parentheses that only groups all of them, and those parentheses: `((a + b))` as
    a + b and four signs."""
    written = [k for k, node in enumerate(nodes) if not is_trivia(node)]
    if len(written) == 1 and only_groups(term := nodes[written[0]], raw):
        held, parentheses = _ungrouped([*nodes[:written[0]], *term.children[1:-1], *nodes[written[0] + 1:]], raw)
        return held, (term.children[0], *parentheses, term.children[-1])
    return nodes, ()


def _as_power(node: CompoundNode, raw: bytes) -> CompoundNode | None:
    """`node` as a power, if its notation writes a caret before its last term: a book's `e^(u)`, whose one token
    `e^(` holds the base, the caret and the parenthesis that opens the exponent. A caret raises what follows it,
    whoever declares it."""
    def written(nodes: Sequence[FormulaNode]) -> list[FormulaNode]:
        return [child for child in nodes if not is_trivia(child)]

    def piece(start: int, stop: int) -> SymbolNode:
        return SymbolNode(ByteSpan(start, stop), "other", None)

    carets = [k for k, child in enumerate(node.children)
              if isinstance(child, SymbolNode) and b"^" in raw[child.span.start:child.span.stop]]
    if len(carets) != 1:
        return None
    sign, before, after = node.children[carets[0]].span, node.children[:carets[0]], node.children[carets[0] + 1:]
    base, _, opens = raw[sign.start:sign.stop].partition(b"^")
    caret = sign.start + len(base)
    if len(written(before)) + bool(base) != 1:
        return None
    match opens, written(after):
        case b"", [_]:
            exponent = after
        case b"(", [_, SymbolNode() as closing] if writes(closing, raw, ")"):
            exponent = (CompoundNode(ByteSpan(caret + 1, node.span.stop), "paren", None, None,
                                     (piece(caret + 1, caret + 2), *after)),)
        case _:
            return None
    return CompoundNode(node.span, "pow", None, None, (
        *before, *([piece(sign.start, caret)] if base else []), piece(caret, caret + 1), *exponent))


# A big operator's sign with nothing at it. Temml, as TeX does not, gives an operator that begins its row no
# space, so where one begins a place it takes an empty operand before it, one that adds no space in print.
_BARE_SIGN: Final = re.compile(r"\\(?:sum|prod|int|bigcup|bigcap|bigsqcup|bigsqcap|mathop)(?![A-Za-z]|\s*_)")


def _numeric_projection_end(node: FormulaNode) -> bool:
    """Whether `node` ends in a tuple's index, `p.1`: an exponent beside it would read as part of
    a number, `p.1²` as p.12."""
    last = node
    while isinstance(last, CompoundNode) and last.node_kind == "group" and last.children:
        last = last.children[-1]
    return isinstance(last, ProjNode) and last.numeric


# Nodes whose children `join` sets one after another, with no bracket, script or fraction around
# them: only between such children may a formula be divided.
_DIVISIBLE: Final = frozenset({"infix", "quant"})


def _regrouped_iff_sign(node: CompoundNode) -> SymbolNode | None:
    """If `node` is a `group` lowered from `Arta.relation` around `↔` (three significant children
    whose middle sign is `↔`, `role == "infixRel"` and `prec == 20`), return that sign."""
    if node.node_kind != "group":
        return None
    sig = significant(node)
    if (len(sig) == 3 and isinstance(sig[1], SymbolNode)
            and sig[1].role == "infixRel" and sig[1].prec == 20):
        return sig[1]
    return None


def _connective_op(node: CompoundNode, raw: bytes) -> str | None:
    """The connective operator of `node` (`∧`, `∨`, `↔`), including a regrouped `Arta.relation` `↔`."""
    if node.node_kind == "infix" and node.op in _CONNECTIVES:
        return node.op
    if node.node_kind == "group":
        sig = significant(node)
        if (len(sig) == 3 and isinstance(sig[1], SymbolNode)
                and raw[sig[1].span.start:sig[1].span.stop].decode("utf-8") == "↔"):
            return "↔"
    return None


def _printed_by_its_place(node: FormulaNode) -> bool:
    """Whether the left side `node` of `↔` prints otherwise than it does alone: a logical connective, in parentheses or
    not, takes "both" or "either" there or keeps its signs, and a bare `→` keeps its sign."""
    if isinstance(node, CompoundNode) and node.node_kind == "propArrow":
        return True
    cur = node
    while isinstance(cur, CompoundNode) and cur.node_kind == "paren":
        sig = significant(cur)
        if len(sig) != 3:
            return False
        cur = sig[1]
    return isinstance(cur, CompoundNode) and (
        (cur.node_kind == "infix" and cur.op in _CONNECTIVES) or _regrouped_iff_sign(cur) is not None
    )


def divisions(tree: FormulaNode) -> list[SymbolNode]:
    """The relations before which `tree` may be divided, in the order written."""
    if isinstance(tree, CompoundNode) and (iff_sign := _regrouped_iff_sign(tree)) is not None:
        sig = significant(tree)
        return [iff_sign] if not _printed_by_its_place(sig[0]) else []
    if isinstance(tree, CompoundNode) and tree.node_kind in _DIVISIBLE:
        if tree.node_kind == "infix" and tree.op in ("∧", "∨"):
            return []
        if tree.node_kind == "infix" and tree.op == "↔":
            sig = significant(tree)
            if len(sig) == 3 and isinstance(sig[1], SymbolNode) and not _printed_by_its_place(sig[0]):
                return [sig[1]]
            return []
        if tree.node_kind == "quant":
            sig = significant(tree)
            return divisions(sig[-1]) if sig else []
        return [relation for child in tree.children for relation in divisions(child)]
    return [tree] if isinstance(tree, SymbolNode) and tree.role == "infixRel" else []


@dataclass(frozen=True)
class _FlattenedConnective:
    """A conjunction, disjunction or biconditional flattened across unparenthesized same-operator runs."""
    op: str
    parts: tuple[FormulaNode, ...]
    signs: tuple[SymbolNode, ...]
    gaps: tuple[tuple[tuple[CommentNode, ...], tuple[CommentNode, ...]], ...]
    leading_comments: tuple[CommentNode, ...]
    trailing_comments: tuple[CommentNode, ...]


@dataclass(frozen=True)
class ConnectiveDecision:
    """How one connective (`∧`, `∨`, or `↔`) prints: in English words or keeping its sign."""
    op: str
    keep_sign: bool
    bracket: BracketWord | None
    part_modes: tuple[PartMode, ...]
    comma_before_last: bool


def _unwrap_grouping(
    node: FormulaNode, raw: bytes,
) -> tuple[FormulaNode, tuple[FormulaNode, ...], tuple[CommentNode, ...], tuple[CommentNode, ...]] | None:
    """Unwrap grouping-only parentheses around `node`, returning `(inner, parens, pre_comments, post_comments)`."""
    held, parens = _ungrouped([node], raw)
    written = [k for k, child in enumerate(held) if not is_trivia(child)]
    if len(written) != 1:
        return None
    idx = written[0]
    pre = tuple(c for c in held[:idx] if isinstance(c, CommentNode))
    post = tuple(c for c in held[idx + 1:] if isinstance(c, CommentNode))
    return held[idx], parens, pre, post


def _flatten_connective(
    node: CompoundNode, raw: bytes, replacements: Mapping[ByteSpan, Replacement],
) -> _FlattenedConnective | None:
    """Flatten unparenthesized runs of the same associative connective (`∧` or `∨`); keep `↔` binary."""
    op = _connective_op(node, raw)
    if op is None:
        return None

    def collect(
        cur: CompoundNode,
    ) -> tuple[
        list[FormulaNode],
        list[SymbolNode],
        list[tuple[tuple[CommentNode, ...], tuple[CommentNode, ...]]],
        list[CommentNode],
        list[CommentNode],
    ] | None:
        sig_idx = [k for k, child in enumerate(cur.children) if not is_trivia(child)]
        if len(sig_idx) != 3:
            return None
        i0, i1, i2 = sig_idx
        left, sign, right = cur.children[i0], cur.children[i1], cur.children[i2]
        if not isinstance(sign, SymbolNode) or raw[sign.span.start:sign.span.stop].decode("utf-8") != op:
            return None
        if sign.span in replacements:
            return None
        pre_left = [c for c in cur.children[:i0] if isinstance(c, CommentNode)]
        before_sign = [c for c in cur.children[i0 + 1:i1] if isinstance(c, CommentNode)]
        after_sign = [c for c in cur.children[i1 + 1:i2] if isinstance(c, CommentNode)]
        post_right = [c for c in cur.children[i2 + 1:] if isinstance(c, CommentNode)]

        if (op in ("∧", "∨") and isinstance(left, CompoundNode) and left.node_kind == "infix"
                and left.op == op and left.span not in replacements):
            sub_left = collect(left)
            if sub_left is None:
                return None
            l_parts, l_signs, l_gaps, l_lead, l_trail = sub_left
            lead = [*pre_left, *l_lead]
            before_sign = [*l_trail, *before_sign]
        else:
            l_parts, l_signs, l_gaps, lead = [left], [], [], pre_left

        if (op in ("∧", "∨") and isinstance(right, CompoundNode) and right.node_kind == "infix"
                and right.op == op and right.span not in replacements):
            sub_right = collect(right)
            if sub_right is None:
                return None
            r_parts, r_signs, r_gaps, r_lead, r_trail = sub_right
            after_sign = [*after_sign, *r_lead]
            trail = [*r_trail, *post_right]
        else:
            r_parts, r_signs, r_gaps, trail = [right], [], [], post_right

        return (
            [*l_parts, *r_parts],
            [*l_signs, sign, *r_signs],
            [*l_gaps, (tuple(before_sign), tuple(after_sign)), *r_gaps],
            lead,
            trail,
        )

    collected = collect(node)
    if collected is None:
        return None
    parts, signs, gaps, lead, trail = collected
    return _FlattenedConnective(op, tuple(parts), tuple(signs), tuple(gaps), tuple(lead), tuple(trail))


def _unwrap_connective(
    part: FormulaNode, raw: bytes, replacements: Mapping[ByteSpan, Replacement],
) -> tuple[CompoundNode, bool] | None:
    """If `part` (directly or inside grouping-only parentheses) is an infix connective not overridden
    by `--table`, return `(inner_compound, had_parens)`."""
    if part.span in replacements:
        return None
    unwrapped = _unwrap_grouping(part, raw)
    if unwrapped is None:
        return None
    inner, parens, _, _ = unwrapped
    if inner.span in replacements:
        return None
    if isinstance(inner, CompoundNode) and _connective_op(inner, raw) is not None:
        return inner, bool(parens)
    return None


def _is_flat_binary_connective(
    node: CompoundNode, outer_op: str, raw: bytes, replacements: Mapping[ByteSpan, Replacement],
) -> bool:
    """Whether `node` is a two-part `∧` or `∨` of another kind than `outer_op` that can be bracketed
    cleanly by `both … and …` or `either … or …`."""
    if node.op not in ("∧", "∨") or node.op == outer_op:
        return False
    flat = _flatten_connective(node, raw, replacements)
    if flat is None or len(flat.parts) != 2:
        return False
    for sub_part in flat.parts:
        sub = _unwrap_connective(sub_part, raw, replacements)
        if sub is not None:
            sub_node, had_parens = sub
            if not had_parens or (sub_node.op in ("∧", "∨") and sub_node.op != node.op):
                return False
    return True


def decide_connective(
    op: str,
    parts: Sequence[FormulaNode],
    raw: bytes,
    *,
    forced_bracket: BracketWord | None = None,
    force_keep_sign: bool = False,
    replacements: Mapping[ByteSpan, Replacement] | None = None,
) -> ConnectiveDecision:
    """The one decision function for how `∧`, `∨`, and `↔` print:

    - Two parts print as `A and B`, `A or B`, `A if and only if B`.
    - Three or more parts of `∧` or `∨` print as `A, B and C` / `A, B or C`.
    - A nested two-part `∧` or `∨` of another kind is bracketed with `both … and …` or
      `either … or …`; where that sits in a two-part `∧` or `∨`, the outer connective takes
      its own bracketing word too (`either both A and B, or C`, `both either A or B, and C`),
      with a comma after a bracketed left part.
    - Written parentheses around any deeper or biconditional nesting stay, keeping words unambiguous.
    - An unparenthesized nesting that has no unambiguous reading in words keeps the sign at that
      place (and on its unparenthesized connective parts).
    """
    reps: Mapping[ByteSpan, Replacement] = replacements or {}
    n = len(parts)

    def arrow_in_iff(part: FormulaNode) -> bool:
        return op == "↔" and isinstance(part, CompoundNode) and part.node_kind == "propArrow" and part.span not in reps

    def kept_decision() -> ConnectiveDecision:
        modes: list[PartMode] = []
        for part in parts:
            sub = _unwrap_connective(part, raw, reps)
            modes.append("keep_sign" if arrow_in_iff(part) or sub is not None and not sub[1] else "normal")
        return ConnectiveDecision(op, True, None, tuple(modes), False)

    if force_keep_sign:
        return kept_decision()

    part_modes: list[PartMode] = []
    for index, part in enumerate(parts):
        if arrow_in_iff(part):
            part_modes.append("keep_sign")
            continue
        sub = _unwrap_connective(part, raw, reps)
        if sub is None:
            part_modes.append("normal")
            continue
        inner, had_parens = sub
        flat_binary = _is_flat_binary_connective(inner, op, raw, reps)
        if op == "↔":
            if flat_binary:
                part_modes.append("bracket")
            elif had_parens:
                part_modes.append("normal")
            elif index == 1:
                inner_flat = _flatten_connective(inner, raw, reps)
                if inner_flat is None or decide_connective(inner_flat.op, inner_flat.parts, raw,
                                                           replacements=reps).keep_sign:
                    return kept_decision()
                part_modes.append("unbracketed")
            else:
                return kept_decision()
        else:
            if flat_binary and (n == 2 or index == n - 1):
                part_modes.append("bracket")
            elif had_parens:
                part_modes.append("normal")
            else:
                return kept_decision()

    comma_before_last = op != "↔" and n == 2 and part_modes[0] == "bracket"
    bracket: BracketWord | None = forced_bracket
    if bracket is None and op != "↔" and n == 2 and "bracket" in part_modes:
        bracket = _BRACKET_WORDS[op]
    return ConnectiveDecision(op, False, bracket, tuple(part_modes), comma_before_last)


@dataclass(frozen=True)
class _PrintedPart:
    """A part of a connective as its mode prints it: the node printed (for "both" and "either" the connective inside the
    grouping parentheses that they replace, kept here with the comments beside them), and how that node's own connective
    is decided."""
    node: FormulaNode
    forced_bracket: BracketWord | None = None
    keep_sign: bool = False
    parens: tuple[FormulaNode, ...] = ()
    paren_comments: tuple[tuple[CommentNode, ...], tuple[CommentNode, ...]] = ((), ())


def _printed_part(part: FormulaNode, mode: PartMode, raw: bytes) -> _PrintedPart:
    if mode != "bracket":
        return _PrintedPart(part, keep_sign=mode == "keep_sign")
    unwrapped = _unwrap_grouping(part, raw)
    assert unwrapped is not None
    inner, parens, pre_comments, post_comments = unwrapped
    assert isinstance(inner, CompoundNode) and inner.op is not None
    return _PrintedPart(inner, _BRACKET_WORDS[inner.op], parens=parens, paren_comments=(pre_comments, post_comments))


@dataclass(frozen=True)
class PropArrowDecision:
    """How a proposition arrow `A → B` (`node_kind == "propArrow"`) prints:
    - `keep_sign == False`: `if A, then B` (with `→` emitted as `", then "`);
    - `keep_sign == True`: keeps `→` (only when unparenthesized directly inside `↔`, where
      `"if A, then B if and only if C"` or `"A if and only if if B, then C"` would clash)."""
    left: FormulaNode
    left_index: int
    arrow_sym: SymbolNode
    arrow_index: int
    right: FormulaNode
    right_index: int
    keep_sign: bool


def decide_prop_arrow(
    node: CompoundNode,
    raw: bytes,
    *,
    force_keep_sign: bool = False,
    replacements: Mapping[ByteSpan, Replacement] | None = None,
) -> PropArrowDecision | None:
    """The one decision function for `→` between propositions (`node_kind == "propArrow"`):
    prints `if A, then B`, keeping `→` only when unparenthesized directly inside `↔`.
    Arrows between types have `node_kind == "infix"` and are never handled here."""
    reps: Mapping[ByteSpan, Replacement] = replacements or {}
    if node.node_kind != "propArrow" or node.op != "→" or node.span in reps:
        return None
    sig_idx = [k for k, child in enumerate(node.children) if not is_trivia(child)]
    if len(sig_idx) != 3:
        return None
    i0, i1, i2 = sig_idx
    left, arrow_sym, right = node.children[i0], node.children[i1], node.children[i2]
    if (not isinstance(arrow_sym, SymbolNode) or arrow_sym.span in reps
            or raw[arrow_sym.span.start:arrow_sym.span.stop].decode("utf-8") != "→"):
        return None
    return PropArrowDecision(left, i0, arrow_sym, i1, right, i2, force_keep_sign)


@dataclass(frozen=True)
class SlashedNegationDecision:
    """How `¬ (a R b)` or `¬ a R b` prints as `a ⧸R b` when `R` has a slashed sign in `SLASHED_RELATIONS`."""
    neg_sym: SymbolNode
    neg_index: int
    arg_index: int
    inner: CompoundNode
    left: FormulaNode
    left_index: int
    rel_sym: SymbolNode
    rel_index: int
    right: FormulaNode
    right_index: int
    slashed_tex: str
    parens: tuple[FormulaNode, ...]
    pre_paren_comments: tuple[CommentNode, ...]
    post_paren_comments: tuple[CommentNode, ...]


def decide_slashed_negation(
    node: CompoundNode,
    raw: bytes,
    replacements: Mapping[ByteSpan, Replacement] | None = None,
) -> SlashedNegationDecision | None:
    """Match `¬ (a R b)` or `¬ a R b` when `R` is a relation with a slashed sign in `SLASHED_RELATIONS`."""
    reps: Mapping[ByteSpan, Replacement] = replacements or {}
    if node.node_kind != "prefix" or node.op != "¬":
        return None
    sig_idx = [k for k, child in enumerate(node.children) if not is_trivia(child)]
    if len(sig_idx) != 2:
        return None
    i_neg, i_arg = sig_idx
    neg_sym, operand = node.children[i_neg], node.children[i_arg]
    if (not isinstance(neg_sym, SymbolNode) or neg_sym.span in reps
            or raw[neg_sym.span.start:neg_sym.span.stop].decode("utf-8") != "¬"):
        return None
    if operand.span in reps:
        return None
    unwrapped = _unwrap_grouping(operand, raw)
    if unwrapped is None:
        return None
    inner, parens, pre_p, post_p = unwrapped
    if inner.span in reps or not isinstance(inner, CompoundNode) or inner.node_kind != "infix":
        return None
    inner_sig = [k for k, child in enumerate(inner.children) if not is_trivia(child)]
    if len(inner_sig) != 3:
        return None
    j0, j1, j2 = inner_sig
    left, rel_sym, right = inner.children[j0], inner.children[j1], inner.children[j2]
    if not isinstance(rel_sym, SymbolNode) or rel_sym.span in reps:
        return None
    slashed = SLASHED_RELATIONS.get(raw[rel_sym.span.start:rel_sym.span.stop].decode("utf-8"))
    if slashed is None:
        return None
    return SlashedNegationDecision(
        neg_sym, i_neg, i_arg, inner, left, j0, rel_sym, j1, right, j2, slashed, parens, pre_p, post_p,
    )


@dataclass(frozen=True)
class CopulaNegationDecision:
    """How a negated copula phrase (`¬ (f is integrable)`, `¬ (u are orthogonal)`) prints:
    drop `¬` (and grouping parens) and insert `not` after `copula`."""
    neg_sym: SymbolNode
    neg_index: int
    arg_index: int
    inner: CompoundNode
    parens: tuple[FormulaNode, ...]
    pre_paren_comments: tuple[CommentNode, ...]
    post_paren_comments: tuple[CommentNode, ...]
    copula: SymbolNode
    body_index: int | None
    copula_index: int


def _is_phrase_subject(node: FormulaNode, raw: bytes) -> bool:
    return not isinstance(node, SymbolNode) or raw[node.span.start:node.span.stop].decode("utf-8") in OPERAND_SYMBOLS


def decide_copula_negation(
    node: CompoundNode,
    raw: bytes,
    replacements: Mapping[ByteSpan, Replacement] | None = None,
) -> CopulaNegationDecision | None:
    """Match a negated phrase with a copula (`is`/`are`, not already followed by `not`) so it
    takes `not` after the copula (`f is not integrable`, `u are not orthogonal`). Any other phrase, and one
    whose end does not show (`loose_word`), returns `None` and falls through to `decide_case_negation`
    (`it is not the case that …`)."""
    reps: Mapping[ByteSpan, Replacement] = replacements or {}
    if node.node_kind != "prefix" or node.op != "¬":
        return None
    sig_idx = [k for k, child in enumerate(node.children) if not is_trivia(child)]
    if len(sig_idx) != 2:
        return None
    i_neg, i_arg = sig_idx
    neg_sym, operand = node.children[i_neg], node.children[i_arg]
    if (not isinstance(neg_sym, SymbolNode) or neg_sym.span in reps
            or raw[neg_sym.span.start:neg_sym.span.stop].decode("utf-8") != "¬"):
        return None
    if operand.span in reps:
        return None
    unwrapped = _unwrap_grouping(operand, raw)
    if unwrapped is None:
        return None
    inner, parens, pre_p, post_p = unwrapped
    if inner.span in reps or not isinstance(inner, CompoundNode) or inner.node_kind != "group" \
            or loose_word(inner, raw) is not None:
        return None
    inner_sig = [k for k, child in enumerate(inner.children) if not is_trivia(child)]
    if len(inner_sig) < 2 or not _is_phrase_subject(inner.children[inner_sig[0]], raw):
        return None

    def classify_head(
        head: FormulaNode,
        next_sig: FormulaNode | None,
        *,
        body_index: int | None,
        copula_index: int,
    ) -> CopulaNegationDecision | None:
        if not isinstance(head, SymbolNode) or head.span in reps:
            return None
        head_text = raw[head.span.start:head.span.stop].decode("utf-8")
        if head_text in COPULA_NEGATIONS:
            if next_sig is None or writes(next_sig, raw, "not"):
                return None
            return CopulaNegationDecision(
                neg_sym, i_neg, i_arg, inner, parens, pre_p, post_p,
                copula=head, body_index=body_index, copula_index=copula_index,
            )
        return None

    # Structured Arta phrase `[subject, body_group]` or with-clause `[subject, ',', 'with', ..., ',', body_group]`.
    body_pos: int | None = None
    if len(inner_sig) == 2:
        body_pos = inner_sig[1]
    elif (len(inner_sig) >= 4
          and writes(inner.children[inner_sig[1]], raw, ",")
          and writes(inner.children[inner_sig[2]], raw, "with")
          and writes(inner.children[inner_sig[-2]], raw, ",")):
        body_pos = inner_sig[-1]
    if body_pos is not None:
        body = inner.children[body_pos]
        if isinstance(body, CompoundNode) and body.node_kind == "group" and body.span not in reps:
            body_sig = [k for k, child in enumerate(body.children) if not is_trivia(child)]
            if body_sig:
                next_sig = body.children[body_sig[1]] if len(body_sig) >= 2 else None
                return classify_head(body.children[body_sig[0]], next_sig,
                                     body_index=body_pos, copula_index=body_sig[0])

    # Single-word Arta phrase (`f converges`) or flat word notation (`n is a positive number`).
    next_sig = inner.children[inner_sig[2]] if len(inner_sig) >= 3 else None
    return classify_head(inner.children[inner_sig[1]], next_sig,
                         body_index=None, copula_index=inner_sig[1])


@dataclass(frozen=True)
class QuantifierDecision:
    """How `∃ x, φ` (`"exists"`) and `∀ x, φ` (`"forall"`) print in words:
    `there is x such that φ` and `for every x, φ`, with typed binders `x : T` printed as `x ∈ T`."""
    kind: Literal["exists", "forall"]
    quant_sym: SymbolNode
    quant_index: int
    comma_sym: SymbolNode
    comma_index: int
    body: FormulaNode
    body_index: int


def decide_quantifier(
    node: CompoundNode,
    raw: bytes,
    replacements: Mapping[ByteSpan, Replacement] | None = None,
) -> QuantifierDecision | None:
    """The one decision function for `∃` and `∀`: matches `∃ <binders>, φ` and `∀ <binders>, φ`
    (strictly `∃` and `∀`, never `∃!`, `∃ᶠ`, `∀ᶠ`, `fun`, `Σ`, `Π`, or `∫`)."""
    reps: Mapping[ByteSpan, Replacement] = replacements or {}
    if node.node_kind != "quant" or node.span in reps:
        return None
    inner_sig = [k for k, child in enumerate(node.children) if not is_trivia(child)]
    if len(inner_sig) < 4:
        return None
    quant_idx = inner_sig[0]
    quant_sym = node.children[quant_idx]
    if not isinstance(quant_sym, SymbolNode) or quant_sym.span in reps:
        return None
    sym_text = raw[quant_sym.span.start:quant_sym.span.stop].decode("utf-8")
    if sym_text == "∃":
        kind: Literal["exists", "forall"] = "exists"
    elif sym_text == "∀":
        kind = "forall"
    else:
        return None
    comma_pos = next(
        (pos for pos in range(1, len(inner_sig))
         if isinstance(node.children[inner_sig[pos]], SymbolNode)
         and node.children[inner_sig[pos]].span not in reps
         and raw[node.children[inner_sig[pos]].span.start:node.children[inner_sig[pos]].span.stop] == b","),
        None,
    )
    if comma_pos is None or comma_pos < 2 or comma_pos != len(inner_sig) - 2:
        return None
    comma_idx = inner_sig[comma_pos]
    comma_sym = node.children[comma_idx]
    assert isinstance(comma_sym, SymbolNode)
    body_idx = inner_sig[comma_pos + 1]
    body = node.children[body_idx]
    return QuantifierDecision(kind, quant_sym, quant_idx, comma_sym, comma_idx, body, body_idx)


@dataclass(frozen=True)
class NegatedExistentialDecision:
    """How `¬ ∃ x, φ` or `¬ (∃ x, φ)` prints as `there is no x such that φ`."""
    neg_sym: SymbolNode
    neg_index: int
    arg_index: int
    inner: CompoundNode
    exists_sym: SymbolNode
    exists_index: int
    comma_sym: SymbolNode
    comma_index: int
    body: FormulaNode
    body_index: int
    parens: tuple[FormulaNode, ...]
    pre_paren_comments: tuple[CommentNode, ...]
    post_paren_comments: tuple[CommentNode, ...]


def decide_negated_existential(
    node: CompoundNode,
    raw: bytes,
    replacements: Mapping[ByteSpan, Replacement] | None = None,
) -> NegatedExistentialDecision | None:
    """The one decision function for `¬∃`: matches `¬ ∃ <binders>, φ` and `¬ (∃ <binders>, φ)`
    (strictly `∃`, never `∃!`, `∃ᶠ`, or `∀`), returning its pieces for `there is no <binders> such that φ`."""
    reps: Mapping[ByteSpan, Replacement] = replacements or {}
    if node.node_kind != "prefix" or node.op != "¬":
        return None
    sig_idx = [k for k, child in enumerate(node.children) if not is_trivia(child)]
    if len(sig_idx) != 2:
        return None
    i_neg, i_arg = sig_idx
    neg_sym, operand = node.children[i_neg], node.children[i_arg]
    if (not isinstance(neg_sym, SymbolNode) or neg_sym.span in reps
            or raw[neg_sym.span.start:neg_sym.span.stop].decode("utf-8") != "¬"):
        return None
    if operand.span in reps:
        return None
    unwrapped = _unwrap_grouping(operand, raw)
    if unwrapped is None:
        return None
    inner, parens, pre_p, post_p = unwrapped
    if not isinstance(inner, CompoundNode):
        return None
    quant = decide_quantifier(inner, raw, reps)
    if quant is None or quant.kind != "exists":
        return None
    return NegatedExistentialDecision(
        neg_sym, i_neg, i_arg, inner, quant.quant_sym, quant.quant_index,
        quant.comma_sym, quant.comma_index, quant.body, quant.body_index, parens, pre_p, post_p,
    )


@dataclass(frozen=True)
class _TypedBinderParts:
    """Decomposed `<vars...> : <type>` inside a quantifier or set-builder binder. The colon of a function type stays."""
    var_indices: tuple[int, ...]
    comma_indices: tuple[int | None, ...]
    colon_sym: SymbolNode
    colon_index: int
    colon_group: CompoundNode | None
    colon_in_group: int | None
    typ_in_group: int | None
    typ_node: FormulaNode
    typ_index: int
    keeps_colon: bool


def _is_function_type(node: FormulaNode, raw: bytes) -> bool:
    """Whether `node` (directly or inside grouping parentheses) is a type of functions or morphisms
    (`ℕ → ℕ`, `V →ₗ[F] W`, `∀ m : ℕ, Fin m → Bool`), where `f : ℕ → ℕ` stays `:` rather than `∈`."""
    unwrapped = _unwrap_grouping(node, raw)
    inner = unwrapped[0] if unwrapped is not None else node
    return isinstance(inner, CompoundNode) and (
        (inner.node_kind == "infix" and inner.op == "→") or inner.node_kind == "ringArrow"
        or any(writes(first, raw, "∀") for first in significant(inner)[:1])
    )


def _parse_binder_vars(
    nodes: Sequence[FormulaNode], indices: Sequence[int], raw: bytes, reps: Mapping[ByteSpan, Replacement],
) -> tuple[tuple[int, ...], tuple[int | None, ...]] | None:
    """Parse one or more bound variables, either space-separated (`x y`) or comma-separated (`x, y`)."""
    if not indices:
        return None
    if all(is_bound_name(nodes[i], raw) for i in indices):
        return tuple(indices), (None,) * (len(indices) - 1)
    if len(indices) >= 3 and len(indices) % 2 == 1:
        var_indices = tuple(indices[0::2])
        comma_indices = tuple(indices[1::2])
        if (all(is_bound_name(nodes[i], raw) for i in var_indices)
                and all(isinstance(nodes[i], SymbolNode) and nodes[i].span not in reps
                        and raw[nodes[i].span.start:nodes[i].span.stop] == b","
                        for i in comma_indices)):
            return var_indices, comma_indices
    return None


def _parse_typed_binder_seq(
    nodes: Sequence[FormulaNode], raw: bytes, reps: Mapping[ByteSpan, Replacement],
) -> _TypedBinderParts | None:
    """Match `<vars...> : <type>` (either `[vars..., group(:, type)]` or flat `[vars..., :, type]`)."""
    sig = [k for k, c in enumerate(nodes) if not is_trivia(c)]
    if len(sig) < 2:
        return None
    last_idx = sig[-1]
    last = nodes[last_idx]
    if isinstance(last, CompoundNode) and last.node_kind == "group" and last.span not in reps:
        lsig = [j for j, c in enumerate(last.children) if not is_trivia(c)]
        if len(lsig) == 2 and isinstance(colon_sym := last.children[lsig[0]], SymbolNode):
            if colon_sym.span not in reps and raw[colon_sym.span.start:colon_sym.span.stop] == b":":
                parsed_vars = _parse_binder_vars(nodes, sig[:-1], raw, reps)
                typ_node = last.children[lsig[1]]
                if parsed_vars is not None:
                    return _TypedBinderParts(*parsed_vars, colon_sym, last_idx, last, lsig[0], lsig[1], typ_node,
                                             last_idx, _is_function_type(typ_node, raw))
    if len(sig) >= 3 and isinstance(colon_sym := nodes[sig[-2]], SymbolNode):
        if colon_sym.span not in reps and raw[colon_sym.span.start:colon_sym.span.stop] == b":":
            parsed_vars = _parse_binder_vars(nodes, sig[:-2], raw, reps)
            typ_node = nodes[sig[-1]]
            if parsed_vars is not None:
                return _TypedBinderParts(*parsed_vars, colon_sym, sig[-2], None, None, None, typ_node, sig[-1],
                                         _is_function_type(typ_node, raw))
    return None


@dataclass(frozen=True)
class SetBuilderBinderDecision:
    """How a set-builder `{x : T | P}` or subtype `{x : T // P}` prints its typed binder as `x ∈ T`."""
    open_index: int
    bar_index: int
    binder_nodes: Sequence[FormulaNode]
    parsed: _TypedBinderParts


def decide_set_builder_binder(
    node: CompoundNode, raw: bytes, reps: Mapping[ByteSpan, Replacement],
) -> SetBuilderBinderDecision | None:
    """Decide whether a `setBuilder` node `{x : T | P}` / `{x : T // P}` has a typed binder, which prints as
    `{x ∈ T | P}` (with `Nat`→`ℕ` etc., keeping `:` for arrow types like `f : ℕ → ℕ`)."""
    if node.node_kind != "setBuilder" or node.span in reps:
        return None
    sig = [k for k, c in enumerate(node.children) if not is_trivia(c)]
    if len(sig) < 5:
        return None
    open_index, close_index = sig[0], sig[-1]
    open_sym, close_sym = node.children[open_index], node.children[close_index]
    if (not writes(open_sym, raw, "{") or open_sym.span in reps
            or not writes(close_sym, raw, "}") or close_sym.span in reps):
        return None
    bar_pos = next(
        (pos for pos in range(1, len(sig) - 1)
         if isinstance(node.children[sig[pos]], SymbolNode)
         and node.children[sig[pos]].span not in reps
         and writes(node.children[sig[pos]], raw, "|", "//")),
        None,
    )
    if bar_pos is None or bar_pos <= 1 or bar_pos >= len(sig) - 1:
        return None
    bar_index = sig[bar_pos]
    binder_nodes = binder_pieces(node.children[open_index + 1:bar_index], raw, reps)
    parsed = _parse_typed_binder_seq(binder_nodes, raw, reps)
    return None if parsed is None else SetBuilderBinderDecision(open_index, bar_index, binder_nodes, parsed)


_COMPOUND_INFIX_OPS: Final = frozenset({"∧", "∨", "↔", "→"})


CaseNegationKind = Literal["case", "neither_nor", "not_both"]


@dataclass(frozen=True)
class CaseNegationDecision:
    """How a compound or fallback negation prints:
    - `kind == "neither_nor"`: `¬ (P ∨ Q)` -> `neither P nor Q` (no parentheses);
    - `kind == "not_both"`: `¬ (P ∧ Q)` -> `it is not the case that both P and Q` (no parentheses);
    - `kind == "case"`: any remaining `¬ φ` (`¬ P`, `¬ (a ≠ b)`, `¬ (∀ x, φ)`) -> `it is not the case that φ`."""
    kind: CaseNegationKind
    neg_sym: SymbolNode
    neg_index: int
    arg_index: int
    body: FormulaNode
    dropped_parens: tuple[FormulaNode, ...]
    pre_paren_comments: tuple[CommentNode, ...]
    post_paren_comments: tuple[CommentNode, ...]
    body_is_bracketed: bool


def _is_atomic_case_operand(node: FormulaNode) -> bool:
    """Whether `node` is an atomic term or single non-connective relation whose grouping parentheses
    around `¬ (node)` may be dropped cleanly (`¬ (a ≠ b)` -> `it is not the case that a ≠ b`)."""
    if not isinstance(node, CompoundNode):
        return True
    if node.node_kind in ("app", "delim", "setBuilder", "pow", "div", "image", "postfixScript", "restriction"):
        return True
    return node.node_kind == "infix" and node.op not in _COMPOUND_INFIX_OPS


def _can_drop_case_parens(
    node: FormulaNode, raw: bytes, reps: Mapping[ByteSpan, Replacement],
) -> bool:
    """Whether grouping-only parentheses around `node` in `¬ (node)` may be dropped cleanly
    (`¬ (a ≠ b)` -> `it is not the case that a ≠ b`, `¬ (g sends S to T)` -> `it is not the
    case that g sends S to T`, `¬ (∀ x, φ)` -> `it is not the case that for every x, φ`,
    `¬ (P → Q)` -> `it is not the case that if P, then Q`), while keeping parentheses around
    compounds (`¬ (P ↔ Q)`), double negations (`¬ (¬ P)`), type ascriptions, and phrases whose
    end does not show (`¬ (x satisfies P)`)."""
    if loose_word(node, raw) is not None:
        return False
    if _is_atomic_case_operand(node):
        return True
    if not isinstance(node, CompoundNode):
        return False
    if decide_prop_arrow(node, raw, replacements=reps) is not None:
        return True
    if (q := decide_quantifier(node, raw, reps)) is not None and q.kind == "forall":
        return True
    if node.node_kind == "group":
        if _connective_op(node, raw) is not None or _iff_link_parts(node, raw, reps) is not None:
            return False
        sig = significant(node)
        if len(sig) == 1:
            return _can_drop_case_parens(sig[0], raw, reps)
        return bool(sig)
    return False


def decide_case_negation(
    node: CompoundNode,
    raw: bytes,
    replacements: Mapping[ByteSpan, Replacement] | None = None,
) -> CaseNegationDecision | None:
    """Decide fallback prose negation (`it is not the case that φ`, `neither … nor`,
    `it is not the case that both … and`) for any `¬ φ` not handled by slashed relations,
    copula phrases, or `¬∃`, including negated non-copular phrases (`¬ (g sends S to T)`),
    compounds, already-slashed signs, and `¬∀`."""
    reps: Mapping[ByteSpan, Replacement] = replacements or {}
    if node.node_kind != "prefix" or node.op != "¬":
        return None
    sig_idx = [k for k, child in enumerate(node.children) if not is_trivia(child)]
    if len(sig_idx) != 2:
        return None
    i_neg, i_arg = sig_idx
    neg_sym, operand = node.children[i_neg], node.children[i_arg]
    if (not isinstance(neg_sym, SymbolNode) or neg_sym.span in reps
            or raw[neg_sym.span.start:neg_sym.span.stop].decode("utf-8") != "¬"):
        return None
    if (decide_slashed_negation(node, raw, reps) is not None
            or decide_copula_negation(node, raw, reps) is not None
            or decide_negated_existential(node, raw, reps) is not None):
        return None
    if operand.span not in reps:
        unwrapped = _unwrap_grouping(operand, raw)
        if unwrapped is not None:
            inner, parens, pre_p, post_p = unwrapped
            if inner.span not in reps:
                if isinstance(inner, CompoundNode) and inner.node_kind == "infix" and inner.op in ("∨", "∧"):
                    flat = _flatten_connective(inner, raw, reps)
                    if flat is not None and not decide_connective(flat.op, flat.parts, raw,
                                                                  replacements=reps).keep_sign:
                        if flat.op == "∨":
                            return CaseNegationDecision("neither_nor", neg_sym, i_neg, i_arg, inner,
                                                        parens, pre_p, post_p, False)
                        if flat.op == "∧" and len(flat.parts) == 2:
                            return CaseNegationDecision("not_both", neg_sym, i_neg, i_arg, inner,
                                                        parens, pre_p, post_p, False)
                if parens and _can_drop_case_parens(inner, raw, reps):
                    return CaseNegationDecision("case", neg_sym, i_neg, i_arg, inner, parens, pre_p, post_p, False)
    bracketed = isinstance(operand, CompoundNode) and operand.node_kind in ("paren", "ascribe")
    return CaseNegationDecision("case", neg_sym, i_neg, i_arg, operand, (), (), (), bracketed)


NegationDecision = (
    SlashedNegationDecision
    | CopulaNegationDecision
    | NegatedExistentialDecision
    | CaseNegationDecision
)


def decide_negation(
    node: CompoundNode,
    raw: bytes,
    replacements: Mapping[ByteSpan, Replacement] | None = None,
) -> NegationDecision | None:
    """The one decision function for every `¬ φ` (`prefix("¬")`). The first of these that fits decides:
    1. a relation with a slashed sign (`SlashedNegationDecision`);
    2. a phrase with a copula `is`/`are` (`CopulaNegationDecision`);
    3. a negated existential `¬∃` (`NegatedExistentialDecision`);
    4. any other negation — negated disjunction (`neither … nor`), negated conjunction
       (`it is not the case that both … and`), or fallback prose negation including every
       negated phrase with no authored negative form (`it is not the case that φ`)
       (`CaseNegationDecision`). No `¬` sign stays between claims on a page."""
    reps: Mapping[ByteSpan, Replacement] = replacements or {}
    if (slashed := decide_slashed_negation(node, raw, reps)) is not None:
        return slashed
    if (copula := decide_copula_negation(node, raw, reps)) is not None:
        return copula
    if (neg_exists := decide_negated_existential(node, raw, reps)) is not None:
        return neg_exists
    return decide_case_negation(node, raw, reps)


_DEF_IFF_WORD: Final = re.compile(r"\b(?:iff|if\s+and\s+only\s+if)\b")
_BARE_IFF_WORD: Final = re.compile(r"\biff\b")
_LEADING_COPULA_ARTICLE: Final = re.compile(r"^((?:is|are)(?:\s+(?:a|an))?\s+)(.+)$", re.S)
_PURE_COPULA_ARTICLE: Final = re.compile(r"^(?:is|are)(?:\s+(?:a|an))?$")
_PLURAL_NOTE_TAIL: Final = re.compile(r"(\s*\(\s*plural\s+[^()]+\)\s*|\s+)$", re.S)


def decide_definition_iff(
    inlines: Sequence[Inline],
    raw: bytes,
    *,
    headed_definition: bool,
    is_definition_body: bool,
) -> dict[int, tuple[ProsePiece, ...]]:
    """The one decision function for a Definition's own `iff` and defined words in italics:
    - inside a block headed **Definition** (`headed_definition=True`), in its defining sentence
      (`is_definition_body=True`) when that sentence is a property definition (`<left> [(plural ...)]
      (iff | if and only if) <rhs>`), the defining `iff`/`if and only if` prints `"if"` and the new
      words on `<left>` (after any leading copula/article and before any `(plural ...)` note) are
      marked `"defined"` for italics;
    - everywhere else (including non-Definition blocks, preambles, explicit definitions, proofs, and
      the right-hand side after a Definition's own `iff`), standalone `iff` prints `"if and only if"`
      and nothing is marked `"defined"`."""
    def byte_span(base: int, text: str, start: int, stop: int) -> ByteSpan:
        b_start = base + len(text[:start].encode("utf-8"))
        b_stop = base + len(text[:stop].encode("utf-8"))
        return ByteSpan(b_start, b_stop)

    def rewrite_plain_iff(base: int, text: str, offset: int = 0) -> list[ProsePiece]:
        pieces: list[ProsePiece] = []
        pos = 0
        for match in _BARE_IFF_WORD.finditer(text):
            if match.start() > pos:
                chunk = text[pos:match.start()]
                pieces.append(ProsePiece(byte_span(base, text, pos, match.start()), "plain", chunk))
            pieces.append(ProsePiece(byte_span(base, text, match.start(), match.end()), "iff", "if and only if"))
            pos = match.end()
        if pos < len(text):
            pieces.append(ProsePiece(byte_span(base, text, pos, len(text)), "plain", text[pos:]))
        if offset:
            return [ProsePiece(ByteSpan(p.span.start + offset, p.span.stop + offset), p.kind, p.text) for p in pieces]
        return pieces

    def split_defined_segment(base: int, seg: str, *, is_first_prose: bool, allow_plural_tail: bool) -> list[ProsePiece]:
        if not seg:
            return []
        pieces: list[ProsePiece] = []
        lead_len = len(seg) - len(seg.lstrip())
        if lead_len:
            pieces.append(ProsePiece(byte_span(base, seg, 0, lead_len), "plain", seg[:lead_len]))
        rest = seg[lead_len:]
        if not rest:
            return pieces
        tail_start = len(seg)
        if allow_plural_tail:
            tail_match = _PLURAL_NOTE_TAIL.search(rest)
            if tail_match is not None:
                tail_start = lead_len + tail_match.start()
        else:
            trimmed = rest.rstrip()
            tail_start = lead_len + len(trimmed)
        core = seg[lead_len:tail_start]
        if core:
            if is_first_prose:
                if _PURE_COPULA_ARTICLE.fullmatch(core):
                    pieces.append(ProsePiece(byte_span(base, seg, lead_len, tail_start), "plain", core))
                elif (cop_m := _LEADING_COPULA_ARTICLE.match(core)) is not None:
                    cop_end = lead_len + cop_m.end(1)
                    pieces.append(ProsePiece(byte_span(base, seg, lead_len, cop_end), "plain", cop_m.group(1)))
                    pieces.append(ProsePiece(byte_span(base, seg, cop_end, tail_start), "defined", cop_m.group(2)))
                else:
                    pieces.append(ProsePiece(byte_span(base, seg, lead_len, tail_start), "defined", core))
            else:
                pieces.append(ProsePiece(byte_span(base, seg, lead_len, tail_start), "defined", core))
        if tail_start < len(seg):
            pieces.append(ProsePiece(byte_span(base, seg, tail_start, len(seg)), "plain", seg[tail_start:]))
        return pieces

    rewritten: dict[int, tuple[ProsePiece, ...]] = {}
    if headed_definition and is_definition_body:
        first_idx = next(
            (i for i, inl in enumerate(inlines) if not isinstance(inl, (WhitespaceInline, CommentInline))),
            None,
        )
        if first_idx is not None and isinstance(inlines[first_idx], FormulaInline):
            iff_found: tuple[int, re.Match[str]] | None = None
            for i in range(first_idx + 1, len(inlines)):
                inl = inlines[i]
                if isinstance(inl, ProseInline):
                    text = raw[inl.span.start:inl.span.stop].decode("utf-8")
                    if (m := _DEF_IFF_WORD.search(text)) is not None:
                        iff_found = (i, m)
                        break
            if iff_found is not None:
                iff_idx, iff_match = iff_found
                first_prose_seen = False
                for i, inl in enumerate(inlines):
                    if not isinstance(inl, ProseInline):
                        continue
                    text = raw[inl.span.start:inl.span.stop].decode("utf-8")
                    if i < first_idx:
                        continue
                    if i < iff_idx:
                        is_first = not first_prose_seen
                        if text.strip():
                            first_prose_seen = True
                        segs = split_defined_segment(inl.span.start, text, is_first_prose=is_first,
                                                     allow_plural_tail=False)
                        if any(p.kind != "plain" for p in segs):
                            rewritten[i] = tuple(segs)
                    elif i == iff_idx:
                        before = text[:iff_match.start()]
                        after = text[iff_match.end():]
                        is_first = not first_prose_seen
                        pieces = split_defined_segment(inl.span.start, before, is_first_prose=is_first,
                                                       allow_plural_tail=True)
                        pieces.append(ProsePiece(byte_span(inl.span.start, text, iff_match.start(), iff_match.end()),
                                                 "iff", "if"))
                        if after:
                            after_offset = len(text[:iff_match.end()].encode("utf-8"))
                            pieces.extend(rewrite_plain_iff(inl.span.start, after, offset=after_offset))
                        rewritten[i] = tuple(pieces)
                    else:
                        if _BARE_IFF_WORD.search(text):
                            rewritten[i] = tuple(rewrite_plain_iff(inl.span.start, text))
                return rewritten

    for i, inl in enumerate(inlines):
        if isinstance(inl, ProseInline):
            text = raw[inl.span.start:inl.span.stop].decode("utf-8")
            if _BARE_IFF_WORD.search(text):
                rewritten[i] = tuple(rewrite_plain_iff(inl.span.start, text))
    return rewritten


def _ends_by_layout(node: CompoundNode, *, solidus: bool) -> tuple[FormulaNode, ...]:
    """The pieces of `node` whose place on the page shows where they end: a raised or a lowered one, the argument of a
    set's image, and the sides of a fraction's bar."""
    written = significant(node)
    if node.node_kind in ("pow", "image") or node.node_kind == "restriction" and node.op == "|_":
        return tuple(written[-1:])
    return tuple(written) if node.node_kind == "div" and not solidus else ()


def _closes(sign: FormulaNode, node: CompoundNode, raw: bytes) -> bool:
    """Whether `sign`, a piece of `node`, ends what stands before it: a closing bracket, the `‖` at the end of `‖x‖`, or
    the comma of a big operator, whose range stands at its sign."""
    return isinstance(sign, SymbolNode) and (
        sign.role == "closeDelim" or raw[sign.span.start:sign.span.stop].decode("utf-8")[0] in CLOSING_BRACKETS
        or node.node_kind == "delim" and sign is significant(node)[-1]
        or node.node_kind == "bigOperator" and writes(sign, raw, ","))


def closing_parentheses(tree: FormulaNode, raw: bytes, replacements: Mapping[ByteSpan, Replacement] | None = None, *,
                        solidus: bool = False, around: Beside = ALONE) -> frozenset[ByteSpan]:
    """The parts of `tree` that take parentheses because words open them, as in "for every x, …" and "it is not the case
    that …": a reader takes what follows such a part to be its own, up to the end of the brackets that hold it. So does
    each list right after the comma of "for every x, …", where its parts would read as more variables, and each claim
    in a book's words that do not show where it begins and ends (`loose_claims`), beside a sign of logic or before
    anything else. What its sentence says `around` the formula counts as well."""
    reps: Mapping[ByteSpan, Replacement] = replacements or {}
    opened = forms(tree, raw, reps)
    loose = loose_claims(tree, raw, reps)
    found: set[ByteSpan] = set()

    def walk(part: FormulaNode, followed: bool, *, mode: PartMode = "normal", after_a_comma: bool = False,
             beside: bool = False) -> None:
        """Go through `part` as it prints, `followed` or not by more than a closing bracket, and `beside` a sign of
        logic or not."""
        if (rule := reps.get(part.span)) is not None:
            may_go_on = followed or after_a_comma
            if part.span in loose and (followed or beside) or may_go_on and "," in on_the_line(rule.tex):
                found.add(part.span)
            return
        if not isinstance(part, CompoundNode):
            return
        printed = _printed_part(part, mode, raw)
        node = printed.node
        assert isinstance(node, CompoundNode)
        negation = decide_negation(node, raw, reps)
        arrow = decide_prop_arrow(node, raw, force_keep_sign=printed.keep_sign, replacements=reps)
        flat = _flatten_connective(node, raw, reps)
        decided = None if flat is None else decide_connective(
            flat.op, flat.parts, raw, forced_bracket=printed.forced_bracket, force_keep_sign=printed.keep_sign,
            replacements=reps)
        by_words = node.span in opened or arrow is not None and not arrow.keep_sign \
            or isinstance(negation, (NegatedExistentialDecision, CaseNegationDecision))
        is_list = decided is not None and not decided.keep_sign and len(decided.part_modes) > 2
        if by_words and followed or is_list and after_a_comma or node.span in loose and (followed or beside):
            found.add(part.span)
            followed = False

        if isinstance(negation, CaseNegationDecision):
            walk(negation.body, followed, beside=True)
        elif negation is not None:
            walk(negation.inner, followed)
        elif flat is not None and decided is not None:
            for index, (piece, piece_mode) in enumerate(zip(flat.parts, decided.part_modes, strict=True)):
                walk(piece, followed or index < len(flat.parts) - 1, mode=piece_mode, beside=True)
        elif (link := _iff_link_parts(node, raw, reps)) is not None:
            _, rhs, _, _ = link
            walk(rhs, followed, mode=decide_connective("↔", (NumNode(ByteSpan(0, 0)), rhs), raw,
                                                       replacements=reps).part_modes[1], beside=True)
        else:
            ends = _ends_by_layout(node, solidus=solidus)
            written = pieces(node, raw)
            in_words = decide_quantifier(node, raw, reps)
            for index, piece in enumerate(written):
                following = written[index + 1] if index + 1 < len(written) else None
                walk(piece, not any(piece is end for end in ends)
                     and (followed if following is None else not _closes(following, node, raw)),
                     after_a_comma=following is None and by_words and writes(written[index - 1], raw, ",")
                     and (in_words is None or in_words.kind == "forall"),
                     beside=arrow is not None and arrow.keep_sign)

    walk(tree, around.goes_on, beside=around.joined)
    return frozenset(found)


def _iff_link_parts(
    node: CompoundNode, raw: bytes, replacements: Mapping[ByteSpan, Replacement],
) -> tuple[SymbolNode, FormulaNode, int, int] | None:
    """If `node` is a `group` opening with a bare `↔` followed by one operand (a chain link or the
    right half of a divided `↔`), return `(sign, operand, sign_index, operand_index)`."""
    if node.node_kind != "group":
        return None
    sig_idx = [k for k, child in enumerate(node.children) if not is_trivia(child)]
    if len(sig_idx) != 2:
        return None
    i_sym, i_rhs = sig_idx
    sym, rhs = node.children[i_sym], node.children[i_rhs]
    if (isinstance(sym, SymbolNode) and sym.span not in replacements
            and raw[sym.span.start:sym.span.stop].decode("utf-8") == "↔"):
        return sym, rhs, i_sym, i_rhs
    return None


def divide(tree: FormulaNode, at: int) -> tuple[FormulaNode, FormulaNode]:
    """`tree` as two formulas, what it writes before byte `at` and what it writes from there on,
    where `at` is the start of one of its `divisions` with something before it."""
    def whole(nodes: list[FormulaNode]) -> FormulaNode:
        written = [k for k, node in enumerate(nodes) if not isinstance(node, WhitespaceNode)]
        nodes = nodes[written[0]:written[-1] + 1]
        return nodes[0] if len(nodes) == 1 else \
            CompoundNode(ByteSpan(nodes[0].span.start, nodes[-1].span.stop), "group", None, None, tuple(nodes))

    def halves(node: FormulaNode) -> tuple[list[FormulaNode], list[FormulaNode]]:
        if node.span.stop <= at:
            return [node], []
        if node.span.start >= at or not isinstance(node, CompoundNode):
            return [], [node]
        if node.node_kind == "quant":
            sig_idx = [k for k, c in enumerate(node.children) if not is_trivia(c)]
            if len(sig_idx) >= 4:
                body_idx = sig_idx[-1]
                body_child = node.children[body_idx]
                if body_child.span.start < at < body_child.span.stop:
                    b_body, a_body = halves(body_child)
                    if any(not isinstance(n, WhitespaceNode) for n in b_body):
                        left_body = whole(b_body)
                        left_children = [*node.children[:body_idx], left_body]
                        written = [k for k, n in enumerate(left_children) if not isinstance(n, WhitespaceNode)]
                        trimmed = tuple(left_children[written[0]:written[-1] + 1])
                        left_quant = CompoundNode(
                            ByteSpan(trimmed[0].span.start, trimmed[-1].span.stop),
                            "quant", node.op, node.prec, trimmed,
                        )
                        return [left_quant], [*a_body, *node.children[body_idx + 1:]]
        parts = [halves(child) for child in node.children]
        return [n for before, _ in parts for n in before], [n for _, after in parts for n in after]

    before, after = halves(tree)
    return whole(before), whole(after)


def application_arguments(node: CompoundNode) -> list[FormulaNode]:
    """An application's arguments, as the writer gives Lean's `app` (function, argument list):
    a single argument stands alone, and two or more are a `group` of terms with trivia between
    each pair, as Lean's argument list is."""
    parts = significant(node)
    if len(parts) != 2:
        return parts[1:]
    args = parts[1]
    if isinstance(args, CompoundNode) and args.node_kind == "group":
        inner = significant(args)
        separated = all(any(is_trivia(c) for c in args.children[args.children.index(a) + 1:
                                                                args.children.index(b)])
                        for a, b in zip(inner, inner[1:]))
        if len(inner) >= 2 and separated:
            return inner
    return [args]


def _opened(nodes: Sequence[FormulaNode], raw: bytes, sign: str) -> Sequence[FormulaNode]:
    """`nodes`, with the group at their end that begins with `sign` taken apart: Mathlib parses `: ℝ` after a
    name, and `with p n` after a range, as a node of its own."""
    last = nodes[-1] if nodes else None
    if not isinstance(last, CompoundNode) or last.node_kind != "group":
        return nodes
    if writes(last.children[0], raw, sign):
        return (*nodes[:-1], *last.children)
    inner = _opened(last.children, raw, sign)
    return nodes if inner is last.children else (*nodes[:-1], *inner)


@dataclass(frozen=True)
class IntegralRange:
    """`t`, `t : T`, `t in s` or `t in a..b`: the one name that an integral ranges over, and each limit with
    the sign that opens it."""
    variable: IdentNode
    lower: tuple[SymbolNode, FormulaNode] | None
    upper: tuple[SymbolNode, FormulaNode] | None


def integral_range(operator: BigOperator, raw: bytes) -> IntegralRange | None:
    """The range of `∫`, or None for any other sign and for a range of another shape, as over two names."""
    if not writes(operator.sign, raw, "∫"):
        return None
    match [child for child in _opened(operator.range, raw, ":") if not isinstance(child, WhitespaceNode)]:
        case [IdentNode() as variable]:
            return IntegralRange(variable, None, None)
        case [IdentNode() as variable, SymbolNode() as opens, domain] if writes(opens, raw, "in", ":"):
            return IntegralRange(variable, (opens, domain), None)
        case [IdentNode() as variable, SymbolNode() as opens, lower, SymbolNode() as dots, upper] \
                if writes(opens, raw, "in") and writes(dots, raw, ".."):
            return IntegralRange(variable, (opens, lower), (dots, upper))
    return None


def added_brackets(tree: FormulaNode, raw: bytes, *, solidus: bool) -> frozenset[ByteSpan]:
    """The terms that take parentheses nobody typed, for a big operator to read as Lean parsed it.

    A reader takes the operations tighter than the operator's own level into its body and leaves the looser
    ones out; at the level itself readers differ. So these take parentheses: a body that is an operation no
    tighter than the level, `⋃ i, A i ∪ B` as ⋃ (A ∪ B), and an operator that an operation no looser than the
    level follows, `∑ n ≤ z, a n + b` as (∑ a) + b. An integral ends at its dt, and a fraction at its bar."""
    def operation(node: FormulaNode) -> int | None:
        """The precedence of an operation written on one line, 0 where the checker gives none."""
        written = isinstance(node, CompoundNode) and (node.node_kind == "infix" or node.node_kind == "div" and solidus)
        return (node.prec or 0) if written and isinstance(node, CompoundNode) else None

    def unended(node: FormulaNode) -> BigOperator | None:
        """`node` as a big operator, if nothing on the page shows where its body ends."""
        operator = big_operator(node, raw) if isinstance(node, CompoundNode) and node.node_kind == "bigOperator" else None
        return operator if operator is not None and integral_range(operator, raw) is None else None

    def at_right_edge(node: FormulaNode) -> list[CompoundNode]:
        """The big operators whose bodies end where `node` ends, the outermost first."""
        if isinstance(node, CompoundNode) and unended(node) is not None:
            return [node, *at_right_edge(node.children[-1])]
        if isinstance(node, CompoundNode) and (operation(node) is not None or node.node_kind == "prefix"):
            return at_right_edge(node.children[-1])
        return []

    def bracketed(node: FormulaNode) -> list[ByteSpan]:
        if not isinstance(node, CompoundNode):
            return []
        found = [span for child in node.children for span in bracketed(child)]
        operator, precedence = unended(node), operation(node)
        if operator is not None:
            body = operation(operator.body)
            return [operator.body.span, *found] if body is not None and body <= (node.prec or 0) else found
        if precedence is not None:
            before = at_right_edge(significant(node)[0])
            return [before[0].span, *found] if any((o.prec or 0) <= precedence for o in before) else found
        return found

    return frozenset(bracketed(tree))


class _Typesetter:
    """One formula's TeX, written from its tree, recording each leaf's contribution. Unless it is `in_words`, each sign
    of logic and each parenthesis stands as typed."""

    def __init__(self, raw: bytes, replacements: Mapping[ByteSpan, Replacement], brackets: frozenset[ByteSpan],
                 long: bool, solidus: bool, in_words: bool) -> None:
        self.raw = raw
        self.replacements = replacements
        self.brackets = brackets
        self.long = long
        self.solidus = solidus
        self.in_words = in_words
        self.in_type = False  # in the type of a bound variable, where `Nat` is ℕ
        self.emitted: list[Emission | Placed] = []

    def text(self, node: FormulaNode) -> str:
        return self.raw[node.span.start:node.span.stop].decode("utf-8")

    def leaf(self, node: FormulaNode, tex: str) -> str:
        self.emitted.append(Emission((node.span,), tex))
        return tex

    def place(self, place: Place, signs: Sequence[FormulaNode], write: Callable[[], str]) -> str:
        """What `write` sets, in `place`, which stands for `signs`."""
        outer, self.emitted = self.emitted, []
        tex = write()
        outer.append(Placed(place, tuple(sign.span for sign in signs), tuple(self.emitted)))
        self.emitted = outer
        return place.opens + tex + place.closes

    def term_in_place(self, place: Place, signs: Sequence[FormulaNode], term: FormulaNode, *, script: bool = True,
                      group: ByteSpan | None = None) -> str:
        """`term` in `place`, which stands for `signs` and for the parentheses that group all of `term`."""
        inside, parentheses = _ungrouped([term], self.raw)

        def write() -> str:
            tex = self.join(inside, script=script, group=group)
            return r"\mathopen{} " + tex if _BARE_SIGN.match(tex) else tex

        return self.place(place, [*signs, *parentheses], write)

    def tex(self, node: FormulaNode, *, script: bool = False, group: ByteSpan | None = None) -> str:
        replacement = self.replacements.get(node.span)
        # A node of one child stands where its child does, which takes no second pair.
        if node.span in self.brackets and node.span != group and (
                replacement is not None or isinstance(node, CompoundNode)):
            return self.place(ADDED_PARENTHESES, (), lambda: self.tex(node, script=script, group=node.span))
        if replacement is not None and not isinstance(node, (WhitespaceNode, CommentNode)):
            self.emitted.append(Emission(tuple(leaf.span for leaf in formula_leaves(node)), replacement.tex,
                                         replacement.rule))
            return replacement.tex
        if isinstance(node, WhitespaceNode):
            return ""
        if not isinstance(node, CompoundNode):
            set_tex = number_set(node) if self.in_type else None
            return self.leaf(node, set_tex or leaf_tex(node, self.raw, script=script))
        return self.compound(node, script=script, group=group)

    def compound(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        kind = node.node_kind
        if kind == "pow":
            return self.power(node, script=script, group=group)
        if kind in ("group", "infix", "prefix") and (power := _as_power(node, self.raw)) is not None:
            return self.power(power, script=script, group=group)
        if kind == "postfixScript":
            return self.postfix(node, script=script, group=group)
        if kind == "image":
            return self.image(node, script=script, group=group)
        if kind == "restriction" and node.op == "|_":
            return self.restriction(node, script=script, group=group)
        if kind == "div" and not self.solidus:
            return self.division(node, script=script, group=group)
        if kind == "bigOperator":
            return self.big_operator(node, script=script, group=group)
        if kind == "setBuilder":
            if (sb := self.set_builder(node, script=script, group=node.span)) is not None:
                return sb
        if self.in_words and (words := self.logic(node, script=script, group=group)) is not None:
            return words
        if kind == "app":
            head = significant(node)[0]
            args = application_arguments(node)
            if isinstance(head, IdentNode) and head.name in EUCLIDEAN_TUPLE and len(args) == 2:
                return self.euclidean_tuple(node, head, args, script=script, group=group)
        if kind in _BRACKETED:
            group = node.span
        return self.join(node.children, script=script, group=group)

    def logic(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str | None:
        """`node` in words, if a sign of logic makes it."""
        kind = node.node_kind
        if kind == "quant":
            return self.quantifier(node, script=script, group=group)
        if kind == "propArrow":
            return self.prop_arrow(node, script=script, group=group)
        if kind == "prefix":
            return self.negation(node, script=script, group=group)
        linked = self.iff_link(node, script=script, group=group)
        return self.connective(node, script=script, group=group) if linked is None else linked

    def join(self, children: Sequence[FormulaNode], *, script: bool, group: ByteSpan | None) -> str:
        """Children in order, a written gap between an operand and an argument a thin space, and
        a candidate break after an operator where a long formula or group allows one."""
        pieces: list[str] = []
        previous: FormulaNode | None = None
        gap = False
        for child in children:
            if isinstance(child, WhitespaceNode):
                gap = True
                continue
            first = _first_leaf(child)
            if previous is not None and gap:
                space = self.written_space(_last_leaf(previous), first)
                if space is not None:
                    pieces.append(space)
                    if not script and self.long and not self.is_keyword(_last_leaf(previous)):
                        if self.is_keyword(first):
                            pieces.append(BREAK if group is None else BREAK_INSIDE)
                        elif group is None:
                            pieces.append(BREAK_BETWEEN)
                        elif group.stop - group.start > SHORT_GROUP:
                            pieces.append(BREAK_INSIDE)
            piece = self.tex(child, script=script, group=group)
            if piece:
                pieces.append(piece)
            if isinstance(child, CommentNode):
                gap = True
                continue
            if not script and previous is not None and isinstance(child, SymbolNode) \
                    and self.ends_operand(_last_leaf(previous)):
                mark = self.break_after(child, group)
                if mark is not None:
                    pieces.append(mark)
            previous = child
            gap = False
        return " ".join(pieces)

    def break_after(self, symbol: SymbolNode, group: ByteSpan | None) -> str | None:
        text = self.text(symbol)
        operator = symbol.role in ("infixOp", "infixRel") or text in _BREAK_AFTER
        long_group = group is not None and group.stop - group.start > LONG_FORMULA
        if operator:
            if group is None:
                return BREAK if self.long else None
            return BREAK_INSIDE if long_group else NOBREAK
        if text == "," and long_group:
            return BREAK_INSIDE
        return None

    def is_keyword(self, leaf: FormulaNode) -> bool:
        """A word of the formula: a listed keyword, a symbol that the checker calls one (`is`, and the
        article of `v is a basis`), or a symbol spelled in letters (`fun`, `let`, `for all`,
        `sufficiently large`) or ending in a word (`(mod`, `self-adjoint`), which TeX would otherwise
        run into the next token."""
        if not isinstance(leaf, (IdentNode, SymbolNode)):
            return False
        text = self.text(leaf)
        return text in KEYWORDS or isinstance(leaf, SymbolNode) and (
            leaf.role == "keyword" or len(text) > 1 and text.isalpha() or ENDS_IN_WORD.search(text) is not None)

    def ends_operand(self, leaf: FormulaNode) -> bool:
        if isinstance(leaf, (IdentNode, NumNode, ProjNode, StrNode, CharNode, QuotedNameNode, RawSourceNode)):
            return True
        if isinstance(leaf, SymbolNode):
            text = self.text(leaf)
            return leaf.role in ("closeDelim", "postfixOp") or text in _CLOSERS or text in OPERAND_SYMBOLS \
                or text in WRITTEN_SCRIPTS or text in ("!", "?") or (leaf.role == "other" and text != "''")
        return False

    def begins_argument(self, leaf: FormulaNode) -> bool:
        if isinstance(leaf, (IdentNode, NumNode, StrNode, CharNode, QuotedNameNode, RawSourceNode)):
            return True
        if isinstance(leaf, SymbolNode):
            text = self.text(leaf)
            return leaf.role == "openDelim" or text in _OPENERS or text in OPERAND_SYMBOLS \
                or (leaf.role == "other" and text != "''")
        return False

    def written_space(self, previous: FormulaNode, leaf: FormulaNode) -> str | None:
        """The space a written gap between two leaves is on the page, if any. `if` and `then` are
        words and take a word's space, not an application's thin one; so does a hole."""
        prev_text, text = self.text(previous), self.text(leaf)
        if self.is_keyword(previous):
            return r"\;"
        if text.startswith("_") and (isinstance(previous, SymbolNode) and previous.role == "binderOp" or prev_text == "Σ"):
            # `Σ _k`: a low line against the sign would read as a script on it.
            return r"\,"
        if self.is_keyword(leaf):
            return r"\;" if self.ends_operand(previous) or prev_text in ("‖", "|") else None
        if self.ends_operand(previous) and self.begins_argument(leaf):
            return r"\;" if "_" in (prev_text, text) else r"\,"
        return None

    def base(self, node: FormulaNode, write: Callable[[], str], *, shown_group: bool) -> str:
        """A script's base, which `write` sets: its written group shown in parentheses when `shown_group`,
        otherwise an invisible group around anything longer than one leaf or ending in a prime."""
        if shown_group:
            return "{" + self.place(ADDED_PARENTHESES, (), write) + "}"
        tex = write()
        if isinstance(node, CompoundNode) or tex.endswith("'"):
            return "{" + tex + "}"
        return tex

    def operator_and_operands(self, node: CompoundNode) -> tuple[FormulaNode, SymbolNode, FormulaNode]:
        """A binary layout node's left operand, operator and right operand."""
        parts = significant(node)
        if len(parts) != 3 or not isinstance(parts[1], SymbolNode):
            raise ValueError(f"{node.node_kind} node without operand, operator, operand")
        return parts[0], parts[1], parts[2]

    def comments(self, *nodes: FormulaNode) -> list[str]:
        """The comments between the parts of `nodes`, for a layout that sets those parts one by one. The check
        reads what is set in the order in which it was asked for, so ask where they are to stand."""
        return [self.tex(child) for node in nodes if isinstance(node, CompoundNode)
                for child in node.children if isinstance(child, CommentNode)]

    def power(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        # An application's grouping shows: in `f x ^ n`, f applied to x is raised, which set as
        # f xⁿ would read as f applied to xⁿ. So does a numeric projection's, `bc.1 ^ 2` as (bc.1)²,
        # and a base already carrying a script, `a⁻¹ ^ 2` as (a⁻¹)², since a⁻¹² reads as one script.
        left, caret, right = self.operator_and_operands(node)
        shown = isinstance(left, CompoundNode) and (
            left.node_kind in ("app", "postfixScript", "pow") or _numeric_projection_end(left))
        base = self.base(left, lambda: self.tex(left, script=script, group=group), shown_group=shown)
        return " ".join([base, *self.comments(node), self.term_in_place(RAISED, [caret], right)])

    def postfix(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        parts = significant(node)
        mark = parts[-1]
        if len(parts) != 2 or not isinstance(mark, SymbolNode) or self.text(mark) not in WRITTEN_SCRIPTS:
            return self.join(node.children, script=script, group=group)
        # Only a run of primes shares one script, as f″ does; any other mark is its own.
        primes: list[SymbolNode] = []
        left: FormulaNode = node
        while isinstance(left, CompoundNode) and left.node_kind == "postfixScript":
            inner = significant(left)
            if len(inner) != 2 or not isinstance(inner[1], SymbolNode) or self.text(inner[1]) not in _PRIMES \
                    or any(isinstance(c, CommentNode) for c in left.children):
                break
            primes.insert(0, inner[1])
            left = inner[0]

        def raised(*marks: SymbolNode) -> str:
            return self.place(MARK, (), lambda: " ".join(self.leaf(m, WRITTEN_SCRIPTS[self.text(m)]) for m in marks))

        if primes and left is not node:
            base = self.base(left, lambda: self.tex(left, script=script, group=group), shown_group=False)
            return base + raised(*primes)
        operand = parts[0]
        # A base that already ends in a superscript shows its group: `a⁻¹⁻¹` is (a⁻¹)⁻¹.
        shown = isinstance(operand, CompoundNode) and operand.node_kind in ("postfixScript", "pow")
        base = self.base(
            operand, lambda: " ".join([self.tex(operand, script=script, group=group), *self.comments(node)]),
            shown_group=shown)
        return base + raised(mark)

    def image(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        # A set's image, `T '' E`, as the books write it, T(E) (Axler 7.99): two primes on T would
        # read as a second derivative. An applied function shows its group: `f x '' E` as (f x)(E).
        left, mark, right = self.operator_and_operands(node)

        def write() -> str:
            return self.tex(left, script=script, group=group)

        applied = isinstance(left, CompoundNode) and left.node_kind == "app"
        function = self.place(ADDED_PARENTHESES, (), write) if applied else write()
        return " ".join([function, *self.comments(node),
                         self.term_in_place(IMAGE, [mark], right, script=script, group=node.span)])

    def restriction(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        # Axler's restriction `T |_ U`: its operand a subscript to the bar, as LADR sets T|_U.
        # The checker may write the operator as one symbol or as `|` and `_` (Ch5A's notation).
        parts = significant(node)
        left, right, bar = parts[0], parts[-1], parts[1:-1]
        if len(parts) < 3 or not all(isinstance(leaf, SymbolNode) for leaf in bar):
            raise ValueError("restriction node without operand, operator, operand")
        operator = self.tex(left, script=script, group=group)
        return " ".join([operator, *self.comments(node), self.term_in_place(LOWERED, bar, right)])

    def division(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        # Only Lean's core division is a fraction; a declared slash, `V / U`, is `infix` and written.
        left, slash, right = self.operator_and_operands(node)
        notes = self.comments(node)
        bar = self.leaf(slash, r"\frac")
        top = self.term_in_place(SIDE_OF_A_BAR, [], left, script=script, group=group)
        bottom = self.term_in_place(SIDE_OF_A_BAR, [], right)
        return " ".join([*notes, bar + top + bottom])

    def euclidean_tuple(self, node: CompoundNode, head: IdentNode, args: list[FormulaNode], *, script: bool,
                        group: ByteSpan | None) -> str:
        power = "{" + self.tex(args[1], script=script, group=group) + "}" \
            + self.term_in_place(POWER_OF_A_FIELD, [head], args[0])
        listed = significant(node)[1]
        return " ".join([power, *(self.comments(node) if listed is args[0] else self.comments(node, listed))])

    def big_operator(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        """The sign with its range, which the comma ends, then the body. An integral over one name has its limits
        at the sign and ends in dt; over anything else, as over two names, it is set as written."""
        operator = big_operator(node, self.raw)
        if operator is None:
            raise ValueError("bigOperator node without a sign, a range, a comma and a body")

        integral = integral_range(operator, self.raw)
        if integral is None and writes(operator.sign, self.raw, "∫"):
            return self.join(node.children, script=script, group=group)
        pieces = [self.tex(operator.sign, script=script)]
        if integral is None:
            pieces.append(self.place(RANGE, [operator.comma], lambda: self.rows(operator.range)))
        else:
            limits = ((LOWER_LIMIT, integral.lower), (UPPER_LIMIT, integral.upper))
            pieces += [self.term_in_place(place, [limit[0]], limit[1]) for place, limit in limits if limit is not None]
        # No line can break inside a range, so after a long one it may, as before an argument.
        if not script and self.long and operator.comma.span.start - operator.sign.span.stop > SHORT_GROUP:
            pieces.append(BREAK_BETWEEN if group is None else BREAK_INSIDE)
        pieces.append(self.join(operator.rest, script=script, group=group))
        if integral is not None:
            pieces.append(self.place(DIFFERENTIAL, [operator.comma], lambda: self.tex(integral.variable, script=script)))
        return " ".join(pieces)

    def rows(self, range_: Sequence[FormulaNode]) -> str:
        """A big operator's range: one row, and the condition after `with` as a second."""
        nodes = _opened(range_, self.raw, "with")
        condition = next((k for k, node in enumerate(nodes) if writes(node, self.raw, "with")), None)
        if condition is None:
            return self.join(nodes, script=True, group=None)
        return r"\substack{" + self.join(nodes[:condition], script=True, group=None) + " " + self.place(
            NEXT_ROW, [nodes[condition]], lambda: self.join(nodes[condition + 1:], script=True, group=None)) + "}"

    def _emit_comments(self, nodes: Sequence[FormulaNode], *, script: bool, group: ByteSpan | None) -> list[str]:
        return [self.tex(child, script=script, group=group) for child in nodes if isinstance(child, CommentNode)]

    def _emit_connective_part(self, part: FormulaNode, mode: PartMode, *, script: bool,
                              group: ByteSpan | None) -> str:
        printed = _printed_part(part, mode, self.raw)
        node = printed.node
        if not isinstance(node, CompoundNode) or mode not in ("bracket", "keep_sign"):
            return self.tex(node, script=script, group=group)
        if node.node_kind == "propArrow":
            rendered = self.prop_arrow(node, script=script, group=group, force_keep_sign=printed.keep_sign)
        else:
            rendered = self.connective(node, script=script, group=group, forced_bracket=printed.forced_bracket,
                                       force_keep_sign=printed.keep_sign, outer_parens=printed.parens,
                                       outer_paren_comments=printed.paren_comments)
        assert rendered is not None
        return rendered

    def connective(
        self,
        node: CompoundNode,
        *,
        script: bool,
        group: ByteSpan | None,
        forced_bracket: BracketWord | None = None,
        force_keep_sign: bool = False,
        negated_disjunction: bool = False,
        outer_parens: Sequence[FormulaNode] = (),
        outer_paren_comments: tuple[Sequence[CommentNode], Sequence[CommentNode]] = ((), ()),
    ) -> str | None:
        """Typeset `∧`, `∨`, and `↔` according to `decide_connective`."""
        flat = _flatten_connective(node, self.raw, self.replacements)
        if flat is None:
            return None
        decision = decide_connective(flat.op, flat.parts, self.raw, forced_bracket=forced_bracket,
                                     force_keep_sign=force_keep_sign, replacements=self.replacements)
        pre_outer, post_outer = outer_paren_comments

        def write() -> str:
            pieces: list[str] = [
                *self._emit_comments(pre_outer, script=script, group=group),
                *self._emit_comments(flat.leading_comments, script=script, group=group),
            ]
            for index, (part, mode) in enumerate(zip(flat.parts, decision.part_modes)):
                part_tex = self._emit_connective_part(part, mode, script=script, group=group)
                if part_tex:
                    pieces.append(part_tex)
                if index < len(flat.signs):
                    before_comments, after_comments = flat.gaps[index]
                    pieces.extend(self._emit_comments(before_comments, script=script, group=group))
                    sign = flat.signs[index]
                    if decision.keep_sign:
                        op_tex = leaf_tex(sign, self.raw, script=script)
                    elif negated_disjunction:
                        op_tex = COMMA_NOR_TEX if (len(flat.parts) >= 3 or decision.comma_before_last) else NOR_TEX
                    elif index < len(flat.signs) - 1:
                        op_tex = LIST_COMMA_TEX
                    else:
                        op_tex = (COMMA_CONNECTIVE_TEX if decision.comma_before_last else CONNECTIVE_TEX)[flat.op]
                    pieces.append(self.leaf(sign, op_tex))
                    if not script:
                        mark = self.break_after(sign, group)
                        if mark is not None:
                            pieces.append(mark)
                    pieces.extend(self._emit_comments(after_comments, script=script, group=group))
            pieces.extend(self._emit_comments(flat.trailing_comments, script=script, group=group))
            pieces.extend(self._emit_comments(post_outer, script=script, group=group))
            return " ".join(p for p in pieces if p)

        if not negated_disjunction and decision.bracket is not None:
            place = BOTH_AND if decision.bracket == "both" else EITHER_OR
            return self.place(place, outer_parens, write)
        return write()

    def prop_arrow(
        self,
        node: CompoundNode,
        *,
        script: bool,
        group: ByteSpan | None,
        force_keep_sign: bool = False,
    ) -> str | None:
        """Typeset `A → B` between propositions (`node_kind == "propArrow"`) as `if A, then B`
        via `decide_prop_arrow`."""
        decision = decide_prop_arrow(node, self.raw, force_keep_sign=force_keep_sign,
                                     replacements=self.replacements)
        if decision is None:
            return None
        if decision.keep_sign:
            return self.join(node.children, script=script, group=group)

        def write() -> str:
            pieces: list[str] = self._emit_comments(node.children[:decision.left_index], script=script, group=group)
            left_tex = self.tex(decision.left, script=script, group=group)
            if left_tex:
                pieces.append(left_tex)
            pieces.extend(self._emit_comments(node.children[decision.left_index + 1:decision.arrow_index],
                                              script=script, group=group))
            pieces.append(self.leaf(decision.arrow_sym, THEN_TEX))
            if not script and self.ends_operand(_last_leaf(decision.left)):
                mark = self.break_after(decision.arrow_sym, group)
                if mark is not None:
                    pieces.append(mark)
            pieces.extend(self._emit_comments(node.children[decision.arrow_index + 1:decision.right_index],
                                              script=script, group=group))
            right_tex = self.tex(decision.right, script=script, group=group)
            if right_tex:
                pieces.append(right_tex)
            pieces.extend(self._emit_comments(node.children[decision.right_index + 1:], script=script, group=group))
            return " ".join(p for p in pieces if p)

        return self.place(IMPLICATION, (), write)

    def iff_link(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str | None:
        """Typeset a leading `↔` chain link (or the right half of a divided `↔`) through `decide_connective`."""
        link = _iff_link_parts(node, self.raw, self.replacements)
        if link is None:
            return None
        sym, rhs, i_sym, i_rhs = link
        decision = decide_connective("↔", (NumNode(ByteSpan(0, 0)), rhs), self.raw, replacements=self.replacements)
        pieces: list[str] = self._emit_comments(node.children[:i_sym], script=script, group=group)
        op_tex = leaf_tex(sym, self.raw, script=script) if decision.keep_sign else LEADING_IFF_TEX
        pieces.append(self.leaf(sym, op_tex))
        pieces.extend(self._emit_comments(node.children[i_sym + 1:i_rhs], script=script, group=group))
        rhs_tex = self._emit_connective_part(rhs, decision.part_modes[1], script=script, group=group)
        if rhs_tex:
            pieces.append(rhs_tex)
        pieces.extend(self._emit_comments(node.children[i_rhs + 1:], script=script, group=group))
        return " ".join(p for p in pieces if p)

    def negation(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str | None:
        """Typeset any `prefix("¬")` node through the one decision function `decide_negation`."""
        decision = decide_negation(node, self.raw, self.replacements)
        if decision is None:
            return None
        if isinstance(decision, SlashedNegationDecision):
            return self._emit_slashed_negation(node, decision, script=script, group=group)
        if isinstance(decision, CopulaNegationDecision):
            return self._emit_copula_negation(node, decision, script=script, group=group)
        if isinstance(decision, NegatedExistentialDecision):
            return self._emit_negated_existential(node, decision, script=script, group=group)
        return self._emit_case_negation(node, decision, script=script, group=group)

    def _emit_slashed_negation(
        self, node: CompoundNode, decision: SlashedNegationDecision, *, script: bool, group: ByteSpan | None,
    ) -> str:
        """Typeset `¬ (a R b)` or `¬ a R b` as `a ⧸R b` via `SlashedNegationDecision`."""
        inner = decision.inner
        j0, j1, j2 = decision.left_index, decision.rel_index, decision.right_index
        pre_outer = self._emit_comments(node.children[:decision.arg_index], script=script, group=group)

        def write() -> str:
            pieces: list[str] = [
                *self._emit_comments(decision.pre_paren_comments, script=script, group=group),
                *self._emit_comments(inner.children[:j0], script=script, group=group),
            ]
            left_tex = self.tex(decision.left, script=script, group=group)
            if left_tex:
                pieces.append(left_tex)
            pieces.extend(self._emit_comments(inner.children[j0 + 1:j1], script=script, group=group))
            pieces.append(self.leaf(decision.rel_sym, decision.slashed_tex))
            if not script and self.ends_operand(_last_leaf(decision.left)):
                mark = self.break_after(decision.rel_sym, group)
                if mark is not None:
                    pieces.append(mark)
            pieces.extend(self._emit_comments(inner.children[j1 + 1:j2], script=script, group=group))
            right_tex = self.tex(decision.right, script=script, group=group)
            if right_tex:
                pieces.append(right_tex)
            pieces.extend(self._emit_comments(inner.children[j2 + 1:], script=script, group=group))
            pieces.extend(self._emit_comments(decision.post_paren_comments, script=script, group=group))
            return " ".join(p for p in pieces if p)

        body = self.place(SLASHED_RELATION, [decision.neg_sym, *decision.parens], write)
        post_outer = self._emit_comments(node.children[decision.arg_index + 1:], script=script, group=group)
        return " ".join(p for p in [*pre_outer, body, *post_outer] if p)

    def _emit_copula_negation(
        self, node: CompoundNode, decision: CopulaNegationDecision, *, script: bool, group: ByteSpan | None,
    ) -> str:
        """Typeset `¬ (f is integrable)` as `f is not integrable` via `CopulaNegationDecision`."""
        copula = decision.copula
        copula_tex = COPULA_NEGATIONS[self.text(copula)]
        pre_outer = self._emit_comments(node.children[:decision.arg_index], script=script, group=group)

        flat_children: list[FormulaNode] = []
        for idx, child in enumerate(decision.inner.children):
            if idx == decision.body_index:
                assert isinstance(child, CompoundNode)
                flat_children.extend(child.children)
            else:
                flat_children.append(child)

        def write() -> str:
            pieces: list[str] = self._emit_comments(decision.pre_paren_comments, script=script, group=group)
            previous: FormulaNode | None = None
            gap = False
            for child in flat_children:
                if isinstance(child, WhitespaceNode):
                    gap = True
                    continue
                is_copula = child is copula
                prev_is_copula = previous is copula
                first = _first_leaf(child)
                if previous is not None and gap:
                    if is_copula:
                        if (self.written_space(_last_leaf(previous), first) is not None
                                and not script and self.long and not self.is_keyword(_last_leaf(previous))):
                            pieces.append(BREAK if group is None else BREAK_INSIDE)
                    elif not prev_is_copula:
                        space = self.written_space(_last_leaf(previous), first)
                        if space is not None:
                            pieces.append(space)
                            if not script and self.long and not self.is_keyword(_last_leaf(previous)):
                                if self.is_keyword(first):
                                    pieces.append(BREAK if group is None else BREAK_INSIDE)
                                elif group is None:
                                    pieces.append(BREAK_BETWEEN)
                                elif group.stop - group.start > SHORT_GROUP:
                                    pieces.append(BREAK_INSIDE)
                piece = self.leaf(copula, copula_tex) if is_copula else self.tex(child, script=script, group=group)
                if piece:
                    pieces.append(piece)
                if isinstance(child, CommentNode):
                    gap = True
                    continue
                if not script and not is_copula and previous is not None and isinstance(child, SymbolNode) \
                        and self.ends_operand(_last_leaf(previous)):
                    mark = self.break_after(child, group)
                    if mark is not None:
                        pieces.append(mark)
                previous = child
                gap = False
            pieces.extend(self._emit_comments(decision.post_paren_comments, script=script, group=group))
            return " ".join(p for p in pieces if p)

        body = self.place(COPULA_NEGATION, [decision.neg_sym, *decision.parens], write)
        post_outer = self._emit_comments(node.children[decision.arg_index + 1:], script=script, group=group)
        return " ".join(p for p in [*pre_outer, body, *post_outer] if p)

    def _emit_typed_binder_seq(
        self,
        nodes: Sequence[FormulaNode],
        parsed: _TypedBinderParts,
        *,
        outer_parens: Sequence[FormulaNode],
        script: bool,
        group: ByteSpan | None,
    ) -> str:
        """Emit `<vars...> : <type>` as `<vars...> ∈ <type>` inside `TYPED_BINDER`, or with its colon in `BINDER`."""
        def write() -> str:
            first, *others = parsed.var_indices
            pieces: list[str] = self._emit_comments(nodes[:first], script=script, group=group)
            pieces.append(self.tex(nodes[first], script=script, group=group))
            for prev_idx, comma_idx, var_idx in zip(parsed.var_indices, parsed.comma_indices, others, strict=False):
                variable = partial(self.tex, nodes[var_idx], script=script, group=group)
                if comma_idx is not None:
                    pieces.extend(self._emit_comments(nodes[prev_idx + 1:comma_idx], script=script, group=group))
                    pieces.append(self.tex(nodes[comma_idx], script=script, group=group))
                    pieces.extend(self._emit_comments(nodes[comma_idx + 1:var_idx], script=script, group=group))
                    pieces.append(variable())
                else:
                    pieces.extend(self._emit_comments(nodes[prev_idx + 1:var_idx], script=script, group=group))
                    pieces.append(self.place(NEXT_VARIABLE, (), variable))
            last_var_idx = parsed.var_indices[-1]
            pieces.extend(self._emit_comments(nodes[last_var_idx + 1:parsed.colon_index], script=script, group=group))
            if parsed.colon_group is not None:
                assert parsed.colon_in_group is not None and parsed.typ_in_group is not None
                pieces.extend(self._emit_comments(parsed.colon_group.children[:parsed.colon_in_group],
                                                  script=script, group=group))
            pieces.append(self.tex(parsed.colon_sym, script=script) if parsed.keeps_colon
                          else self.leaf(parsed.colon_sym, TYPED_BINDER_IN_TEX))
            if parsed.colon_group is not None:
                assert parsed.colon_in_group is not None and parsed.typ_in_group is not None
                pieces.extend(self._emit_comments(
                    parsed.colon_group.children[parsed.colon_in_group + 1:parsed.typ_in_group],
                    script=script, group=group))
            else:
                pieces.extend(self._emit_comments(nodes[parsed.colon_index + 1:parsed.typ_index],
                                                  script=script, group=group))
            pieces.append(self._emit_type(parsed.typ_node, script=script, group=group))
            if parsed.colon_group is not None:
                assert parsed.typ_in_group is not None
                pieces.extend(self._emit_comments(parsed.colon_group.children[parsed.typ_in_group + 1:],
                                                  script=script, group=group))
            pieces.extend(self._emit_comments(nodes[parsed.typ_index + 1:], script=script, group=group))
            return " ".join(p for p in pieces if p)

        return self.place(BINDER if parsed.keeps_colon else TYPED_BINDER, outer_parens, write)

    def _emit_type(self, node: FormulaNode, *, script: bool, group: ByteSpan | None) -> str:
        """Emit the type of a bound variable: the library's names of the number sets (`Nat`, `Int`, `Rat`, `Real`,
        `Complex`) as those sets, and a name in parentheses out of them."""
        inside, parentheses = _ungrouped([node], self.raw)
        if any(isinstance(child, CompoundNode) for child in inside):
            inside, parentheses = [node], ()
        outer, self.in_type = self.in_type, True
        tex = self.place(BINDER_TYPE, parentheses, lambda: self.join(inside, script=script, group=group))
        self.in_type = outer
        return tex

    def _emit_quant_binders(
        self,
        binder_nodes: Sequence[FormulaNode],
        *,
        script: bool,
        group: ByteSpan | None,
    ) -> str:
        """Emit a quantifier's binders, with typed ones as `x ∈ T` (and `Nat` as `ℕ`) out of their parentheses, and
        with `, ` between two bound items. Right after a name without a type, which would seem to share theirs, typed
        ones keep their parentheses."""
        nodes = binder_pieces(binder_nodes, self.raw, self.replacements)
        if (typed := _parse_typed_binder_seq(nodes, self.raw, self.replacements)) is not None:
            return self._emit_typed_binder_seq(nodes, typed, outer_parens=(), script=script, group=group)
        def is_variable(node: FormulaNode) -> bool:
            return is_bound_name(node, self.raw) or is_binder_in_brackets(node, self.raw)

        pieces: list[str] = []
        previous: FormulaNode | None = None
        gap = False
        for child in nodes:
            if isinstance(child, WhitespaceNode):
                gap = True
                continue
            if isinstance(child, CommentNode):
                pieces.append(self.tex(child, script=script, group=group))
                gap = True
                continue
            if is_binder_in_brackets(child, self.raw):
                parted = previous is not None and only_names(previous, self.raw, self.replacements) \
                    and not only_names(child, self.raw, self.replacements)
                write = partial(self._emit_bracketed_binder, child, keeps_parentheses=parted, script=script,
                                group=group)
            else:
                write = partial(self.tex, child, script=script, group=group)
            if previous is not None and is_variable(previous) and is_variable(child):
                pieces.append(self.place(NEXT_VARIABLE, (), write))
            else:
                space = self.written_space(_last_leaf(previous), _first_leaf(child)) if previous is not None and gap \
                    else None
                pieces.extend(piece for piece in (space, write()) if piece)
            previous = child
            gap = False
        return " ".join(pieces)

    def _emit_bracketed_binder(self, node: CompoundNode, *, keeps_parentheses: bool, script: bool,
                               group: ByteSpan | None) -> str:
        """Emit a binder in brackets (`is_binder_in_brackets`): `(x y : T)` out of its parentheses unless it keeps them,
        `[Add T]` as written, and any other in its brackets. `(x : T := v)` keeps its parentheses and its colon."""
        sig = [k for k, child in enumerate(node.children) if not is_trivia(child)]
        opening, closing = node.children[sig[0]], node.children[sig[-1]]
        if node.span in self.replacements or writes(opening, self.raw, "["):
            return self.tex(node, script=script, group=group)
        inside = binder_pieces(node.children[sig[0] + 1:sig[-1]], self.raw, self.replacements)
        typed = _parse_typed_binder_seq(inside, self.raw, self.replacements)
        before = self._emit_comments(node.children[:sig[0]], script=script, group=group)
        binders = partial(self._emit_quant_binders, inside, script=script, group=group)
        has_a_colon = any(writes(_first_leaf(piece), self.raw, ":", ":=") for piece in inside)
        if keeps_parentheses or not writes(opening, self.raw, "(") or typed is None and has_a_colon:
            body = [self.tex(opening, script=script, group=group), binders(),
                    self.tex(closing, script=script, group=group)]
        elif typed is not None:
            body = [self._emit_typed_binder_seq(inside, typed, outer_parens=(opening, closing), script=script,
                                                group=group)]
        else:
            body = [self.place(BINDER, (opening, closing), binders)]
        after = self._emit_comments(node.children[sig[-1] + 1:], script=script, group=group)
        return " ".join(piece for piece in [*before, *body, *after] if piece)

    def set_builder(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str | None:
        """Typeset `{x : T | P}` / `{x : T // P}` as `{x ∈ T | P}` / `{x ∈ T // P}` via
        `decide_set_builder_binder`, mapping `Nat`→`ℕ` etc. and keeping `:` on arrow types."""
        decision = decide_set_builder_binder(node, self.raw, self.replacements)
        if decision is None:
            return None
        pieces: list[str] = self._emit_comments(node.children[:decision.open_index], script=script, group=group)
        pieces.append(self.tex(node.children[decision.open_index], script=script, group=group))
        pieces.append(self._emit_typed_binder_seq(decision.binder_nodes, decision.parsed, outer_parens=(),
                                                  script=script, group=group))
        bar_sym = node.children[decision.bar_index]
        assert isinstance(bar_sym, SymbolNode)
        rest_tex = self.join(node.children[decision.bar_index:], script=script, group=group)
        if rest_tex:
            pieces.append(rest_tex)
        return " ".join(p for p in pieces if p)

    def quantifier(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str | None:
        """Typeset `∃ x, φ` as `there is x such that φ` and `∀ x, φ` as `for every x, φ`
        via `decide_quantifier`, printing typed binders as `x ∈ T` (never `: Nat`)."""
        decision = decide_quantifier(node, self.raw, self.replacements)
        if decision is None:
            return None
        binders = node.children[decision.quant_index + 1:decision.comma_index]
        place = UNIVERSAL if decision.kind == "forall" else \
            EXISTENTIAL_OF_SEVERAL if binds_several(binders, self.raw) else EXISTENTIAL
        comma_tex = SUCH_THAT_TEX if decision.kind == "exists" else FOR_ALL_COMMA_TEX

        def write() -> str:
            pieces: list[str] = self._emit_comments(node.children[:decision.quant_index], script=script, group=group)
            binders_tex = self._emit_quant_binders(binders, script=script, group=group)
            if binders_tex:
                pieces.append(binders_tex)
            pieces.append(self.leaf(decision.comma_sym, comma_tex))
            if not script:
                mark = self.break_after(decision.comma_sym, group)
                if mark is not None:
                    pieces.append(mark)
            pieces.extend(self._emit_comments(node.children[decision.comma_index + 1:decision.body_index],
                                              script=script, group=group))
            body_tex = self.tex(decision.body, script=script, group=group)
            if body_tex:
                pieces.append(body_tex)
            pieces.extend(self._emit_comments(node.children[decision.body_index + 1:], script=script, group=group))
            return " ".join(p for p in pieces if p)

        return self.place(place, [decision.quant_sym], write)

    def _emit_negated_existential(
        self, node: CompoundNode, decision: NegatedExistentialDecision, *, script: bool, group: ByteSpan | None,
    ) -> str:
        """Typeset `¬ ∃ x, φ` and `¬ (∃ x, φ)` as `there is no x such that φ` via `NegatedExistentialDecision`."""
        inner = decision.inner
        binders = inner.children[decision.exists_index + 1:decision.comma_index]
        pre_outer = self._emit_comments(node.children[:decision.arg_index], script=script, group=group)

        def write() -> str:
            pieces: list[str] = [
                *self._emit_comments(decision.pre_paren_comments, script=script, group=group),
                *self._emit_comments(inner.children[:decision.exists_index], script=script, group=group),
            ]
            binders_tex = self._emit_quant_binders(binders, script=script, group=group)
            if binders_tex:
                pieces.append(binders_tex)
            pieces.append(self.leaf(decision.comma_sym, SUCH_THAT_TEX))
            if not script:
                mark = self.break_after(decision.comma_sym, group)
                if mark is not None:
                    pieces.append(mark)
            pieces.extend(self._emit_comments(inner.children[decision.comma_index + 1:decision.body_index],
                                              script=script, group=group))
            body_tex = self.tex(decision.body, script=script, group=group)
            if body_tex:
                pieces.append(body_tex)
            pieces.extend(self._emit_comments(inner.children[decision.body_index + 1:], script=script, group=group))
            pieces.extend(self._emit_comments(decision.post_paren_comments, script=script, group=group))
            return " ".join(p for p in pieces if p)

        place = NEGATED_EXISTENTIAL_OF_SEVERAL if binds_several(binders, self.raw) else NEGATED_EXISTENTIAL
        body = self.place(place, [decision.neg_sym, *decision.parens, decision.exists_sym], write)
        post_outer = self._emit_comments(node.children[decision.arg_index + 1:], script=script, group=group)
        return " ".join(p for p in [*pre_outer, body, *post_outer] if p)

    def _emit_case_negation(
        self, node: CompoundNode, decision: CaseNegationDecision, *, script: bool, group: ByteSpan | None,
    ) -> str:
        """Typeset `¬ (P ∨ Q)` as `neither P nor Q`, `¬ (P ∧ Q)` as `it is not the case that both P and Q`,
        and any remaining `¬ φ` as `it is not the case that φ` via `CaseNegationDecision`."""
        pre_outer = self._emit_comments(node.children[:decision.arg_index], script=script, group=group)

        def write() -> str:
            pieces: list[str] = self._emit_comments(decision.pre_paren_comments, script=script, group=group)
            if decision.kind == "neither_nor":
                assert isinstance(decision.body, CompoundNode)
                body_tex = self.connective(decision.body, script=script, group=group, negated_disjunction=True)
                assert body_tex is not None
            elif decision.kind == "not_both":
                assert isinstance(decision.body, CompoundNode)
                body_tex = self.connective(decision.body, script=script, group=group, forced_bracket="both")
                assert body_tex is not None
            else:
                body_tex = self.tex(decision.body, script=script, group=group)
            pieces.append(body_tex)
            pieces.extend(self._emit_comments(decision.post_paren_comments, script=script, group=group))
            return " ".join(p for p in pieces if p)

        place = NEITHER_NOR if decision.kind == "neither_nor" else NOT_THE_CASE
        body = self.place(place, [decision.neg_sym, *decision.dropped_parens], write)
        post_outer = self._emit_comments(node.children[decision.arg_index + 1:], script=script, group=group)
        return " ".join(p for p in [*pre_outer, body, *post_outer] if p)


def _typeset(tree: FormulaNode, raw: bytes, replacements: Mapping[ByteSpan, Replacement], *, solidus: bool,
             in_words: bool, closed: Collection[ByteSpan]) -> tuple[str, Sequence[Emission | Placed]]:
    """The TeX of `tree` with every written leaf accounted for, and the record of what each leaf contributed. The parts
    of it that are in `closed` take parentheses."""
    written = raw[tree.span.start:tree.span.stop].decode("utf-8")
    brackets = added_brackets(tree, raw, solidus=solidus).difference(replacements).union(closed)
    typesetter = _Typesetter(raw, replacements, brackets, len(written) > LONG_FORMULA, solidus, in_words)
    tree_tex = typesetter.tex(tree)
    if isinstance(tree, SymbolNode) and written in ("^", "/"):
        # An operator named alone, Axler's `grouping as ^ does`: its character, as written.
        tree_tex = r"\text{\textasciicircum}" if written == "^" else "/"
        typesetter.emitted = [Emission((tree.span,), tree_tex)]
    check_tokens(tree, raw, typesetter.emitted, tree_tex)
    return tree_tex, typesetter.emitted


def _runs_on(tree: FormulaNode, raw: bytes, replacements: Mapping[ByteSpan, Replacement], around: Beside, *,
             solidus: bool) -> bool:
    """Whether `tree`, its logic in words, would seem to go on with what its sentence says `around` it. A formula without
    a sign of logic prints the words of its text, unless a rule of notation sets all of it."""
    if tree.span not in replacements and not any(writes(leaf, raw, *SIGNS_OF_LOGIC) for leaf in formula_leaves(tree)):
        return False
    run = _flatten_connective(tree, raw, replacements) if isinstance(tree, CompoundNode) else None
    if run is not None and not decide_connective(run.op, run.parts, raw, replacements=replacements).keep_sign \
            and (around.joined or around.goes_on and run.op == "↔"):  # which no comma ends
        return True
    return closing_parentheses(tree, raw, replacements, solidus=solidus, around=around) \
        != closing_parentheses(tree, raw, replacements, solidus=solidus)


def _takes_in(tree: FormulaNode, raw: bytes, replacements: Mapping[ByteSpan, Replacement], around: Beside, *,
              solidus: bool) -> bool:
    """Whether `tree`, its signs as typed, may seem to go on with what its sentence says `around` it. One side of `p → q`
    may take in what "and" joins to the formula, and a quantifier at its end, or a comma that a rule of notation prints
    there, whatever follows."""
    joins = isinstance(tree, CompoundNode) and tree.span not in replacements and (
        tree.node_kind == "propArrow" or _connective_op(tree, raw) is not None)
    opened, end = forms(tree, raw, replacements), tree
    while isinstance(end, CompoundNode) and end.span not in opened and end.span not in replacements \
            and (parts := significant(end)):
        end = parts[-1]
    return around.joined and joins \
        or end.span in closing_parentheses(end, raw, replacements, solidus=solidus, around=around)


def formula_tex(tree: FormulaNode, raw: bytes,
                replacements: Mapping[ByteSpan, Replacement] | None = None, *, solidus: bool = False,
                whole: FormulaNode | None = None, claim: bool = True, around: Beside = ALONE,
                in_words: bool = True) -> str:
    """The TeX of the checker's formula `tree`, whose leaves slice `raw`, with every written leaf
    accounted for (`token_check.check_tokens`); `replacements` are `--table`'s matched subtrees.
    With `solidus`, as running text writes a formula quoted in prose, a division keeps its slash. Unless the formula
    may be a `claim`, a `∀` or an arrow that it begins with makes a type.

    Its logic prints `in_words` only where a reader can take them in one way, as Lean parsed the formula
    (`reading.confirmed`), and where they do not seem to go on with what its sentence says `around` it. Otherwise all of
    it keeps its signs and its parentheses as typed, within parentheses if its signs may seem to go on as well. Where
    `tree` is a half of `whole` (`divide`), it prints as it does in `whole`, and `replacements` are those of both
    halves."""
    reps: Mapping[ByteSpan, Replacement] = replacements or {}
    formula = tree if whole is None else whole
    types = signs_of_types(formula, raw, reps, claim=claim)
    marked = with_types(formula, types)
    closed = closing_parentheses(marked, raw, reps, solidus=solidus)
    tex, record = _typeset(marked, raw, reps, solidus=solidus, in_words=True, closed=closed)
    if not in_words or _runs_on(marked, raw, reps, around, solidus=solidus) or not confirmed(record, marked, raw, reps):
        closed = frozenset({formula.span} if _takes_in(marked, raw, reps, around, solidus=solidus) else ())
        return _typeset(tree, raw, reps, solidus=solidus, in_words=False, closed=closed)[0]
    if tree is formula:
        return tex
    return _typeset(with_types(tree, types), raw, reps, solidus=solidus, in_words=True, closed=closed)[0]
