"""Apply only explicit notation rules (`--table`) to the checker's formula trees.

Everything outside a matched rule keeps the ordinary typesetter (`source_math`). A colon inside
what a hole holds stops nothing because the hole still prints it; a colon outside the holes
requires a key that writes one. A coercion outside the holes makes a subtree ineligible, though
rules may still match inside it. A comment is no part of a term. Matching compares the checker's
node kinds and the written names of leaves; it reads no formula text.
"""

from __future__ import annotations

import re
from collections.abc import Collection, Iterator, Mapping, Sequence
from dataclasses import dataclass

from render.document import (ByteSpan, CommentNode, CompoundNode, FormulaNode, IdentNode, NumNode,
                             ProjNode, SymbolNode, WhitespaceNode, big_operator, formula_leaves)
from render.forms import LOGIC_ON_THE_LINE, on_the_line
from render.leaf_tex import leaf_tex
from render.levels import (ALONE, WHOLE, Ends, Hole, Place, printed_ends, set_in, written_ends, written_place,
                           written_terms)
from render.notation import (PAscribe, PApp, PBigOp, PBracket, Pattern, PField, PFun, PGroup, PHole, PInfix, PName,
                             PPostfix, PPrefix, PTuple, PWord, Rule, Table)
from render.source_math import Replacement, added_brackets, application_arguments, formula_tex, integral_range
from render.token_check import only_groups, significant

_FUN_KEYWORDS = frozenset({"fun", "λ"})
_MAPS_TO = frozenset({"↦", "=>"})
_INFIX_KINDS = frozenset({"infix", "div", "pow", "restriction", "image", "ringArrow", "group"})
_RANGE_CONNECTORS = frozenset({"∈", "∉", "≤", "≥", "<", ">", "∣", "∤", "≡", "≢", ":", "with", "of", "in", "..", "(mod"})


def _descendants(node: FormulaNode) -> list[FormulaNode]:
    if isinstance(node, CompoundNode):
        return [node, *(d for child in node.children for d in _descendants(child))]
    return [node]


def has_formal_annotations(node: FormulaNode, raw: bytes) -> bool:
    """Whether `node` holds an ascription, a coercion or a typed binder's `:`."""
    return any((isinstance(d, CompoundNode) and d.node_kind in ("ascribe", "coe"))
               or (isinstance(d, SymbolNode) and raw[d.span.start:d.span.stop] == b":")
               for d in _descendants(node))


def _pattern_writes_colon(pattern: Pattern) -> bool:
    """Whether `pattern` explicitly writes a colon (as in `(#1 : T)` or `∫ #x : ℝ, #1`)."""
    match pattern:
        case PAscribe():
            return True
        case PName(":"):
            return True
        case PHole() | PName():
            return False
        case PField(base, _) | PPostfix(base, _) | PBracket(_, base, _):
            return _pattern_writes_colon(base)
        case PPrefix(_, operand):
            return _pattern_writes_colon(operand)
        case PWord(_, _, items, _) | PTuple(_, items, _) | PGroup(items):
            return any(_pattern_writes_colon(item) for item in items)
        case PApp(head, args):
            return _pattern_writes_colon(head) or any(_pattern_writes_colon(arg) for arg in args)
        case PInfix(_, left, right):
            return _pattern_writes_colon(left) or _pattern_writes_colon(right)
        case PFun(_, ty, body):
            return ty is not None or _pattern_writes_colon(body)
        case PBigOp(_, rng, body, tail):
            return any(_pattern_writes_colon(p) for p in (*rng, body, *tail))


def _outside_holes(node: FormulaNode, hole_spans: frozenset[ByteSpan]) -> Iterator[FormulaNode]:
    """Every node of `node` not inside any subtree bound to a hole."""
    if node.span in hole_spans:
        return
    yield node
    if isinstance(node, CompoundNode):
        for child in node.children:
            yield from _outside_holes(child, hole_spans)


def _has_unmatched_annotation(
    node: FormulaNode, pattern: Pattern, hole_spans: frozenset[ByteSpan], raw: bytes
) -> bool:
    """Whether `node` has a coercion outside its holes, or an ascription/colon outside its holes
    that `pattern` does not write."""
    writes_colon = _pattern_writes_colon(pattern)
    for d in _outside_holes(node, hole_spans):
        if isinstance(d, CompoundNode) and d.node_kind == "coe":
            return True
        if not writes_colon and (
            (isinstance(d, CompoundNode) and d.node_kind == "ascribe")
            or (isinstance(d, SymbolNode) and _written(d, raw) == b":")
        ):
            return True
    return False


def _written(node: FormulaNode, raw: bytes) -> bytes:
    return raw[node.span.start:node.span.stop]


def _written_str(node: FormulaNode, raw: bytes) -> str:
    return raw[node.span.start:node.span.stop].decode("utf-8")


def _literal_spelling(pattern: Pattern) -> str | None:
    """The single-symbol spelling of a hole-free `PWord` such as `ℚ(i)` or `ℤ[i]`."""
    match pattern:
        case PName(name):
            return name
        case PInfix("/", left, right):
            l_str, r_str = _literal_spelling(left), _literal_spelling(right)
            return f"{l_str}/{r_str}" if l_str is not None and r_str is not None else None
        case PWord(name, open_, args, close):
            parts = [_literal_spelling(a) for a in args]
            if any(p is None for p in parts):
                return None
            return f"{name}{open_}{', '.join(p for p in parts if p is not None)}{close}"
        case _:
            return None


def _split_comma_args(
    nodes: Sequence[FormulaNode], raw: bytes, *, unwrap_tuple: bool = False
) -> list[FormulaNode] | None:
    """Split an argument sequence on top-level `,` separators.

    When `unwrap_tuple` is set (inside parenthesized tuples, lists or function calls), unwraps Lean's
    single transparent tuple-contents `group[a, ',', b]`, in which each term is one node, without unwrapping
    a term that writes a comma of its own, such as `trays(h, A, B)` or `for every x ∈ S, p x`. A 3-node flat
    infix slot `[lhs, SymbolNode(op), rhs]` (as `scoped syntax` writes inside `petalsAt(q < n, y)` or
    `family(x ∈ S, e)`) is grouped as one operand."""
    items = list(nodes)
    if unwrap_tuple and len(items) == 1 and isinstance(items[0], CompoundNode) and items[0].node_kind == "group":
        inner = significant(items[0])
        if len(inner) > 1 and all((_written(c, raw) == b",") == (at % 2 == 1) for at, c in enumerate(inner)):
            items = inner

    def _slot(cur: list[FormulaNode]) -> FormulaNode | None:
        if len(cur) == 1:
            return cur[0]
        if len(cur) == 3 and isinstance(cur[1], SymbolNode):
            return CompoundNode(ByteSpan(cur[0].span.start, cur[2].span.stop), "group", None, None, tuple(cur))
        return None

    args: list[FormulaNode] = []
    cur: list[FormulaNode] = []
    for item in items:
        if isinstance(item, SymbolNode) and _written(item, raw) == b",":
            slot = _slot(cur)
            if slot is None:
                return None
            args.append(slot)
            cur = []
        else:
            cur.append(item)
    slot = _slot(cur)
    if slot is None:
        return None
    args.append(slot)
    return args


def _is_alpha_word_symbol(node: FormulaNode, raw: bytes) -> bool:
    if not isinstance(node, SymbolNode):
        return False
    text = _written_str(node, raw)
    return bool(text) and text.isalpha()


def _flatten_phrase_group(nodes: Sequence[FormulaNode], raw: bytes) -> list[FormulaNode]:
    """Open nested phrase-word `group`s (such as Lean's `group[is, all, of]`) without flattening
    operand subexpressions."""
    out: list[FormulaNode] = []
    for child in nodes:
        if isinstance(child, CompoundNode) and child.node_kind == "group":
            inner = significant(child)
            if inner and all(_is_alpha_word_symbol(c, raw)
                             or (isinstance(c, CompoundNode) and c.node_kind == "group")
                             for c in inner):
                nested = _flatten_phrase_group(inner, raw)
                if nested and all(_is_alpha_word_symbol(c, raw) for c in nested):
                    out.extend(nested)
                    continue
        out.append(child)
    return out


def _is_range_connector(node: FormulaNode, raw: bytes) -> bool:
    return isinstance(node, SymbolNode) and _written_str(node, raw) in _RANGE_CONNECTORS


def _flatten_range(nodes: Sequence[FormulaNode], raw: bytes) -> list[FormulaNode]:
    """Flatten Lean/Mathlib's range `group` wrappers (such as `group[i, group[∈, S]]` or
    `group[with, cond]`) while leaving operand groups such as `shelf(n)` or `p prime` intact."""
    out: list[FormulaNode] = []
    for child in nodes:
        if isinstance(child, WhitespaceNode):
            continue
        if isinstance(child, CompoundNode) and child.node_kind == "group":
            inner = significant(child)
            if inner and (_is_range_connector(inner[0], raw)
                          or (len(inner) >= 2 and _is_range_connector(inner[1], raw))
                          or (len(inner) >= 2 and isinstance(inner[-1], CompoundNode)
                              and inner[-1].node_kind == "group"
                              and (last_terms := significant(inner[-1]))
                              and _is_range_connector(last_terms[0], raw))):
                out.extend(_flatten_range(inner, raw))
                continue
        if isinstance(child, CompoundNode) and child.node_kind == "infix" \
                and child.op in _RANGE_CONNECTORS:
            out.extend(_flatten_range(significant(child), raw))
            continue
        out.append(child)
    return out


def _flatten_group_parts(nodes: Sequence[FormulaNode], raw: bytes) -> list[FormulaNode]:
    """Flatten transparent phrase/mixfix wrapper groups for `PGroup` matching."""
    out: list[FormulaNode] = []
    for child in nodes:
        if isinstance(child, WhitespaceNode):
            continue
        if isinstance(child, CompoundNode) and child.node_kind == "group":
            inner = significant(child)
            if inner and (all(_is_alpha_word_symbol(c, raw) for c in inner)
                          or _is_range_connector(inner[0], raw)
                          or (len(inner) >= 2 and _is_range_connector(inner[1], raw))):
                out.extend(_flatten_group_parts(inner, raw))
                continue
        out.append(child)
    return out


def _match_seq(patterns: Sequence[Pattern], nodes: Sequence[FormulaNode], raw: bytes,
               binds: dict[str, FormulaNode], hole_spans: set[ByteSpan]) -> bool:
    """Match a sequence of `patterns` against `nodes`, allowing `PName("(mod")` to match either
    Lean's single `SymbolNode("(mod")` or a `(`, `mod` pair."""
    pi, ni = 0, 0
    while pi < len(patterns) and ni < len(nodes):
        pat = patterns[pi]
        if isinstance(pat, PName) and pat.name == "(mod":
            if isinstance(nodes[ni], SymbolNode) and _written(nodes[ni], raw) == b"(mod":
                pi += 1
                ni += 1
                continue
            if ni + 1 < len(nodes) and isinstance(nodes[ni], SymbolNode) \
                    and isinstance(nodes[ni + 1], SymbolNode) \
                    and _written(nodes[ni], raw) == b"(" and _written(nodes[ni + 1], raw) == b"mod":
                pi += 1
                ni += 2
                continue
            return False
        if not _match(pat, nodes[ni], raw, binds, hole_spans):
            return False
        pi += 1
        ni += 1
    return pi == len(patterns) and ni == len(nodes)


def _match_word_box(open_: str, close: str, args: Sequence[Pattern], node: FormulaNode,
                    raw: bytes, binds: dict[str, FormulaNode], hole_spans: set[ByteSpan]) -> bool:
    if not isinstance(node, CompoundNode):
        return False
    terms = significant(node)
    if len(terms) < 3 or not isinstance(terms[0], SymbolNode) or not isinstance(terms[-1], SymbolNode):
        return False
    if _written(terms[0], raw) != open_.encode("utf-8") or _written(terms[-1], raw) != close.encode("utf-8"):
        return False
    arg_nodes = _split_comma_args(terms[1:-1], raw, unwrap_tuple=True)
    return arg_nodes is not None and len(arg_nodes) == len(args) \
        and all(_match(p, a, raw, binds, hole_spans) for p, a in zip(args, arg_nodes))


def _function(node: FormulaNode, raw: bytes) -> tuple[FormulaNode, FormulaNode | None, FormulaNode] | None:
    """The variable of a function, the type after it if the function writes one there, and the body: `fun x : A ↦ b` gives
    x, A and b. Two variables, or one in parentheses, are one node in the variable's place. None for any other term."""
    if not (isinstance(node, CompoundNode) and node.node_kind == "quant"):
        return None
    terms = significant(node)
    if len(terms) != 2 or _written_str(terms[0], raw) not in _FUN_KEYWORDS:
        return None
    scope = terms[1]
    if not (isinstance(scope, CompoundNode) and scope.node_kind == "quant"):
        return None
    parts = significant(scope)
    if len(parts) not in (3, 4) or _written_str(parts[-2], raw) not in _MAPS_TO:
        return None
    if len(parts) == 3:
        return parts[0], None, parts[2]
    # Lean's `optType`: one group of the colon and the type.
    annotation = significant(parts[1]) if isinstance(parts[1], CompoundNode) else []
    if len(annotation) != 2 or _written(annotation[0], raw) != b":":
        return None
    return parts[0], annotation[1], parts[3]


def _match(pattern: Pattern, node: FormulaNode, raw: bytes, binds: dict[str, FormulaNode],
           hole_spans: set[ByteSpan]) -> bool:
    match pattern:
        case PHole(key, name_only):
            if name_only and not isinstance(node, IdentNode):
                return False
            if key in binds:
                if _written(binds[key], raw) != _written(node, raw):
                    return False
                hole_spans.add(node.span)
                return True
            binds[key] = node
            hole_spans.add(node.span)
            return True
        case PName(name):
            if isinstance(node, IdentNode):
                return node.name == name
            return isinstance(node, (SymbolNode, NumNode)) and _written(node, raw) == name.encode("utf-8")
        case PField(base, field):
            # The checker's projection, `(f x).card`, `p.1`, or `(r • v).norm`; a dotted name such as
            # `s.card` reaches the formatter as one name, which it cannot tell from a constant's.
            if not (isinstance(node, CompoundNode) and node.node_kind == "group"):
                return False
            terms = significant(node)
            return len(terms) == 2 and isinstance(terms[1], ProjNode) and terms[1].field == field \
                and _match(base, terms[0], raw, binds, hole_spans)
        case PPostfix(base, op):
            if not (isinstance(node, CompoundNode) and node.node_kind == "postfixScript"):
                return False
            terms = significant(node)
            return len(terms) == 2 and isinstance(terms[1], SymbolNode) \
                and _written(terms[1], raw) == op.encode("utf-8") and _match(base, terms[0], raw, binds, hole_spans)
        case PPrefix(op, operand):
            if not (isinstance(node, CompoundNode) and node.node_kind == "prefix" and node.op == op):
                return False
            terms = significant(node)
            return len(terms) == 2 and isinstance(terms[0], SymbolNode) \
                and _written(terms[0], raw) == op.encode("utf-8") and _match(operand, terms[1], raw, binds, hole_spans)
        case PWord(name, open_, args, close):
            # Zero-hole symbol notation such as `ℚ(i)` or `ℤ[i]`.
            if isinstance(node, (SymbolNode, IdentNode)):
                spelling = _literal_spelling(pattern)
                return spelling is not None and _written(node, raw) == spelling.encode("utf-8")
            if not isinstance(node, CompoundNode):
                return False
            if node.node_kind == "group":
                terms = significant(node)
                if len(terms) >= 3 and isinstance(terms[0], SymbolNode) and isinstance(terms[-1], SymbolNode) \
                        and _written(terms[0], raw) == f"{name}{open_}".encode("utf-8") \
                        and _written(terms[-1], raw) == close.encode("utf-8"):
                    arg_nodes = _split_comma_args(terms[1:-1], raw)
                    return arg_nodes is not None and len(arg_nodes) == len(args) \
                        and all(_match(p, a, raw, binds, hole_spans) for p, a in zip(args, arg_nodes))
                if len(terms) >= 4 and isinstance(terms[1], SymbolNode) and isinstance(terms[-1], SymbolNode) \
                        and _written(terms[1], raw) == open_.encode("utf-8") \
                        and _written(terms[-1], raw) == close.encode("utf-8") \
                        and _match(PName(name), terms[0], raw, binds, hole_spans):
                    arg_nodes = _split_comma_args(terms[2:-1], raw)
                    return arg_nodes is not None and len(arg_nodes) == len(args) \
                        and all(_match(p, a, raw, binds, hole_spans) for p, a in zip(args, arg_nodes))
                return False
            if node.node_kind == "app":
                written_args = application_arguments(node)
                return len(written_args) == 1 and _match(PName(name), significant(node)[0], raw, binds, hole_spans) \
                    and _match_word_box(open_, close, args, written_args[0], raw, binds, hole_spans)
            return False
        case PApp(head, args):
            if not isinstance(node, CompoundNode):
                return False
            if node.node_kind == "app":
                written_args = application_arguments(node)
                return len(written_args) == len(args) and _match(head, significant(node)[0], raw, binds, hole_spans) \
                    and all(_match(p, a, raw, binds, hole_spans) for p, a in zip(args, written_args))
            if node.node_kind == "group":
                terms = significant(node)
                if len(args) == 1 and isinstance(args[0], PBracket) and len(terms) == 4 \
                        and isinstance(terms[1], SymbolNode) and isinstance(terms[3], SymbolNode) \
                        and _written(terms[1], raw) == args[0].open.encode("utf-8") \
                        and _written(terms[3], raw) == args[0].close.encode("utf-8"):
                    return _match(head, terms[0], raw, binds, hole_spans) \
                        and _match(args[0].inner, terms[2], raw, binds, hole_spans)
                if any(isinstance(p, PName) for p in (head, *args)):
                    flat = _flatten_phrase_group(terms, raw)
                    if len(flat) == 1 + len(args) and any(
                            isinstance(p, PName) and _is_alpha_word_symbol(a, raw)
                            for p, a in zip((head, *args), flat)):
                        return _match(head, flat[0], raw, binds, hole_spans) \
                            and all(_match(p, a, raw, binds, hole_spans) for p, a in zip(args, flat[1:]))
            return False
        case PInfix(op, left, right):
            if not (isinstance(node, CompoundNode) and node.node_kind in _INFIX_KINDS):
                return False
            if node.op is not None and node.op != op:
                return False
            terms = significant(node)
            if node.node_kind == "restriction" and node.op == op and len(terms) >= 3:
                return _match(left, terms[0], raw, binds, hole_spans) \
                    and _match(right, terms[-1], raw, binds, hole_spans)
            # A binder's membership/relation (`for every d ∈ shelf(r)`) is lowered as `group[d, group[∈, shelf(r)]]`.
            if node.node_kind == "group" and len(terms) == 2 \
                    and isinstance(terms[1], CompoundNode) and terms[1].node_kind == "group":
                rhs_terms = significant(terms[1])
                if len(rhs_terms) == 2 and isinstance(rhs_terms[0], SymbolNode) \
                        and _written(rhs_terms[0], raw) == op.encode("utf-8"):
                    return _match(left, terms[0], raw, binds, hole_spans) \
                        and _match(right, rhs_terms[1], raw, binds, hole_spans)
            return len(terms) == 3 and isinstance(terms[1], SymbolNode) \
                and _written(terms[1], raw) == op.encode("utf-8") \
                and _match(left, terms[0], raw, binds, hole_spans) and _match(right, terms[2], raw, binds, hole_spans)
        case PBracket(open_, inner, close):
            if not isinstance(node, CompoundNode):
                return False
            terms = significant(node)
            return len(terms) == 3 and isinstance(terms[0], SymbolNode) and isinstance(terms[2], SymbolNode) \
                and _written(terms[0], raw) == open_.encode("utf-8") \
                and _written(terms[2], raw) == close.encode("utf-8") \
                and _match(inner, terms[1], raw, binds, hole_spans)
        case PTuple(open_, items, close):
            return _match_word_box(open_, close, items, node, raw, binds, hole_spans)
        case PAscribe(term, ty):
            if not (isinstance(node, CompoundNode) and node.node_kind == "ascribe"):
                return False
            terms = significant(node)
            if len(terms) == 5 and isinstance(terms[0], SymbolNode) and isinstance(terms[2], SymbolNode) \
                    and isinstance(terms[4], SymbolNode) and _written(terms[0], raw) == b"(" \
                    and _written(terms[2], raw) == b":" and _written(terms[4], raw) == b")":
                return _match(term, terms[1], raw, binds, hole_spans) and _match(ty, terms[3], raw, binds, hole_spans)
            if len(terms) == 3 and isinstance(terms[1], SymbolNode) and _written(terms[1], raw) == b":":
                return _match(term, terms[0], raw, binds, hole_spans) and _match(ty, terms[2], raw, binds, hole_spans)
            return False
        case PFun(binder, ty, body):
            function = _function(node, raw)
            if function is None:
                return False
            variable, written_type, value = function
            # A key that writes no type takes no function that does: the page would lose it.
            return (_match(binder, variable, raw, binds, hole_spans) if binder is not None
                    else _written(variable, raw) == b"_") \
                and (written_type is None if ty is None
                     else written_type is not None and _match(ty, written_type, raw, binds, hole_spans)) \
                and _match(body, value, raw, binds, hole_spans)
        case PBigOp(op, range_parts, body, tail):
            if not isinstance(node, CompoundNode):
                return False
            if not tail and node.node_kind == "bigOperator" and node.op == op:
                big = big_operator(node, raw)
                if big is None:
                    return False
                flat_range = _flatten_range(big.range, raw)
                return _match_seq(range_parts, flat_range, raw, binds, hole_spans) \
                    and _match(body, big.body, raw, binds, hole_spans)
            if node.node_kind in ("quant", "group"):
                terms = significant(node)
                if not terms or not isinstance(terms[0], SymbolNode) or _written(terms[0], raw) != op.encode("utf-8"):
                    return False
                commas = [k for k, c in enumerate(terms) if isinstance(c, SymbolNode) and _written(c, raw) == b","]
                if len(commas) != 1:
                    return False
                comma = commas[0]
                after = terms[comma + 1:]
                if len(after) != 1 + len(tail):
                    return False
                flat_range = _flatten_range(terms[1:comma], raw)
                return _match_seq(range_parts, flat_range, raw, binds, hole_spans) \
                    and _match(body, after[0], raw, binds, hole_spans) \
                    and _match_seq(tail, after[1:], raw, binds, hole_spans)
            return False
        case PGroup(parts):
            if not (isinstance(node, CompoundNode) and node.node_kind == "group"):
                return False
            flat = _flatten_group_parts(significant(node), raw)
            return _match_seq(parts, flat, raw, binds, hole_spans)


def _candidates(node: FormulaNode, raw: bytes, table: Table) -> tuple[Rule, ...]:
    if isinstance(node, IdentNode):
        rule = table.leaf_rules.get(node.name) or table.names.get(node.name)
        return (rule,) if rule is not None else ()
    if isinstance(node, SymbolNode):
        written = _written_str(node, raw)
        rule = table.leaf_rules.get(written) or table.names.get(written)
        return (rule,) if rule is not None else ()
    return table.patterns if isinstance(node, CompoundNode) else ()


def _ends_in_numeric_proj(node: FormulaNode) -> bool:
    last = node
    while isinstance(last, CompoundNode) and last.node_kind == "group" and last.children:
        last = last.children[-1]
    return isinstance(last, ProjNode) and last.numeric


def _source_math_wraps(parent: CompoundNode, child: FormulaNode, index: int) -> bool:
    """Whether `source_math` already wraps `child` in parentheses at this position."""
    if index != 0 or not isinstance(child, CompoundNode):
        return False
    kind = parent.node_kind
    if kind == "pow":
        return child.node_kind in ("app", "postfixScript", "pow") or _ends_in_numeric_proj(child)
    if kind == "postfixScript":
        return child.node_kind in ("postfixScript", "pow")
    if kind == "image":
        return child.node_kind == "app"
    return False


def _set_apart(template: str, hole: Hole) -> bool:
    """Whether `template` already groups `hole`: between parentheses, set braces, commas or semicolons, in a script
    (`^{…}`, `_{…}`, or one without braces), or on a side of a fraction."""
    before = template[:hole.start].rstrip()
    after = template[hole.stop:].lstrip().removeprefix(r"\right").lstrip()
    return hole.bare \
        or (before.endswith(("(", r"\{", ",", ";")) and after.startswith((")", r"\}", ",", ";"))) \
        or (before.endswith(("^{", "_{", r"\frac{", "}{")) and after.startswith(("}", ",", ";"))) \
        or (before.endswith((",", ";")) and after.startswith("}"))


def _unwrap_groups(node: FormulaNode, raw: bytes) -> FormulaNode:
    """Strip grouping parentheses (`only_groups`) that hold a single non-comment term."""
    while only_groups(node, raw):
        inner = written_terms(node)[1:-1]
        if len(inner) != 1 or isinstance(inner[0], CommentNode):
            break
        node = inner[0]
    return node


@dataclass(frozen=True)
class _Print:
    """A term as the table prints it in its place: the replacements in it, the level at each of its ends, whether a
    row prints all of it, and, when the term only groups another in parentheses, that other and its print."""
    found: Mapping[ByteSpan, Replacement]
    ends: Ends
    matched: bool = False
    inside: tuple[FormulaNode, _Print] | None = None


def table_replacements(tree: FormulaNode, raw: bytes, table: Table, *, solidus: bool = False) \
        -> Mapping[ByteSpan, Replacement]:
    """The largest disjoint subtrees of `tree` that a rule of `table` matches, each with its TeX. A hole is typeset
    from its own subtree, with the table applied inside it. What a rule prints, and what a hole holds, takes
    parentheses where it is looser than its place asks (`levels`). `solidus` is `formula_tex`'s."""
    return {} if table.source_faithful else _printed(tree, raw, table, solidus=solidus, in_words=True).found


def _printed(tree: FormulaNode, raw: bytes, table: Table, *, solidus: bool = False, in_words: bool) -> _Print:
    """A whole formula as `formula_tex` sets it: by itself, with the parentheses that the typesetter adds. Its logic may
    print `in_words`, or it keeps its signs wherever it stands."""
    return _print(tree, raw, table, ALONE, added_brackets(tree, raw, solidus=solidus), solidus=solidus,
                  in_words=in_words)


def _matching_rule(node: FormulaNode, raw: bytes, table: Table) -> tuple[Rule, Mapping[str, FormulaNode]] | None:
    """The rule that prints `node`, with what its holes hold."""
    for rule in _candidates(node, raw, table):
        binds: dict[str, FormulaNode] = {}
        hole_spans: set[ByteSpan] = set()
        if _match(rule.pattern, node, raw, binds, hole_spans) \
                and not _has_unmatched_annotation(node, rule.pattern, frozenset(hole_spans), raw):
            return rule, binds
    return None


def _place(node: CompoundNode, terms: Sequence[FormulaNode], index: int, outer: Place, raw: bytes,
           solidus: bool) -> Place:
    """The place of `terms[index]`, a term of `node`, which stands in `outer`."""
    if _source_math_wraps(node, terms[index], index):
        return ALONE
    operator = big_operator(node, raw) if node.node_kind == "bigOperator" else None
    return written_place(node, terms, index, outer, raw, solidus=solidus,
                         ended=operator is not None and integral_range(operator, raw) is not None)


def _print(node: FormulaNode, raw: bytes, table: Table, outer: Place, bracketed: frozenset[ByteSpan], *,
           solidus: bool, in_words: bool) -> _Print:
    """`node` as the table prints it in the place `outer`, where what a row prints takes brackets if it is looser.
    The typesetter sets a term of `bracketed` in brackets of its own, unless a row prints it."""
    if (match := _matching_rule(node, raw, table)) is not None:
        rule, binds = match
        tex, ends = set_in(outer, *_fill(rule, binds, raw, table, in_words=in_words))
        beside = _comments_beside(node, binds.values(), raw)
        return _Print({node.span: Replacement(beside + tex, rule.key)}, ends, matched=True)
    if not isinstance(node, CompoundNode):
        return _Print({}, WHOLE)
    added = node.span in bracketed
    if added:
        outer = ALONE
    terms = written_terms(node)
    if node.node_kind == "app":
        terms = [*terms[:1], *application_arguments(node)]
    if node.node_kind == "group" and len(terms) == 1:
        return _print(terms[0], raw, table, outer, bracketed, solidus=solidus, in_words=in_words)
    places = [_place(node, terms, index, outer, raw, solidus) for index in range(len(terms))]
    prints = [_print(term, raw, table, where, bracketed, solidus=solidus, in_words=in_words)
              for term, where in zip(terms, places)]
    found = {span: replacement for held in prints for span, replacement in held.found.items()}
    grouped = only_groups(node, raw) and len(terms) == 3 and not isinstance(terms[1], CommentNode)
    return _Print(found, WHOLE if added else written_ends(node, places, [held.ends for held in prints]),
                  inside=(terms[1], prints[1]) if grouped else None)


def _comments_beside(node: FormulaNode, held: Collection[FormulaNode], raw: bytes) -> str:
    """The comments of `node` that stand in none of the terms that its rule's holes have `held`. No rule has a place for
    them, so they go before what it prints: an exponent after the term stays with the term."""
    return "".join(leaf_tex(leaf, raw, script=False) + " " for leaf in formula_leaves(node) if isinstance(leaf, CommentNode)
                   and not any(term.span.start <= leaf.span.start < term.span.stop for term in held))


def _fill(rule: Rule, binds: Mapping[str, FormulaNode], raw: bytes, table: Table, *,
          in_words: bool) -> tuple[str, Ends]:
    """`rule`'s template with each hole's term set in it, and the ends of the whole."""
    template = rule.template
    pieces: list[str] = []
    stand: dict[int, Ends] = {}
    at = 0
    for hole in template.holes:
        value = binds[hole.key]
        tex, stand[hole.start] = _in_hole(hole, template.tex, value, raw, table, in_words=in_words)
        if in_words and hole.listed and not LOGIC_ON_THE_LINE.isdisjoint(on_the_line(tex)):
            # A reader would take the words of a claim, "p, q and r", for more of the terms that commas part there.
            tex, stand[hole.start] = _in_hole(hole, template.tex, value, raw, table, in_words=False)
        pieces += [template.tex[at:hole.start], "{" + tex + "}" if hole.bare else tex]
        at = hole.stop
    return "".join([*pieces, template.tex[at:]]), printed_ends(template, rule.prec, stand)


def _in_hole(hole: Hole, template: str, value: FormulaNode, raw: bytes, table: Table, *,
             in_words: bool) -> tuple[str, Ends]:
    """`value` as it stands in `hole`, and its ends there."""
    if not hole.caret and _set_apart(template, hole):
        value = _unwrap_groups(value, raw)
    held = _printed(value, raw, table, in_words=in_words)
    if hole.caret and held.inside is not None:
        term, inner = held.inside
        while inner.inside is not None:
            term, inner = inner.inside
        # Lean's own parentheses go around a leaf, and around what a row prints whole enough for this place.
        if not isinstance(term, CompoundNode) or inner.matched and hole.place.holds(inner.ends):
            value, held = term, inner
    return set_in(hole.place, formula_tex(value, raw, held.found, in_words=in_words), held.ends)
