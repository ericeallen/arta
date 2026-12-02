"""Optional traditional notation, selected explicitly with ``--table``.

The default table marks source-faithful rendering: ``source_math`` typesets the written
source instead of applying these semantic notation rules. HTML and print share that policy.
An explicit table maps Lean terms with holes to LaTeX templates, with namespace-specific
entries ahead of global ones. Its remaining terms use the established traditional
identifier, application, operator, and binder conventions, covered by the golden tests.
"""

from __future__ import annotations

import re
try:
    import tomllib
except ModuleNotFoundError:  # Python 3.10
    import tomli as tomllib
from collections.abc import Mapping
from dataclasses import dataclass, field, fields, is_dataclass, replace
from pathlib import Path
from typing import Final

from render.identifiers import GREEK, GREEK_NAMES
from render.lean_terms import (
    TERM_CLASSES,
    Anon,
    App,
    Ascribe,
    Binder,
    Char,
    Coe,
    Delim,
    Do,
    Hole,
    Hom,
    IfThenElse,
    Index,
    Infix,
    Match,
    MatchAlternative,
    Meta,
    ModEq,
    Name,
    NamedArg,
    Num,
    ParseError,
    PatternBinder,
    Postfix,
    Prefix,
    Proj,
    Quant,
    Quotation,
    QuotedName,
    SetBuilder,
    SetLit,
    Str,
    StructInst,
    Term,
    Tuple,
    parse_term,
)
from render.source_math import DEPENDENT_SUM, LOGICAL_OPERATORS, char_tex, number_tex, quoted_name_tex, source_tex
from render.table_check import has_formal_annotations

TRADITIONAL_TABLE: Final = Path(__file__).with_name("notation.toml")
DEFAULT_TABLE: Final[None] = None

# Precedences of the typeset output, loosest first. A child is bracketed when its precedence is
# below what its place needs.
LOW: Final = 0
BINDER: Final = 10
IFF: Final = 20
IMPLIES: Final = 25
OR: Final = 30
AND: Final = 35
NOT: Final = 45
RELATION: Final = 50
SUM: Final = 65
BIG: Final = 67
PRODUCT: Final = 70
UNARY: Final = 75
POWER: Final = 85
APPLICATION: Final = 90
ATOM: Final = 100

PRECEDENCE_NAMES: Final[dict[str, int]] = {
    "low": LOW, "binder": BINDER, "iff": IFF, "implies": IMPLIES, "or": OR, "and": AND,
    "not": NOT, "relation": RELATION, "sum": SUM, "big": BIG, "product": PRODUCT,
    "unary": UNARY, "power": POWER, "application": APPLICATION, "atom": ATOM,
}

RELATIONS: Final[dict[str, str]] = {
    "=": "=", "≠": r"\neq", "<": "<", ">": ">", "≤": r"\le", "≥": r"\ge", "∈": r"\in",
    "∉": r"\notin", "⊆": r"\subseteq", "⊂": r"\subset", "⊇": r"\supseteq", "⊃": r"\supset",
    "⊈": r"\nsubseteq", "⊄": r"\nsubset", "⊉": r"\nsupseteq", "⊅": r"\nsupset",
    "≰": r"\nleq", "≱": r"\ngeq", "≮": r"\nless", "≯": r"\ngtr", "≢": r"\mathrel{≢}",
    "∣": r"\mid", "∤": r"\nmid", "≡": r"\equiv", "≈": r"\approx", "∼": r"\sim", "≪": r"\ll",
    "≃": r"\simeq", "≅": r"\cong",
    # Lean's Boolean comparisons, as written: each a different operation from `≠` and `=`.
    "!=": r"\mathrel{!=}", "==": r"\mathrel{==}",
}
# The relation a negation of each relation is written with: `¬ a ∣ b` is `a ∤ b`.
NEGATED: Final[dict[str, str]] = {
    "=": r"\neq", "∈": r"\notin", "∣": r"\nmid", "<": r"\not<", ">": r"\not>", "≤": r"\nleq",
    "≥": r"\ngeq", "⊆": r"\nsubseteq", "≡": r"\not\equiv",
}
# Other binary operators: (LaTeX, output precedence, right-associative).
OPERATORS: Final[dict[str, tuple[str, int, bool]]] = {
    "+": ("+", SUM, False), "-": ("-", SUM, False), "∪": (r"\cup", SUM, False),
    "∩": (r"\cap", PRODUCT, False), "\\": (r"\setminus", PRODUCT, False),
    "%": (r"\,\mathrm{mod}\,", PRODUCT, False), "•": (r"\cdot", PRODUCT, True),
    "⋅": (r"\cdot", PRODUCT, False),
    "∘": (r"\circ", APPLICATION - 1, True), "×": (r"\times", PRODUCT, True),
    "×ˢ": (r"\times", PRODUCT, True), "⧸": ("/", PRODUCT, False), "⊗": (r"\otimes", PRODUCT, False),
    "⊕": (r"\oplus", SUM, False), "⊔": (r"\sqcup", SUM, False), "⊓": (r"\sqcap", PRODUCT, False),
    "∆": (r"\mathbin{\triangle}", SUM, False), "::": (r"\mathbin{::}", SUM, True),
    "++": (r"\mathbin{+\!\!+}", SUM, False), "≃ᵢ": (r"\simeq_{\mathrm{iso}}", IMPLIES, False),
    "→+*": (r"\to", IMPLIES, True), "→*": (r"\to", IMPLIES, True), "→+": (r"\to", IMPLIES, True),
    "∧": (LOGICAL_OPERATORS["∧"], AND, True), "∨": (LOGICAL_OPERATORS["∨"], OR, True),
    "↔": (r"\iff", IFF, False),
    # Lean's Boolean conjunction and disjunction, as written; unlike `∧` and `∨`, they group left.
    "&&": (r"\mathbin{\&\&}", AND, False), "||": (r"\mathbin{||}", OR, False),
    "↾": (r"\mathbin{\upharpoonright}", APPLICATION - 1, False),
}
BIG_OPERATORS: Final[dict[str, str]] = {"∫⁻": r"\int^{-}", "∑": r"\sum", "∏": r"\prod", "∑'": r"\sum",
                                        "∏'": r"\prod", "∑ᶠ": r"\sum", "∏ᶠ": r"\prod",
                                        "⋃": r"\bigcup", "⋂": r"\bigcap"}
DELIMITERS: Final[dict[str, tuple[str, str]]] = {
    "‖": (r"\lVert", r"\rVert"), "|": (r"\lvert", r"\rvert"), "⌊": (r"\lfloor", r"\rfloor"),
    "⌈": (r"\lceil", r"\rceil"), "⌊₊": (r"\lfloor", r"\rfloor"), "⌈₊": (r"\lceil", r"\rceil"),
    "⟪": (r"\langle", r"\rangle"), "[": ("[", "]"), "![": ("(", ")"),
}

QUANTIFIER_SYMBOLS: Final[dict[str, str]] = {
    "∀": r"\forall", "∃": r"\exists", "∃!": r"\exists!", "∀ᶠ": r"\forall^{\mathrm{f}}",
    "∃ᶠ": r"\exists^{\mathrm{f}}", "∀ᵐ": r"\forall^{\mathrm{a.e.}}", "Π": r"\Pi",
    "Σ": DEPENDENT_SUM,
}
# Fortress's traditional names, set upright as operators: `\log x`.
TRADITIONAL: Final = frozenset({
    "sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "arcsin", "arccos",
    "arctan", "log", "ln", "exp", "lg", "det", "dim", "ker", "deg", "gcd", "lcm", "max", "min",
    "sup", "inf", "lim", "arg", "hom",
})
_LATEX_OPERATORS: Final = frozenset({
    "sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "arcsin", "arccos",
    "arctan", "log", "ln", "exp", "lg", "det", "dim", "ker", "deg", "gcd", "max", "min", "sup",
    "inf", "lim", "arg", "hom",
})
_SUBSCRIPT_DIGITS: Final = str.maketrans("₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₕₖₗₘₙₚₛₜᵢᵣᵤᵥⱼ",
                                         "0123456789aeoxhklmnpstiruvj")
_SUBSCRIPT_CHARS: Final = frozenset("₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₕₖₗₘₙₚₛₜᵢᵣᵤᵥⱼ")


@dataclass(frozen=True)
class Rendered:
    """Typeset LaTeX and the precedence of its outermost construct. `open_right` says that it
    ends in a binder whose scope runs to its end, so that it must be bracketed where something
    follows it."""
    tex: str
    prec: int
    open_right: bool = False


@dataclass(frozen=True)
class Rule:
    """One entry of the table: a pattern, its template, and the template's precedence."""
    key: str
    pattern: Term
    template: str
    prec: int


@dataclass(frozen=True)
class Table:
    """The entries that apply in one file: names, and patterns most specific first."""
    names: Mapping[str, Rule]
    patterns: tuple[Rule, ...]
    source_faithful: bool = False


# ---------------------------------------------------------------------------------------------
# Loading the table.


def _load_toml(path: Path) -> dict[str, object]:
    with path.open("rb") as handle:
        return tomllib.load(handle)


def _size(term: object) -> int:
    if isinstance(term, tuple):
        return sum(_size(t) for t in term)
    if is_dataclass(term) and not isinstance(term, type):
        return 1 + sum(_size(getattr(term, f.name)) for f in fields(term))
    return 0


def _default_prec(pattern: Term) -> int:
    if isinstance(pattern, Infix):
        if pattern.op in RELATIONS:
            return RELATION
        if pattern.op in OPERATORS:
            return OPERATORS[pattern.op][1]
        return {"*": PRODUCT, "/": ATOM, "^": POWER, "→": IMPLIES}.get(pattern.op, APPLICATION)
    if isinstance(pattern, Quant):
        return BIG if pattern.kind in BIG_OPERATORS else BINDER
    if isinstance(pattern, Prefix):
        return NOT if pattern.op in ("¬", "!") else UNARY
    return APPLICATION


def _rule(key: str, value: object) -> Rule:
    if isinstance(value, str):
        template, prec_name = value, None
    elif isinstance(value, dict) and isinstance(value.get("tex"), str):
        template = str(value["tex"])
        raw = value.get("prec")
        prec_name = raw if isinstance(raw, str) else None
    else:
        raise ValueError(f"notation entry {key!r}: expected a string or {{ tex = …, prec = … }}")
    if not template.strip():
        raise ValueError(f"notation entry {key!r}: an empty template would drop its written tokens")
    try:
        pattern = parse_term(key, patterns=True)
    except ParseError as error:
        raise ValueError(f"notation entry {key!r} is not a Lean term: {error}") from error
    if prec_name is not None and prec_name not in PRECEDENCE_NAMES:
        raise ValueError(f"notation entry {key!r}: unknown precedence {prec_name!r}")
    if prec_name is not None:
        prec = PRECEDENCE_NAMES[prec_name]
    elif isinstance(pattern, Name):
        prec = ATOM if "#" not in template else APPLICATION
    else:
        prec = _default_prec(pattern)
    return Rule(key, pattern, template, prec)


def _section_rules(section: object, where: str) -> tuple[dict[str, Rule], list[Rule]]:
    names: dict[str, Rule] = {}
    patterns: list[Rule] = []
    if not isinstance(section, dict):
        return names, patterns
    for kind in ("names", "patterns"):
        entries = section.get(kind, {})
        if not isinstance(entries, dict):
            raise ValueError(f"{where}.{kind} must be a table")
        for key, value in entries.items():
            rule = _rule(key, value)
            if kind == "names":
                if not isinstance(rule.pattern, Name):
                    raise ValueError(f"{where}.names: {key!r} is not a name")
                names[key] = rule
            else:
                patterns.append(rule)
    return names, patterns


def load_table(namespace: str | None, path: Path | None = DEFAULT_TABLE) -> Table:
    """The table for a file in `namespace`: its namespace's sections, innermost first, ahead of
    the global entries."""
    if path is None:
        return Table({}, (), source_faithful=True)
    raw = _load_toml(path)
    names, patterns = _section_rules(raw, "notation")
    sections = raw.get("namespace", {})
    if namespace and isinstance(sections, dict):
        parts = namespace.split(".")
        prefixes = [".".join(parts[:k]) for k in range(1, len(parts) + 1)]
        for prefix in prefixes:  # outermost first, so the innermost overrides
            local_names, local_patterns = _section_rules(sections.get(prefix), f"namespace.{prefix}")
            names = {**names, **local_names}
            patterns = local_patterns + patterns
    # Most specific first; among equals, a namespace's before the global table's (stable sort).
    ordered = tuple(sorted(patterns, key=lambda rule: -_size(rule.pattern)))
    return Table(names, ordered)


# ---------------------------------------------------------------------------------------------
# Matching a pattern.


def _match(pattern: object, term: object, binds: dict[str, object]) -> bool:
    if isinstance(pattern, Meta):
        if pattern.name in binds:
            return binds[pattern.name] == term
        binds[pattern.name] = term
        return True
    if isinstance(pattern, str) and pattern.startswith("#") and len(pattern) == 2:
        if not isinstance(term, str):
            return False
        if pattern in binds:
            return binds[pattern] == term
        binds[pattern] = term
        return True
    if isinstance(pattern, tuple):
        return isinstance(term, tuple) and len(pattern) == len(term) and all(
            _match(p, t, binds) for p, t in zip(pattern, term))
    if isinstance(pattern, Binder) and isinstance(term, Binder):
        # A pattern's binder with no bound matches any bound: `fun #x => #1` matches a typed `fun`.
        return _match(pattern.names, term.names, binds) and (
            pattern.bound is None or (pattern.rel == term.rel and _match(pattern.bound, term.bound, binds)
                                     and _match(pattern.modulus, term.modulus, binds)))
    if is_dataclass(pattern) and not isinstance(pattern, type):
        return type(pattern) is type(term) and all(
            _match(getattr(pattern, f.name), getattr(term, f.name), binds) for f in fields(pattern))
    return bool(pattern == term)


def prepare(term: Term) -> Term:
    """`term` as the table and the rules read it: a local name's field, `ψ.IsPrimitive`, as a
    projection, which Lean's lexer reads as one dotted name. Every type ascription and
    coercion remains in the term, including those nested inside a binder or application."""
    if isinstance(term, Name) and "." in term.name:
        head, _, rest = term.name.partition(".")
        if _local_like(head):
            projected: Term = Name(head)
            for part in rest.split("."):
                projected = Proj(projected, part)
            return projected
        return term
    changes = {f.name: _prepare_value(getattr(term, f.name)) for f in fields(term)}
    # Each field keeps its type (`_prepare_value` maps a term to a term, a binder to a binder),
    # which mypy cannot see through a replace over the union of the term classes.
    return replace(term, **changes)  # type: ignore[arg-type]


def _prepare_value(value: object) -> object:
    if isinstance(value, tuple):
        return tuple(_prepare_value(v) for v in value)
    if isinstance(value, Binder):
        bound = prepare(value.bound) if value.bound is not None else None
        modulus = ((value.modulus[0], prepare(value.modulus[1]))
                   if value.modulus is not None else None)
        return Binder(value.names, value.rel, bound, modulus)
    if isinstance(value, PatternBinder):
        return PatternBinder(Tuple(tuple(prepare(item) for item in value.pattern.items)))
    if isinstance(value, MatchAlternative):
        return MatchAlternative(tuple(tuple(prepare(pattern)
            for pattern in group) for group in value.patterns),
            prepare(value.body))
    if isinstance(value, TERM_CLASSES):
        return prepare(value)
    return value


# ---------------------------------------------------------------------------------------------
# Typesetting.


@dataclass
class Typesetter:
    """Typesets terms by `table`, remembering the qualified names it had no entry for."""
    table: Table
    unknown: set[str] = field(default_factory=set)

    def tex(self, term: Term) -> str:
        return self.render(prepare(term)).tex

    def render(self, term: Term) -> Rendered:
        found = self.by_table(term)
        if found is not None:
            return found
        if isinstance(term, Name):
            return self.name(term.name)
        if isinstance(term, Num):
            return Rendered(number_tex(term.text), ATOM)
        if isinstance(term, Str):
            return Rendered(r"\text{“" + _escape_text(term.text) + "”}", ATOM)
        if isinstance(term, Char):
            return Rendered(char_tex(term.text), ATOM)
        if isinstance(term, Hole):
            return Rendered(r"\cdot" if term.text == "·" else r"\_", ATOM)
        if isinstance(term, Meta):
            return Rendered(r"\mathtt{\#" + term.name + "}", ATOM)
        if isinstance(term, (Ascribe, Coe)):
            inner = term.term
            if isinstance(term, Ascribe):
                return Rendered(f"({self.render(inner).tex} : {self.render(term.type).tex})", ATOM)
            symbol = {"↑": r"\uparrow", "⇑": r"\Uparrow", "↥": "↥"}[term.symbol]
            return Rendered("{" + symbol + "}" + self.at(inner, ATOM), APPLICATION)
        if isinstance(term, App):
            return self.application(term)
        if isinstance(term, Proj):
            return self.projection(term)
        if isinstance(term, Index):
            return Rendered(self.at(term.collection, APPLICATION) + "["
                            + self.render(term.index).tex + "]" + term.suffix, ATOM)
        if isinstance(term, Infix):
            return self.infix(term)
        if isinstance(term, Prefix):
            return self.prefix(term)
        if isinstance(term, Postfix):
            return self.postfix(term)
        if isinstance(term, Quant):
            return self.quantifier(term)
        if isinstance(term, Delim):
            inside = ", ".join(self.render(item).tex for item in term.items)
            if term.kind == "‹":
                return Rendered(r"\text{‹}" + inside + r"\text{›}", ATOM)
            left, right = DELIMITERS[term.kind]
            return Rendered(_sized(left, inside, right), ATOM)
        if isinstance(term, SetLit):
            if not term.items:
                return Rendered(r"\varnothing", ATOM)
            return Rendered(_sized(r"\{", ", ".join(self.render(i).tex for i in term.items), r"\}"), ATOM)
        if isinstance(term, SetBuilder):
            binder = self.binder(term.binder)
            separator = r"\mid" if not term.subtype else r"\;/\!/\;"
            return Rendered(_sized(r"\{", f"{binder} {separator} {self.render(term.pred).tex}", r"\}"), ATOM)
        if isinstance(term, Tuple):
            return Rendered(_sized("(", ", ".join(self.render(i).tex for i in term.items), ")"), ATOM)
        if isinstance(term, Anon):
            return Rendered(_sized(r"\langle", ", ".join(self.render(i).tex for i in term.items), r"\rangle"), ATOM)
        if isinstance(term, IfThenElse):
            return Rendered(
                r"\begin{cases} " + self.render(term.then).tex + r" & \text{if } "
                + self.render(term.cond).tex + r", \\ " + self.render(term.else_).tex
                + r" & \text{otherwise} \end{cases}", ATOM)
        if isinstance(term, Match):
            discriminants = ", ".join(self.render(value).tex for value in term.discriminants)
            alternatives = " ".join(
                " ".join(r"\mid " + ", ".join(self.render(pattern).tex for pattern in group)
                         for group in alternative.patterns)
                + r" \mathrel{\text{=>}} " + self.render(alternative.body).tex
                for alternative in term.alternatives)
            if term.head == "fun₀":
                return Rendered(r"\mathrm{fun}_{0}\ " + alternatives, BINDER)
            return Rendered(r"\mathrm{match}\ " + discriminants + r"\ \mathrm{with}\ "
                            + alternatives, BINDER)
        if isinstance(term, Hom):
            ring, source, target = (self.render(t).tex for t in (term.ring, term.source, term.target))
            if term.kind == "→ₗ":
                return Rendered(rf"\mathcal{{L}}_{{{ring}}}({source}, {target})", ATOM)
            if term.kind == "→ₐ":
                return Rendered(rf"\operatorname{{Hom}}_{{{ring}\text{{-alg}}}}({source}, {target})", ATOM)
            return Rendered(rf"{self.at(term.source, PRODUCT)} \simeq_{{{ring}}} {self.at(term.target, PRODUCT)}",
                            RELATION)
        if isinstance(term, NamedArg):
            return Rendered(f"{self.name(term.name).tex} := {self.render(term.value).tex}", LOW)
        if isinstance(term, ModEq):
            return Rendered(f"{self.render(term.lhs).tex} {RELATIONS[term.relation]} {self.render(term.rhs).tex} "
                            f"\\pmod{{{self.render(term.modulus).tex}}}", RELATION)
        if isinstance(term, QuotedName):
            return Rendered(quoted_name_tex(term.text), ATOM)
        if isinstance(term, StructInst):
            inside = ", ".join(f"{self.name(name).tex} := {self.render(value).tex}"
                               for name, value in term.fields)
            if term.base is not None:
                inside = self.render(term.base).tex + r"\ \mathrm{with}\ " + inside
            return Rendered(_sized(r"\{", inside, r"\}"), ATOM)
        if isinstance(term, Do):
            return Rendered(r"\mathrm{do}\ " + source_tex(term.text), BINDER)
        if isinstance(term, Quotation):
            return Rendered(r"\langle\!\langle " + source_tex(term.text) + r" \rangle\!\rangle", ATOM)
        raise TypeError(f"not a term: {term!r}")

    def at(self, term: Term, need: int) -> str:
        """`term` typeset where its place needs precedence `need`, bracketed if it is looser."""
        rendered = self.render(term)
        if rendered.prec < need or rendered.open_right:
            return _bracket(rendered.tex)
        return rendered.tex

    def last(self, term: Term, need: int) -> Rendered:
        """`term` as an operator's right operand: a quantifier there needs no brackets, since its
        scope ends where the operator's does, but then nothing may follow the operator's result
        unbracketed, which `open_right` records. Function expressions retain their brackets."""
        rendered = self.render(term)
        if rendered.prec == BINDER or (rendered.open_right and rendered.prec >= need):
            if isinstance(term, Quant) and term.kind == "fun":
                return Rendered(_bracket(rendered.tex), ATOM)
            return Rendered(rendered.tex, rendered.prec, True)
        return Rendered(_bracket(rendered.tex) if rendered.prec < need else rendered.tex, ATOM)

    # -- the table

    def by_table(self, term: Term) -> Rendered | None:
        if has_formal_annotations(term):
            return None
        if isinstance(term, Name) and term.name in self.table.names:
            rule = self.table.names[term.name]
            return Rendered(rule.template, rule.prec)
        for rule in self.table.patterns:
            binds: dict[str, object] = {}
            if _match(rule.pattern, term, binds):
                return Rendered(self.fill(rule.template, binds), rule.prec)
            # A pattern for `f #1` also applies to `f a b`, the remaining arguments applied after.
            if isinstance(rule.pattern, App) and isinstance(term, App) \
                    and len(term.args) > len(rule.pattern.args):
                head = App(term.fn, term.args[:len(rule.pattern.args)])
                binds = {}
                if _match(rule.pattern, head, binds):
                    filled = Rendered(self.fill(rule.template, binds), rule.prec)
                    return self.apply(filled, term.args[len(rule.pattern.args):])
        return None

    def fill(self, template: str, binds: dict[str, object]) -> str:
        def substitute(match: re.Match[str]) -> str:
            base, key = match.group(1), match.group(2)
            value = binds.get(key if key.isdigit() else "#" + key)
            if value is None:
                return match.group(0)
            if isinstance(value, str):
                return self.name(value).tex
            assert not isinstance(value, (tuple, Binder, PatternBinder))
            return self.at(value, APPLICATION) if base else self.render(value).tex  # type: ignore[arg-type]
        return re.sub(r"#(\^?)([0-9a-z])", substitute, template)

    # -- names

    def name(self, name: str) -> Rendered:
        if name in self.table.names:
            rule = self.table.names[name]
            return Rendered(rule.template, rule.prec)
        if "." in name:
            head, _, rest = name.partition(".")
            # A local name's field, `ψ.IsPrimitive`: the field of a value, not a namespace.
            if _local_like(head):
                return self.projection(Proj(Name(head), rest))
            last = name.rsplit(".", 1)[1]
            if head in ("Real", "Complex", "Nat", "Int", "Rat") and last in TRADITIONAL:
                return self.name(last)
            if not self.table.source_faithful:
                self.unknown.add(name)
            return Rendered(r"\mathtt{" + _escape_tt(name) + "}", ATOM)
        return Rendered(identifier(name), ATOM)

    # -- application

    def application(self, term: App) -> Rendered:
        head = term.fn
        if isinstance(head, Name) and head.name not in self.table.names:
            last = head.name.rsplit(".", 1)[-1]
            plain = head.name if "." not in head.name else (
                last if head.name.split(".")[0] in ("Real", "Complex", "Nat", "Int") else "")
            if plain in TRADITIONAL and len(term.args) == 1:
                op = identifier(plain)
                arg = self.render(term.args[0])
                if arg.prec >= ATOM and not arg.tex.startswith(("\\left", "(")):
                    return Rendered(f"{op} {arg.tex}", APPLICATION - 1)
                return Rendered(f"{op}{_bracket(arg.tex)}", APPLICATION)
        return self.apply(self.render(head), term.args)

    def apply(self, head: Rendered, args: tuple[Term, ...]) -> Rendered:
        fn = head.tex if head.prec >= APPLICATION else _bracket(head.tex)
        inner = ", ".join(self.render(arg).tex for arg in args)
        return Rendered(fn + _sized("(", inner, ")"), APPLICATION)

    def projection(self, term: Proj) -> Rendered:
        return Rendered(self.at(term.term, APPLICATION) + r".\mathtt{" + _escape_tt(term.field) + "}",
                        APPLICATION)

    # -- operators

    def infix(self, term: Infix) -> Rendered:
        op = term.op
        if op in RELATIONS:
            rhs = self.last(term.rhs, RELATION + 1)
            # A chain, `a = b ≤ c`, which Lean's notation reads `(a = b) ≤ c`, is set as a text
            # sets it, each relation between its neighbours.
            chained = isinstance(term.lhs, Infix) and term.lhs.op in RELATIONS
            lhs = self.render(term.lhs).tex if chained else self.at(term.lhs, RELATION + 1)
            return Rendered(f"{lhs} {RELATIONS[op]} {rhs.tex}", RELATION, rhs.open_right)
        if op == "→":
            arrow = r"\implies" if _is_proposition(term.lhs) or _is_proposition(term.rhs) else r"\to"
            rhs = self.last(term.rhs, IMPLIES)
            return Rendered(f"{self.at(term.lhs, IMPLIES + 1)} {arrow} {rhs.tex}", IMPLIES,
                            rhs.open_right)
        if op == "*":
            return self.product(term)
        if op == "/":
            return Rendered(r"\frac{" + self.render(term.lhs).tex + "}{" + self.render(term.rhs).tex + "}",
                            ATOM)
        if op == "^":
            return self.power(term.lhs, self.render(term.rhs).tex)
        if op == "|_":
            return Rendered(self.at(term.lhs, POWER + 1) + r"\vert_{" +
                            self.render(term.rhs).tex + "}", POWER)
        if op in ("''", "⁻¹'"):
            fn = self.at(term.lhs, APPLICATION)
            fn = fn + "^{-1}" if op == "⁻¹'" else fn
            return Rendered(fn + _sized("(", self.render(term.rhs).tex, ")"), APPLICATION)
        if op == "..":
            return Rendered(f"{self.render(term.lhs).tex} .. {self.render(term.rhs).tex}", RELATION)
        if op in OPERATORS:
            tex, prec, right = OPERATORS[op]
            lhs = self.at(term.lhs, prec if not right else prec + 1)
            last = self.last(term.rhs, prec + 1 if not right else prec)
            return Rendered(f"{lhs} {tex} {last.tex}", prec, last.open_right)
        return Rendered(f"{self.at(term.lhs, ATOM)} \\mathbin{{\\mathtt{{{_escape_tt(op)}}}}} "
                        f"{self.at(term.rhs, ATOM)}", RELATION)

    def product(self, term: Infix) -> Rendered:
        """Multiplication as juxtaposition, Fortress's: `4 * x * (1 - x)` is 4x(1 − x). A factor
        that begins with a digit, or a sign, takes a centred dot instead."""
        lhs = self.at(term.lhs, PRODUCT)
        right = self.render(term.rhs)
        big = right.tex.startswith(tuple(BIG_OPERATORS.values()))
        rhs = right.tex if right.prec > PRODUCT or (big and right.prec >= BIG) else _bracket(right.tex)
        if rhs[:1].isdigit() or rhs.startswith("-") or rhs.startswith(r"\frac"):
            return Rendered(f"{lhs} \\cdot {rhs}", PRODUCT)
        wordy = big or re.search(r"\\(mathrm|mathit|mathtt|operatorname)\{[^{}]*\}$", lhs) is not None
        return Rendered(f"{lhs} {rhs}" if not wordy else f"{lhs} \\, {rhs}", PRODUCT)

    def power(self, base: Term, exponent: str) -> Rendered:
        rendered = self.render(base)
        if isinstance(base, Proj) and base.field.isdigit():  # bc.1² would read as one number
            return Rendered(f"{_bracket(rendered.tex)}^{{{exponent}}}", POWER)
        tex = rendered.tex if rendered.prec >= APPLICATION and not rendered.tex.endswith("^{-1}") \
            and "^" not in rendered.tex.rsplit("}", 1)[-1] else _bracket(rendered.tex)
        if rendered.tex.startswith((r"\frac", r"\sqrt")):
            tex = _bracket(rendered.tex)
        return Rendered(f"{tex}^{{{exponent}}}", POWER)

    def prefix(self, term: Prefix) -> Rendered:
        if term.op == "¬":
            inner = term.arg
            if isinstance(inner, Infix) and inner.op in NEGATED:
                return Rendered(f"{self.at(inner.lhs, RELATION + 1)} {NEGATED[inner.op]} "
                                f"{self.at(inner.rhs, RELATION + 1)}", RELATION)
            return Rendered(r"\neg " + self.at(inner, NOT), NOT)
        if term.op == "!":  # Lean's Boolean negation, as written: `¬` is a proposition's
            return Rendered(r"\mathord{!}" + self.at(term.arg, NOT), NOT)
        # `-ab` is `-(ab)` by convention; a sum is bracketed.
        return Rendered("-" + self.at(term.arg, PRODUCT), UNARY)

    def postfix(self, term: Postfix) -> Rendered:
        exponent = {"⁻¹": "-1", "ˣ": r"\times", "ᶜ": r"\mathsf{c}", "∗": "*", "⟂": r"\perp",
                    "ᗮ": r"\perp", "ᵗ": "t", "ʹ": r"\prime", "⁰": "0", "†": r"\dagger"}.get(term.op)
        if exponent is not None:
            return self.power(term.arg, exponent)
        if term.op == "[X]":  # the polynomial ring R[X]
            return Rendered(self.at(term.arg, ATOM) + "[X]", APPLICATION)
        return Rendered(self.at(term.arg, ATOM) + term.op, APPLICATION)

    # -- binders

    def binder(self, binder: Binder | PatternBinder) -> str:
        if isinstance(binder, PatternBinder):
            return self.render(binder.pattern).tex
        names = ", ".join(self.name(n).tex for n in binder.names)
        if binder.bound is None:
            return names
        if not binder.names:  # a filter quantifier's filter, an almost-everywhere's measure
            return rf"\text{{{'in' if binder.rel == 'in' else 'for'} }} {self.render(binder.bound).tex}"
        rel = r"\in" if binder.rel in (":", "in") else RELATIONS.get(binder.rel or "", binder.rel or "")
        if binder.rel in (":", "∈") and len(binder.names) == 1:
            # Through the table, so that `x ∈ Finset.univ \ s` can read `x ∉ s`.
            found = self.by_table(Infix("∈", Name(binder.names[0]), binder.bound))
            if found is not None:
                return found.tex
        modulus = (f" \\pmod{{{self.render(binder.modulus[1]).tex}}}"
                   if binder.modulus is not None else "")
        return f"{names} {rel} {self.at(binder.bound, RELATION + 1)}{modulus}"

    def quantifier(self, term: Quant) -> Rendered:
        if term.kind == "fun":
            if any(isinstance(b, Binder) and b.bound is not None for b in term.binders):
                typed = []
                for binder in term.binders:
                    if isinstance(binder, PatternBinder):
                        typed.append(self.render(binder.pattern).tex)
                    else:
                        names = r"\ ".join(self.name(name).tex for name in binder.names)
                        typed.append(names if binder.bound is None else
                                     f"({names} : {self.render(binder.bound).tex})")
                return Rendered(r"\mathrm{fun}\ " + r"\ ".join(typed) + r" \mapsto "
                                + self.render(term.body).tex, BINDER, True)
            if any(isinstance(b, PatternBinder) for b in term.binders):
                binders = r"\ ".join(self.render(b.pattern).tex if isinstance(b, PatternBinder)
                                     else r"\ ".join(self.name(n).tex for n in b.names)
                                     for b in term.binders)
                return Rendered(r"\mathrm{fun}\ " + binders + r" \mapsto "
                                + self.render(term.body).tex, BINDER, True)
            ordinary = tuple(b for b in term.binders if isinstance(b, Binder))
            names = ", ".join(", ".join(self.name(n).tex for n in b.names) for b in ordinary)
            if len(ordinary) > 1 or (ordinary and len(ordinary[0].names) > 1):
                names = f"({names})"
            return Rendered(f"{names} \\mapsto {self.render(term.body).tex}", BINDER, True)
        binders = r",\ ".join(self.binder(b) for b in term.binders)
        if term.kind in QUANTIFIER_SYMBOLS:
            symbol = QUANTIFIER_SYMBOLS[term.kind]
            return Rendered(f"{symbol} {binders},\\ {self.render(term.body).tex}", BINDER, True)
        if term.kind == "∫":
            return self.integral(term)
        symbol = BIG_OPERATORS[term.kind]
        below = binders if binders else ""
        body = self.render(term.body)
        body_tex = body.tex if body.prec >= PRODUCT else _bracket(body.tex)
        return Rendered(f"{symbol}_{{{below}}} {body_tex}", BIG)

    def integral(self, term: Quant) -> Rendered:
        binder = term.binders[0]
        assert isinstance(binder, Binder), "an integral binds a name, not a tuple pattern"
        variable = ", ".join(self.name(n).tex for n in binder.names)
        limits = ""
        if binder.rel == "in" and isinstance(binder.bound, Infix) and binder.bound.op == "..":
            limits = f"_{{{self.render(binder.bound.lhs).tex}}}^{{{self.render(binder.bound.rhs).tex}}}"
        elif binder.bound is not None:
            limits = f"_{{{self.render(binder.bound).tex}}}"
        body = self.at(term.body, PRODUCT)
        measure = rf"\, d{self.at(term.extra, ATOM)}" if term.extra is not None else rf"\, d{variable}"
        return Rendered(rf"\int{limits} {body} {measure}", BIG)


# ---------------------------------------------------------------------------------------------
# Names, Fortress's rules.


def _local_like(head: str) -> bool:
    """A dotted name's first part names a value, not a namespace: a single letter, a Greek letter,
    or a lowercase name (`ψ.IsPrimitive`, `hp.1`, `S.above_six`)."""
    stripped = head.rstrip("'").translate(_SUBSCRIPT_DIGITS)
    return bool(head) and (len(stripped) == 1 or head[0] in GREEK or head[0].islower())


def identifier(name: str) -> str:
    """A name typeset by Fortress's rules (Fortify, `fortress-render-identifier`)."""
    primes = len(name) - len(name.rstrip("'"))
    base = name.rstrip("'")
    subscript = ""
    if base and base[-1] in _SUBSCRIPT_CHARS:
        cut = len(base)
        while cut > 1 and base[cut - 1] in _SUBSCRIPT_CHARS:
            cut -= 1
        base, subscript = base[:cut], base[cut:].translate(_SUBSCRIPT_DIGITS)
    elif "_" in base.strip("_"):
        head, _, tail = base.partition("_")
        if head and tail and "_" not in tail:
            base = head
            # Digits are a subscript; a word under a single letter is a roman one (`k_max`).
            subscript = tail if tail.isdigit() or len(tail) == 1 else r"\mathrm{" + tail + "}"
    elif len(base) > 1 and base.rstrip("0123456789") and base[-1].isdigit() \
            and len(base.rstrip("0123456789")) == 1:
        stem = base.rstrip("0123456789")
        base, subscript = stem, base[len(stem):]
    tex = _identifier_core(base)
    if subscript:
        tex += f"_{{{subscript if subscript.isascii() else _identifier_core(subscript)}}}"
    return tex + "'" * primes


def _identifier_core(name: str) -> str:
    if name == "_":
        return r"\_"
    if name in GREEK:
        return "\\" + GREEK[name]
    if name in GREEK_NAMES:
        return "\\" + ("varepsilon" if name == "epsilon" else "lambda" if name == "lambda" else name)
    if name in TRADITIONAL:
        return "\\" + name if name in _LATEX_OPERATORS else r"\operatorname{" + name + "}"
    if len(name) == 1:
        return name
    escaped = name.replace("_", r"\_")
    if name[0].isupper():
        return r"\mathrm{" + escaped + "}"
    return r"\mathit{" + escaped + "}"


def _is_proposition(term: Term) -> bool:
    if isinstance(term, Infix):
        return term.op in RELATIONS or term.op in ("∧", "∨", "↔", "→")
    if isinstance(term, Prefix):
        return term.op == "¬"
    if isinstance(term, Quant):
        return term.kind in QUANTIFIER_SYMBOLS
    if isinstance(term, ModEq):
        return True
    return isinstance(term, Name) and term.name in ("True", "False")


def _tall(tex: str) -> bool:
    return any(s in tex for s in (r"\sum", r"\prod", r"\frac", r"\int", r"\left", r"\big"))


def _sized(left: str, inner: str, right: str) -> str:
    """Fortify's sizing: brackets around a fraction or a big operator grow with it."""
    if _tall(inner):
        return rf"\left{left} {inner} \right{right}"
    # A control word must not run into the letter after it: `\lVert v`, not `\lVertv`.
    space = " " if left[-1:].isalpha() else ""
    return f"{left}{space}{inner}{space if right.startswith(chr(92)) else ''}{right}"


def _bracket(tex: str) -> str:
    return _sized("(", tex, ")")


def _escape_tt(text: str) -> str:
    return "".join("\\" + c if c in "_#$%&{}" else c for c in text)


def _escape_text(text: str) -> str:
    return "".join("\\" + c if c in "_#$%&{}" else c for c in text)
