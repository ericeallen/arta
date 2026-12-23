"""ArtaReader 2's surface categories, shared by publication and the unsaved-buffer preview.

This reader classifies written ranges as prose or mathematics; it never lowers a statement.
Lean's node kinds supply exact classifications when available. The preview recognizes the
same productions, and learns vocabulary from phrase attributes and defining left sides.
No mathematical nouns or operation labels are built into the renderer.
"""
from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Final

from render.lean_terms import ParseError, Term, parse_term
from render.proof_text import UnsupportedStatement, check_statement_assigns
from render.sentences import Formula, Words, _depths
from render.source_comments import without_comments
from render.token_check import SourceReplacement

Part = Formula | Words
Span = tuple[int, int]
_IDENT: Final = r"(?:«[^»]+»|[^\W\d][\w'.]*)"
_WORD_FORM: Final = re.compile(
    r"\b(?:[Ff]or (?:all|every|each)|[Tt]here (?:exists|exist|is|are)(?: a unique)?"
    r"|such that|the list|[Tt]he desired result(?: holds(?: for(?: all smaller values of)?)?)?)\b")
_CONDITIONAL: Final = re.compile(r"\b([Ii]f)\b(?=[\s\S]*?,\s*then\b)|(?<=,)\s*then\b")
_SEPARATORS: Final = re.compile(r"\band\b|[,;]")
# The clause citing a statement's junk-value conventions, `Then, under total real division, q`:
# the convention names are words, checked like the rest of the statement (ArtaReader.Preamble).
_CONVENTION_CLAUSE: Final = re.compile(
    r"(?:\bThen,\s*under|^\s*Under)\b(?:[^\W\d_]|\s|[-'])*(?=,)", re.M)
_FORM_WORDS: Final = re.compile(
    r"\b(?:Throughout|[Ll]et|[Ss]uppose(?: that)?|Then|Define|The|"
    r"to be the unique|form the smallest set|together with|such that|written|"
    r"[Ff]or (?:all|every|each)|for|"
    r"iff|if and only if)\b")
_DEFINING_LEFT: Final = re.compile(
    r"^[ \t]*(\S[^\n]*?)\s+(?:iff|if and only if|form the smallest set)\b", re.M)
# Lean's binders that end at a comma, `∀ x : T, p` or `∑ k ∈ S, f k`.
_COMMA_BINDERS: Final = frozenset("∀∃∑∏⋃⋂⨆⨅Σ")


# A program's `let`, `let x ← e` or `let x : τ := e` in a `do` block, is the formula's, not the
# grammar's `let` of `Throughout, let x ∈ S`.
_PROGRAM_LET: Final = r"\blet(?=\s+[^\s,←:=]+(?:\s*:[^\n←=]*)?\s*(?:←|:=))"

_BINDER_NAME: Final = r"(?!and\b)[^\W\d][\w']*"
_BINDER_REL: Final = r"[∈∉⊆⊂⊇⊃⊈⊄⊉⊅<>≤≥≠≰≱≮≯∣∤≡≢]"
_BE_AND_STOP: Final = re.compile(
    r"\band\s+(?:"
    r"(?:[Ll]et|[Ss]uppose)\b"
    rf"|(?:(?:every|each|all)\s+)?{_BINDER_NAME}(?:\s*,\s*{_BINDER_NAME})*\s*(?::|{_BINDER_REL})"
    rf"|{_BINDER_NAME}\s+be\s+(?:a|an)\b"
    r")"
)
_BE_CLAUSE: Final = re.compile(r"\bbe\s+((?:a|an)\s+[^,;]+?)(?=\s*(?:[,;]|\bsuch\s+that\b|\Z))")
_BE_SINGLE_LINE: Final = re.compile(
    r"\bbe\s+((?:a|an)\s+[^,;\n]+?)"
    rf"(?=\s*(?:[,;\n]|\bsuch\s+that\b|{_BE_AND_STOP.pattern}|\Z))"
)
_STANDING_PLURAL_BE: Final = re.compile(r"\bbe\s+(?!(?:a|an)\b|ℝ\s+or\s+ℂ\b|the\s+unique\b)")


def _check_supported_form(source: str, code: str, line: int) -> None:
    """Refuse statement and standing surface shapes scripts/render cannot classify with certainty."""
    is_standing = bool(re.match(r"^\s*Throughout,\s+", code))
    if is_standing:
        check_statement_assigns(source, line, standing=True)
    unquoted = re.sub(
        r'"(?:\\.|[^"\\])*"',
        lambda m: "".join("\n" if c == "\n" else " " for c in m[0]),
        without_comments(source),
    )
    quote_pos = unquoted.find("«")
    if quote_pos >= 0:
        raise UnsupportedStatement(
            line + source.count("\n", 0, quote_pos),
            "quoted identifier `«…»` in statement or standing preamble is not supported by scripts/render",
        )
    if re.match(r"\s*Throughout,\s*we\s+(?:think\s+of|apply)\b", code):
        return
    pos = 0
    while True:
        match = _BE_CLAUSE.search(code, pos)
        if match is None:
            break
        tail = match.group(1)
        tail_start = match.start(1)
        nl_offset = tail.find("\n")
        if nl_offset >= 0:
            after_nl = tail_start + nl_offset + 1
            raise UnsupportedStatement(
                line + source.count("\n", 0, after_nl),
                "multiline `be a/an` binder clause is not supported by scripts/render",
            )
        and_match = re.search(r"\band\b", tail)
        if and_match is not None:
            and_pos = tail_start + and_match.start()
            if _BE_AND_STOP.match(code, and_pos) is None:
                raise UnsupportedStatement(
                    line + source.count("\n", 0, and_pos),
                    "ambiguous `and` in `be a/an` binder clause is not supported by scripts/render",
                )
            pos = tail_start + and_match.end()
        else:
            pos = match.end()
    if is_standing:
        plural = _STANDING_PLURAL_BE.search(code)
        if plural is not None:
            raise UnsupportedStatement(
                line + source.count("\n", 0, plural.start()),
                "article-free plural `be` binder in standing preamble is not supported by scripts/render",
            )


def surface_code(source: str) -> str:
    """Grammar words cannot occur inside comments, strings, quoted or qualified names, name
    literals (`` `this ``), leading-dot names (`.suppose`, a constructor of the expected type),
    or quoted sentences (`⟪Suppose p⟫`, a value whose words are the quotation's)."""
    code = without_comments(source)
    return re.sub(r'"(?:\\.|[^"\\])*"|«[^»]*»|⟪[^⟪⟫]*⟫|`+[^\W\d][\w\'.]*'
                  r"|\b\w+(?:\.\w+)+\b|(?<![\w'.)\]}⟩])\.[^\W\d][\w']*|" + _PROGRAM_LET,
                  lambda m: "".join("\n" if c == "\n" else " " for c in m[0]), code)


_TERM_OPENING: Final = "{[⟨⟪⦃"
_TERM_CLOSING: Final = "}]⟩⟫⦄"


def _outside_term_brackets(code: str, spans: list[Span]) -> list[Span]:
    """The spans outside a term's own brackets: a comma inside `{ x := a, y := b }`, `[a, b]` or
    `⟨a, b⟩` separates no part of the sentence. A parenthesis may hold a word formula, `(for all
    n, if p, then q)`, whose commas are its grammar."""
    depth = 0
    depths: list[int] = []
    for c in code:
        if c in _TERM_CLOSING:
            depth = max(0, depth - 1)
        depths.append(depth)
        if c in _TERM_OPENING:
            depth += 1
    return [(a, b) for a, b in spans if a < len(depths) and depths[a] == 0]


def _in_formula_group(code: str, depths: list[int], index: int) -> bool:
    """Whether `index` lies in a bracketed group that holds no word formula: the comma of
    `(∑ k, a k)` or `f (x, y)` is the formula's, but that of `(for all n, if p, then q)` is its
    grammar."""
    depth = depths[index]
    if depth == 0:
        return False
    start = index
    while start > 0 and depths[start - 1] >= depth:
        start -= 1
    end = index
    while end + 1 < len(depths) and depths[end + 1] >= depth:
        end += 1
    group = code[start:end + 1]
    return not (_WORD_FORM.search(group) or _CONDITIONAL.search(group))


def _parts(source: str, words: list[Span]) -> tuple[Part, ...]:
    """Partition every character, including whitespace, without normalizing the source."""
    merged: list[Span] = []
    for start, end in sorted(words):
        if start >= end:
            continue
        if merged and start <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(end, merged[-1][1]))
        else:
            merged.append((start, end))
    result: list[Part] = []
    cursor = 0
    for start, end in merged:
        if start > cursor:
            result.append(Formula(source[cursor:start], surface=True))
        result.append(Words(source[start:end]))
        cursor = end
    if cursor < len(source):
        result.append(Formula(source[cursor:], surface=True))
    return tuple(result)


def _word_spans(parts: tuple[Part, ...]) -> list[Span]:
    cursor = 0
    spans: list[Span] = []
    for part in parts:
        text = part.text if isinstance(part, Words) else part.source
        if isinstance(part, Words):
            spans.append((cursor, cursor + len(text)))
        cursor += len(text)
    return spans


def _binder_commas(code: str, start: int, end: int) -> set[int]:
    """The commas in `code[start:end]` that end the binder of a `∀`, `∃`, `∑` or the like in the
    same slot, whether or not the whole slot reads as a term: `) ↔ ∀ u : V, u = ∑ k, a k` follows
    a phrase in brackets, but its commas are the formula's. Each binder owns the next comma at its
    own bracket depth."""
    depths = _depths(code)
    open_binders: dict[int, int] = {}
    owned: set[int] = set()
    for index in range(start, min(end, len(code))):
        char, depth = code[index], depths[index]
        if char in _COMMA_BINDERS:
            open_binders[depth] = open_binders.get(depth, 0) + 1
        elif char == "," and open_binders.get(depth, 0):
            open_binders[depth] -= 1
            owned.add(index)
    return owned


def _formula_commas(source: str, words: list[Span], separators: list[Span],
                    read: Callable[[str], Term]) -> frozenset[int]:
    """Commas inside complete formula slots, including top-level quantifiers and sums.

    The known prose and non-comma separators bound each candidate. A trailing comma still
    belongs to the sentence. Native formula lookup is used when available, with the same
    text-reader fallback as the rendered formulas themselves. A binder's own comma belongs to its
    formula even in a slot that does not read alone.
    """
    boundaries = words + [(start, end) for start, end in separators if source[start:end] != ","]
    code = surface_code(source)
    cursor = 0
    protected: set[int] = set()
    for part in _parts(source, boundaries):
        text = part.text if isinstance(part, Words) else part.source
        if isinstance(part, Formula):
            end = len(text.rstrip())
            if end and text[end - 1] == ",":
                end = len(text[:end - 1].rstrip())
            candidate = text[:end].strip()
            if "," in candidate:
                try:
                    read(candidate)
                except ParseError:
                    pass
                else:
                    protected.update(cursor + index for index, char in enumerate(text[:end])
                                     if char == ",")
            protected |= _binder_commas(code, cursor, cursor + len(text))
        cursor += len(text)
    return frozenset(protected)


def with_label_math(label: str) -> list[Span]:
    """What is mathematics in a `with` clause's free labels, `the additive identity, addition and
    scalar multiplication of V`: an explicit equation's pattern and value, and the carrier. A label
    is otherwise prose, not guessed from a vocabulary."""
    math: list[Span] = []
    for eq in re.finditer(r"(?:^|,|\band\b)\s*(?:the\s+)?[\w -]+?\s+"
                          r"([^,]+?\s*=\s*.*?)(?=,|\band\b|\bof\b|$)", label):
        math.append((eq.start(1), eq.end(1)))
    carrier = re.search(r"\bof\s+(\S+)\s*$", label)
    if carrier:
        math.append((carrier.start(1), carrier.end(1)))
    return sorted(math)


@dataclass
class Surface:
    """Vocabulary for one file, plus exact parsed classifications keyed by source tokens."""
    phrases: list[re.Pattern[str]] = field(default_factory=list)
    parsed: dict[str, tuple[Part, ...]] = field(default_factory=dict)
    parsed_labels: dict[str, tuple[Span, ...]] = field(default_factory=dict)
    # Slashes Lean's parse says are not division, by formula (`LeanFormulas.slashes`).
    slashes: dict[str, frozenset[int]] = field(default_factory=dict)
    names: frozenset[str] = frozenset()

    @classmethod
    def of(cls, source: str) -> Surface:
        found = cls()
        code = without_comments(source)
        names: set[str] = set()
        for binding in re.finditer(r"\b(?:Let|let|for all|for every|for each|for|there exists|there exist)\s+"
                                   r"([\w]+(?:\s*,\s*[\w]+)*)\s*(?::|∈|⊆|be\b)", code):
            names.update(re.findall(r"\w+", binding[1]))
        names.update(m[1] for m in re.finditer(r"\bis (?:a|an) (?:set|function)\s+(\w+)", code))
        found.names = frozenset(names)
        attributes = list(re.finditer(r'\b(phrase|phrase_not)\s+"([^"\n]+)"', code))
        for attr in attributes:
            if attr[1] == "phrase_not":
                raise ValueError("`phrase_not` overrides are not available in this release; the automatic "
                                 "negative of the positive phrase is used, and an author who needs "
                                 "another wording writes `¬ (…)`")
            found.add_phrase(attr[2])
        # A property or an inductive's left side declares its vocabulary, even though
        # Lean initially keeps it as one raw atom (its notation does not exist yet).
        for left in _DEFINING_LEFT.finditer(code):
            pattern = re.sub(r"^The .+? such that ", "", left[1])
            pattern = re.sub(r"\s*\(plural [^)]*\)", "", pattern)
            found.add_phrase(pattern)
        for noun in re.finditer(r"^[ \t]*(?:A|An) (.+?) is (?:a|an) ", code, re.M):
            found.add_phrase("x is a " + noun[1])
        return found

    def add_phrase(self, pattern: str) -> None:
        tokens = pattern.split()
        if len(tokens) < 2:
            return
        self._add_phrase_tokens(tokens)
        verb = tokens[1]
        if verb in ("is", "are"):
            negative = [verb, "not"]
        elif verb.endswith("s"):
            if verb == "has":
                base = "have"
            elif verb == "does":
                base = "do"
            elif verb.endswith(("sses", "shes", "ches", "xes", "zes", "oes")):
                base = verb[:-2]
            elif verb.endswith("ies") and len(verb[:-3]) >= 2:
                base = verb[:-3] + "y"
            else:
                base = verb[:-1]
            negative = ["does", "not", base]
        else:
            negative = ["do", "not", verb]
        # Generated words stay prose even if the file binds their spelling as
        # names. The remaining tokens retain their original argument holes.
        self._add_phrase_tokens(tokens[:1] + negative + tokens[2:],
                                fixed_words=frozenset(range(1, 1 + len(negative))))

    def _add_phrase_tokens(self, tokens: list[str], *, fixed_words: frozenset[int] = frozenset()) -> None:
        # Phrase holes are the subject and pattern variables. Definitions bind those
        # names in their preamble; attribute patterns conventionally use single names.
        pieces: list[str] = []
        for index, token in enumerate(tokens):
            # An article inside the phrase, `p is a polynomial`, is a word even where the file
            # also binds a variable a.
            article = token in ("a", "an") and 0 < index < len(tokens) - 1
            hole = index not in fixed_words and not article and (
                index == 0 or token in self.names or (len(token) == 1 and token.isalpha()))
            pieces.append(r"(?P<h" + str(index) + ">" + _IDENT + r"|\([^\n]*?\))"
                          if hole else re.escape(token))
        # A phrase ends at a word boundary, not before a qualified name component.
        self.phrases.append(re.compile(r"(?<![\w.])" + r"\s+".join(pieces) + r"(?!\w|\.\w)"))

    def formula(self, source: str) -> tuple[Part, ...] | None:
        """Words at any depth of a formula; ordinary formulas keep the existing reader."""
        key = "".join(without_comments(source).split())
        parsed = self.parsed.get(key)
        if parsed is not None:
            # Project whitespace-normalized parsed ranges onto the exact requested text.
            compact = "".join(c for c in source if not c.isspace())
            original = "".join(p.text if isinstance(p, Words) else p.source for p in parsed)
            if compact == "".join(original.split()):
                positions = [i for i, c in enumerate(source) if not c.isspace()]
                words: list[Span] = []
                cursor = 0
                for part in parsed:
                    text = part.text if isinstance(part, Words) else part.source
                    length = len("".join(text.split()))
                    if length and isinstance(part, Words):
                        words.append((positions[cursor], positions[cursor + length - 1] + 1))
                    cursor += length
                return _parts(source, words)
        code = surface_code(source)
        words = [(m.start(), m.end()) for m in _WORD_FORM.finditer(code)]
        words += [(m.start(), m.end()) for m in _CONDITIONAL.finditer(code)]
        if not re.search(r"\b(?:then|else)\b", code):
            words += [(m.start(), m.end()) for m in re.finditer(r"\b[Ii]f\b", code)]
        words += self._phrase_words(code)
        # `with` carries arbitrary operation labels. Only its explicit equations and
        # carrier are math; the labels themselves are not guessed from a vocabulary.
        for clause in re.finditer(r",\s*with\s+(.+?),\s*is\b", code, re.S):
            words.append((clause.start(), clause.end()))
            self._with_math(code, clause, words)
        return _parts(source, words) if words else None

    def _phrase_words(self, code: str) -> list[Span]:
        """The fixed vocabulary of declared phrases, leaving their argument holes as math."""
        words: list[Span] = []
        for phrase in self.phrases:
            for match in phrase.finditer(code):
                cursor = match.start()
                for start, end in sorted(match.span(name) for name in match.groupdict()):
                    words.append((cursor, start))
                    cursor = end
                words.append((cursor, match.end()))
        return words

    @staticmethod
    def _with_math(code: str, clause: re.Match[str], words: list[Span]) -> None:
        """Remove explicit patterns/values and the carrier from a `with` prose range."""
        start, end = words.pop()
        cursor = start
        for left, right in with_label_math(clause[1]):
            words.append((cursor, clause.start(1) + left))
            cursor = clause.start(1) + right
        words.append((cursor, end))

    def labels(self, source: str) -> tuple[Span, ...]:
        """List labels from Lean, or at clause boundaries in the unsaved preview.

        Native spans count non-whitespace characters so that a statement still matches
        when the document reader has trimmed its indentation. An empty native list is
        authoritative too: Lean may have read `(a)` as a term, not a part label.
        """
        written = without_comments(source)
        native = self.parsed_labels.get("".join(written.split()))
        if native is not None:
            positions = [i for i, c in enumerate(written) if not c.isspace()]
            return tuple((positions[a], positions[b - 1] + 1) for a, b in native)
        code = surface_code(source)
        depths = _depths(code)
        named = "form the smallest set" in code or bool(re.search(r"\b(?:A|An) .+? is (?:a|an) ", code))
        label = r"[\w' -]+" if named else r"[a-zA-Z]|[ivxlcdmIVXLCDM]+"
        boundary = re.compile(r"(?:[;,](?:\s*and)?|\bThen|\biff|"
                              r"\bthe following (?:hold|are equivalent):|\bsuch that)\s*$")
        end = len(code)
        labels: list[Span] = []
        list_end = -1
        for match in re.finditer(r"\((?:" + label + r")\)(?=\s)", code):
            prefix = written[:match.start()]
            if depths[match.start()] != 1 or (prefix.strip() and not boundary.search(prefix)):
                continue
            explicit = re.search(r"(?:\biff|\bthe following (?:hold|are equivalent):)\s*$", prefix)
            if not named and not explicit and match.start() >= list_end:
                # As in Lean's labelledConclusion, an ordinary formula takes priority.
                # Try the whole remainder, not each item: `(b) q` can be an application
                # in isolation even when it follows a genuine `(a) p;` list item.
                try:
                    parse_term(written[match.start():end])
                except ParseError:
                    pass
                else:
                    continue
            labels.append((match.start(), match.end()))
            list_end = end
        return tuple(labels)

    def written_slashes(self, source: str) -> tuple[SourceReplacement, ...]:
        """Each slash of `source` that is not Lean's division, set as written, not as a fraction."""
        code = without_comments(source)
        key = "".join(code.split())
        found = self.slashes.get(key)
        if found is None and "/" in key:
            # A part of a formula, a calculation's row `(dim (V / U) : ℤ) =`: its slashes are
            # those of the shortest parsed formula that contains it.
            for whole in sorted((k for k in self.slashes if key in k), key=len)[:1]:
                at = whole.index(key)
                found = frozenset(i - at for i in self.slashes[whole] if at <= i < at + len(key))
        if not found:
            return ()
        positions = [i for i, c in enumerate(code) if not c.isspace()]
        return tuple(SourceReplacement(positions[i], positions[i] + 1, "/", "written slash")
                     for i in sorted(found) if i < len(positions) and code[positions[i]] == "/"
                     and "/" not in code[positions[i] - 1:positions[i]] + code[positions[i] + 1:positions[i] + 2])

    def form(self, source: str, *, read: Callable[[str], Term] = parse_term,
             line: int = 1) -> tuple[Part, ...]:
        """A preamble, defining sentence, structure, or standing preamble."""
        code = surface_code(source)
        _check_supported_form(source, code, line)
        # A convention's wording is the source's, never respelled: its words are prose and its
        # terms mathematics, `ℝ`, `F` and `ℕ ∪ {-∞}` in `we think of ℕ as an ordered submonoid of
        # ℕ ∪ {-∞}`. A word is a run of Latin letters that no sentence binds as a name; a bound
        # name, the F of `Let F be ℝ or ℂ`, is a variable. An article is a word even where the
        # file also binds a variable a.
        if re.match(r"\s*Throughout,\s*we\s+(?:think\s+of|apply)\b", code):
            prose = [(m.start(), m.end()) for m in re.finditer(r"[A-Za-z][A-Za-z'-]*", code)
                     if m[0] in ("a", "an") or m[0] not in self.names]
            # The spaces between two words and the sentence's comma are prose.
            prose += [(m.start(), m.end()) for m in re.finditer(r"(?<=[A-Za-z',])\s+(?=[A-Za-z])|,", code)]
            return _parts(source, prose)
        mixed = self.formula(source)
        words = _word_spans(mixed) if mixed else []
        depths = _depths(code)
        # A defining left side is one raw Lean atom: its new notation does not exist
        # yet. Native classifications of its right side cannot classify that atom.
        # Read its declared phrase vocabulary while preserving the argument holes.
        for defining_left in _DEFINING_LEFT.finditer(code):
            words += [(defining_left.start(1) + start, defining_left.start(1) + end)
                      for start, end in self._phrase_words(defining_left[1])]
        words += [(m.start(), m.end()) for m in _FORM_WORDS.finditer(code)]
        words += [(m.start(), m.end()) for m in _CONVENTION_CLAUSE.finditer(code)]
        words += [(m.start(), m.end()) for m in re.finditer(r"\b(?:and call this|and call it)\b", code)]
        # A labelled list's lead (Arta.LabelledLists.listHead), its colon the sentence's.
        words += [(m.start(), m.end()) for m in re.finditer(r"\bthe following (?:hold|are equivalent):", code)]
        # A definition's infix operator says how it groups, `, grouping as ⋅ does,`: its words are
        # prose, the operator it names mathematics (Arta.Definitions.declareInfix).
        for grouping in re.finditer(r"\bgrouping as\s+(\S+)\s+does\b", code):
            words.append((grouping.start(), grouping.start(1)))
            words.append((grouping.end(1), grouping.end()))
        # Labels and plural declarations are grammar, never formula variables.
        words += list(self.labels(source))
        for label in re.finditer(r"\(plural [^)]*\)", code):
            words.append((label.start(), label.end()))
        # A field's free label ends at `written`; a structure's noun and carrier
        # text have their own slots, so identifier holes alone receive math fonts.
        for label in re.finditer(r"\b(?:a|an) [^,\n]+,\s*written\b", code):
            words.append((label.start(), label.end()))
        written = without_comments(source)
        # A noun's declaration opens its row: `A vector space over F is a set V`. A capital A
        # elsewhere, or followed by `is`, is the variable of `Suppose A is a subspace of V`.
        for opening in re.finditer(r"^[ \t]*(?:A|An) (?!is\b)([^\n]+?) is (?:a|an) ((?s:.+?))"
                                    r"(?=\s*(?:\btogether with\b|\bsuch that\b|\Z))", code, re.M):
            self._noun_words(opening, words, written)
        for function in re.finditer(r"\bis a function\s+(.+?)(?=\s*(?:\bsuch that\b|\btogether with\b|\Z))",
                                    code, re.S):
            left, right = function.span(1)
            words = [(a, b) for start, end in words for a, b in (
                (start, min(end, left)), (max(start, right), end)) if a < b]
        # Only single-line `be a/an` clauses with unambiguous endings are handled here;
        # multiline or ambiguous `be` clauses were refused above by `_check_supported_form`.
        for be in _BE_SINGLE_LINE.finditer(code):
            # Nouns can have holes (over F, from V to W), without any built-in nouns.
            words.append((be.start(), be.end()))
            self._keep_noun_holes(code, be.start(1), be.end(1), words, written)
        if re.match(r"^\s*Define\b", code):
            for match in re.finditer(r"\bby\b", code):
                if depths[match.start()] != 0:
                    continue
                prefix = code[:match.start()]
                if any(code[i] == "=" and depths[i] == 0 for i in range(len(prefix))) \
                        or re.search(r"\bto be the unique\b", prefix):
                    break
                words.append((match.start(), match.end()))
                break
        # Existential structure data has the same binding production as word formulas.
        for element in re.finditer(r"\bthere is (?:an element|an|a)\b", code):
            words.append((element.start(), element.end()))
        # A complete formula owns its commas even at depth zero. Splitting the binder
        # comma in `f / ∏ i, g i` would hand the typesetter an incomplete denominator.
        separators = _outside_term_brackets(code, [(m.start(), m.end()) for m in _SEPARATORS.finditer(code)
                                                  if m[0] == "and" or not _in_formula_group(code, depths, m.start())])
        commas = _formula_commas(source, words, separators, read)
        words += [(start, end) for start, end in separators if start not in commas]
        return _parts(source, words)

    def _keep_noun_holes(self, code: str, start: int, end: int, words: list[Span],
                         written: str | None = None) -> None:
        left, right = words.pop()
        holes: list[Span] = []
        for hole in re.finditer(r"\b\w+\b", code[start:end]):
            # Articles are prose. Other bound names are the noun pattern's holes.
            if hole[0] == "a" or hole[0] not in self.names:
                continue
            holes.append((start + hole.start(), start + hole.end()))
        if written is not None:
            # Qualified names and projections (`x.1`, `Foo.Bar`) were masked to spaces in
            # `code` so their segments cannot look like grammar words; keep them as formula holes.
            index = start
            while index < end:
                if not written[index].isspace() and code[index] == " ":
                    hole_start = index
                    while index < end and not written[index].isspace() and code[index] == " ":
                        index += 1
                    holes.append((hole_start, index))
                else:
                    index += 1
        cursor = left
        for hole_start, hole_end in sorted(holes):
            if hole_start < cursor:
                continue
            words.append((cursor, hole_start))
            cursor = hole_end
        words.append((cursor, right))

    def _noun_words(self, opening: re.Match[str], words: list[Span],
                    written: str | None = None) -> None:
        words.append((opening.start(), opening.end()))
        self._keep_noun_holes(opening.string, opening.start(1), opening.end(), words, written)
