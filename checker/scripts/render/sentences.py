"""A sentence of a proof, split into its words and its formulas.

A ArtaReader sentence is its words, which say what it does, and the formulas in its slots. The
words are read here from the sentence forms: a leading phrase (`We have`,
`Let`, `Choose`, `It suffices to show`), and the stop phrases that end a slot (`such that`,
`be such that`, `, as desired`). What lies between them is a formula. A formula's text is kept as
written; the page typesets it, and falls back to the source where the notation reader cannot.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Final, Union

from render.lean_terms import ParseError, parse_term
from render.source_comments import comments_in


@dataclass(frozen=True)
class Words:
    text: str


@dataclass(frozen=True)
class Formula:
    """A formula in Lean's notation, as written."""
    source: str
    surface: bool = False  # a range classified by ArtaReader grammar, possibly a partial term


@dataclass(frozen=True)
class Binding:
    """`x : T = t` in `Let` or `Define`: a name, its type if written, and its value if given."""
    names: str
    type: str | None
    value: str | None
    relation: str = ":"


Segment = Union[Words, Formula, Binding]

# Leading phrases, longest first so that `Suppose for a contradiction that` wins over `Suppose`.
_CLAIM_WORDS: Final = (
    "Note that", "Note", "Also", "Furthermore", "Moreover", "Then", "But then", "But", "Yet",
    "However", "Indeed", "Of course", "Conversely", "We have", "Now", "Finally", "Hence", "Thus",
    "So", "Therefore", "Consequently", "It follows that", "We see that", "We deduce that",
    "We conclude that", "In particular", "This implies that", "This implies", "This means that",
    "This shows that", "This gives us that", "This gives that", "This gives us", "This gives",
    "The equation above implies that", "The equation above implies",
    "The equation above shows that", "The equation above shows", "Clearly", "Recall that",
    "Recall", "We know that", "That is", "Our induction hypothesis implies that",
    "Our induction hypothesis implies", "The induction hypothesis implies that",
    "The induction hypothesis implies", "Similarly", "Likewise", "Remark:", "By symmetry",
    "which implies that", "which shows that", "which proves that", "showing that",
    "and hence", "and thus",
)
_OTHER_LEADS: Final = (
    "Suppose for a contradiction that", "Without loss of generality, suppose", "Conversely, suppose",
    "Conversely, now suppose", "First suppose", "Now suppose", "Finally, suppose", "Suppose that",
    "Suppose", "Assume that", "Assume", "Choose", "There exist", "There exists", "There is",
    "Take", "Case", "We claim that", "We claim", "It suffices to show that", "It suffices to show",
    "It remains to show that", "It remains to show", "We need to show that", "We need to show",
    "We use strong induction on the size of", "We use induction on the size of",
    "We use strong induction on", "We use induction on", "We consider the cases of",
    "We consider the cases", "We consider how", "Substituting", "If", "To prove that",
    "To show that", "To check that", "To verify that", "Because", "let", "Subtracting", "Adding", "Applying",
    "suppose for a contradiction that", "suppose that", "suppose", "now suppose that", "now suppose",
    "now assume that", "now assume",
    "there exist", "there exists", "there is", "it suffices to show that", "it suffices to show",
    "we get", "we obtain", "we find that", "getting", "taking",
)
_CONSEQUENCE_LEADS: Final = ("which implies", "which shows", "which proves", "showing",
                            "so", "thus", "hence", "and hence", "and thus")
# Words.phraseSyntax accepts a lowercase first word for every claim phrase.
# Structure.existLead also permits these four prefixes before `there`.
LEADS: Final = tuple(sorted(set(
    _CLAIM_WORDS + tuple(phrase[0].lower() + phrase[1:] for phrase in _CLAIM_WORDS)
    + _OTHER_LEADS + tuple(phrase + " that" for phrase in _OTHER_LEADS
                           if phrase.endswith(("suppose", "assume")))
    + tuple(phrase + that for phrase in _CONSEQUENCE_LEADS for that in ("", " that"))
    + tuple(f"{lead} there {verb}" for lead in ("Thus", "Hence", "Then", "So")
                           for verb in ("exist", "exists", "is"))), key=len, reverse=True))

# Sentences that are words only.
_WORDS_ONLY: Final = re.compile(
    r"^(The desired result follows|This completes the proof|In each (remaining )?case, the desired "
    r"result follows|The desired result holds|Suppose not$)\b")

# Phrases that end a slot, outside brackets, in the order they are tried.
_STOPS: Final = (", which implies that ", " which implies that ", " which shows that ",
                 " which proves that ", " showing that ", " and hence ", " and thus ",
                 ", and call this ", ", and call it ", " be such that ",
                 " such that ", ", as desired", ", a contradiction", " to both sides of ",
                 " was derived", " was computed", ", then ", ", we have ", ", we get ",
                 ", we obtain ", ", we find that ", ", we see that ", ", getting ",
                 ", we know that ", ", we conclude that ", ", it suffices to show that ",
                 ", it suffices to show ", ", there exist ", ", there exists ", ", there is ",
                 ", completing the proof", " implies that ", ", so that ", ", so ", " using ",
                 ", proving that ", ", completing the proof that ", "; thus ", ", let ",
                 ", taking ", " taking ",
                 ", for every ", " for every ",
                 " from both sides of ") + tuple(
                     f", and{that} the desired result holds for{smaller} "
                     for that in ("", " that") for smaller in ("", " all smaller values of"))
# Label formulas (ArtaReader/Labels.lean) use free word labels, ranges and lists;
# their connecting words belong to prose rather than mathematical notation.
_IDENT: Final = r"(?:«[^»]+»|[^\W\d][\w']*)"
_LABEL_WORD: Final = r"(?:«[^»]+»|[\w'-]+)"
_LABEL: Final = rf"\({_LABEL_WORD}(?:\s+{_LABEL_WORD})*\)"
_LABEL_REF: Final = rf"{_LABEL}(?:\s*–\s*{_LABEL})?"
_LABEL_REFS: Final = rf"{_LABEL_REF}(?:,\s*{_LABEL_REF})*,?(?:\s+and\s+{_LABEL_REF})?"
_LABEL_CLAIM: Final = re.compile(
    rf"(?:{_LABEL} implies {_LABEL}|{_LABEL_REFS} (?:holds?\b|are equivalent\b))")
_CITED_SUBJECT: Final = re.compile(
    r"^((?:[^\s(),;]+|the (?:definition of \S+|induction hypothesis(?: for \S+)?))"
    r"(?:,? (?:and )?[^\s(),;]+)*? (?:now )?(?:implies|shows|gives|imply|show|give)"
    r"(?: that)? )")
_IMPLICATIONS_SHOWN: Final = re.compile(
    rf"We have shown that {_LABEL}(?: (?:⇒|⟹) {_LABEL})+"
    rf"(?:, (?:completing the proof|which (?:shows|proves) that {_LABEL_CLAIM.pattern}))?")
# A citation is a list of term:lead references, ending before the next claim/link.
# Its commas and bracketed applications belong to the references, not formula slots.
_CITATION_ENDS: Final = _STOPS + tuple(
    f" {relation} " for relation in ("=", "≤", "<", "≥", ">", "≠", "⊆", "⊂", "∈", "↔"))

_OPEN: Final = "([{⟨⦃‖⌊⌈⟪‹"
_CLOSE: Final = ")]}⟩⦄‖⌋⌉⟫›"


def _depths(text: str) -> list[int]:
    """The bracket depth at each character of `text` (`‖` toggles)."""
    depth, norm, found = 0, False, []
    quote: str | None = None
    escaped = False
    comments = iter(comments_in(text))
    comment = next(comments, None)
    for index, c in enumerate(text):
        if comment is not None and index >= comment.end:
            comment = next(comments, None)
        if comment is not None and comment.start <= index < comment.end:
            found.append(depth + 1)
            continue
        if quote is not None:
            found.append(depth + 1)
            if escaped:
                escaped = False
            elif quote == '"' and c == "\\":
                escaped = True
            elif c == quote:
                quote = None
            continue
        if c in ('"', '«'):
            quote = '"' if c == '"' else '»'
            found.append(depth + 1)
            continue
        if c == "‖":
            norm = not norm
            depth += 1 if norm else -1
            found.append(depth if norm else depth + 1)
            continue
        if c in _OPEN:
            depth += 1
        found.append(depth)
        if c in _CLOSE:
            depth -= 1
    return found


def _find_stop(text: str, stops: tuple[str, ...] = _STOPS) -> tuple[int, str] | None:
    """The earliest stop phrase in `text` outside brackets."""
    depths = _depths(text)
    best: tuple[int, str] | None = None
    for stop in stops:
        start = 0
        while (k := text.find(stop, start)) >= 0:
            if depths[k] == 0:
                if best is None or k < best[0] or (k == best[0] and len(stop) > len(best[1])):
                    best = (k, stop)
                break
            start = k + 1
        # A physical line may finish with the words that precede the next row's formula.
        ending = stop.rstrip()
        k = len(text) - len(ending)
        if stop != ending and text.endswith(ending) and depths[k] == 0:
            if best is None or k < best[0] or (k == best[0] and len(ending) > len(best[1])):
                best = (k, ending)
    return best


def _top_level(text: str, token: str) -> int:
    depths = _depths(text)
    start = 0
    while (k := text.find(token, start)) >= 0:
        if depths[k] == 0:
            return k
        start = k + 1
    return -1


def _binding(text: str) -> Binding:
    """A binding's names, written type (`:` or `∈`), and optional value."""
    type_separator = _top_level(text, " : ")
    relation = ":"
    if type_separator < 0:
        type_separator = _top_level(text, " ∈ ")
        relation = "∈"
    equals = _top_level(text, " = ")
    if type_separator >= 0 and (equals < 0 or type_separator < equals):
        names = text[:type_separator].strip()
        rest = text[type_separator + 3:]
        equals = _top_level(rest, " = ")
        if equals >= 0:
            return Binding(names, rest[:equals].strip(), rest[equals + 3:].strip(), relation)
        return Binding(names, rest.strip(), None, relation)
    if equals >= 0:
        return Binding(text[:equals].strip(), None, text[equals + 3:].strip())
    return Binding(text.strip(), None, None)


def _slots(text: str) -> list[Segment]:
    """The formulas of `text` and the stop phrases between them."""
    segments: list[Segment] = []
    cited = _CITED_SUBJECT.match(text)
    if cited and _depths(text)[cited.end() - 1] == 0 \
            and not 0 <= _top_level(text, " using ") < cited.end():
        segments.append(Words(cited[0]))
        text = text[cited.end():]
    while text:
        found = _find_stop(text)
        if found is None:
            # A comma at a physical row's end belongs to the sentence, not its term.
            # Internal commas (quantifiers, tuples, lists) remain the formula reader's.
            if text.endswith(",") and _depths(text)[-1] == 0:
                segments.extend([_formula_or_words(text[:-1]), Words(",")])
            else:
                segments.append(_formula_or_words(text))
            break
        k, stop = found
        if text[:k].strip():
            segments.append(_formula_or_words(text[:k]))
        segments.append(Words(stop))
        text = text[k + len(stop):]
        if stop == " using ":
            end = _find_stop(text, _CITATION_ENDS)
            length = len(text) if end is None else end[0]
            if end is not None and end[1] not in _STOPS:
                length += len(text[length:]) - len(text[length:].lstrip())
            segments.append(Words(text[:length]))
            text = text[length:]
    return segments


_FACT_WORDS: Final = re.compile(
    r"(?:(?:the|this) (?:last )?(?:equation|inequality)(?: above)?"
    r"|(?:these|the last) two (?:equations|inequalities))")
_CONCLUSION_WORDS: Final = re.compile(r"the desired result holds|completing the proof")


def _formula_or_words(text: str) -> Segment:
    stripped = text.strip()
    if any(pattern.fullmatch(stripped) for pattern in (_LABEL_CLAIM, _FACT_WORDS, _CONCLUSION_WORDS)):
        return Words(stripped)
    return Formula(stripped)


# Structure.toAim descriptors are prose, followed by another ArtaReader sentence.
# A goal after `that` remains a formula handled by the ordinary slot reader.
_TO_DESCRIPTOR: Final = re.compile(
    r"^To (?:(?:show|prove|check|verify) (?:\([\w']+\)|uniqueness|the "
    r"(?:(?:implication|inclusion|inequality) )?(?:in the )?(?:other|opposite) direction)"
    r"|do this|complete the proof|get started),\s*")
_TO_GOAL: Final = re.compile(r"^To (?:(?:show|prove|check|verify)|complete the proof) that ")
_BINDING_LEAD: Final = re.compile(r"^(Let|Define|let|(?:Now|now|Similarly),? let)(?: |$)")
_OPERATION_CLAIMS: Final = (
    ", we get ", ", we have ", ", we obtain ", ", we find that ", ", we see that ",
    ", getting ", " gives ", " produces ", " yields ", " shows that ")
_TAKING_PHRASE: Final = re.compile(rf"{_IDENT}(?: {_IDENT})? of both sides of ")
_TAKING_LATEST: Final = re.compile(rf"{_IDENT} {_IDENT}(?: now)?")
# The stated motive, `We use induction on k, proving P for k = a, …, b` (D7): the last `for k = a`
# begins the range, so that `P` may say `for` itself.
_STATED_MOTIVE: Final = re.compile(
    rf"^We use induction on ({_IDENT}), proving (.+) for ({_IDENT} = [^,…]+), …, (.+)$")
_IF_LEAD: Final = re.compile(r"^(If|if|Conversely, if|(?:Hence|Thus|So),? if) ")
_LINE_CONSEQUENCE: Final = re.compile(
    r"\n[ \t]*(?:,[ \t]*)?(?:" + "|".join(re.escape(lead) for lead in _CONSEQUENCE_LEADS) + r")(?=\s|$)")


def _operation_slots(text: str, stops: tuple[str, ...]) -> list[Segment]:
    """Operands separated by Operations.operation's words, outside Lean brackets."""
    found = _find_stop(text, stops)
    if found is None:
        return [_formula_or_words(text)] if text.strip() else []
    index, phrase = found
    return ([_formula_or_words(text[:index])] if text[:index].strip() else []) + [
        Words(phrase)] + _operation_slots(text[index + len(phrase):], stops)


def _operation(text: str) -> list[Segment] | None:
    """The `Taking`, `Replacing`, and `Subtracting` forms and their following claim.

    Unlike a claim's formula, these forms have intermediate operand slots. Use the
    same stop words as Operations/Reserved; never split inside an operand's brackets.
    The phrase after non-assignment `Taking` is the declared both-sides operation.
    """
    if not text.startswith(("Taking ", "Replacing ", "Subtracting ")):
        return None
    found = _find_stop(text, _OPERATION_CLAIMS)
    operation = text if found is None else text[:found[0]]
    lead, body = operation.split(" ", 1)
    parts: list[Segment]
    if lead == "Subtracting":
        parts = [Words("Subtracting ")] + _operation_slots(body, (" from both sides of ", " from "))
    elif lead == "Replacing":
        parts = [Words("Replacing ")] + _operation_slots(body, (" with ", " in ", ", and ", ", ", " and "))
    elif re.match(rf"^{_IDENT} = ", body):
        parts = [Words("Taking ")] + _operation_slots(body, (" in ",))
    elif (phrase := _TAKING_PHRASE.match(body)) is not None:
        parts = [Words("Taking " + phrase[0]), _formula_or_words(body[phrase.end():])]
    elif _TAKING_LATEST.fullmatch(body):
        parts = [Words(operation)]
    else:
        return None
    if found is not None:
        index, phrase_text = found
        parts += [Words(phrase_text)] + _slots(text[index + len(phrase_text):])
    return parts


def _to_goal(text: str) -> list[Segment] | None:
    """A complete `To ... that` aim, followed by another ArtaReader sentence.

    A quantifier's comma cannot finish an incomplete aim. If the term reader cannot
    establish a boundary, leave the whole written aim intact for the fallback.
    """
    lead = _TO_GOAL.match(text)
    if lead is None:
        return None
    rest = text[lead.end():]
    for index, depth in enumerate(_depths(rest)):
        if rest[index] != "," or depth:
            continue
        aim = rest[:index]
        if not _LABEL_CLAIM.fullmatch(aim):
            try:
                parse_term(aim)
            except ParseError:
                continue
        following = segments(rest[index + 1:].lstrip())
        if following and isinstance(following[0], Words):
            # Existing claim stop phrases already carry their complete wording and
            # preserve the slot representation used by calculation/binding readers.
            stop = _find_stop(rest)
            if stop is not None and stop[0] == index:
                return [Words(lead[0])] + _slots(rest)
            return [Words(lead[0]), _formula_or_words(aim), Words(", ")] + following
    return None


def _listed(subject: str) -> list[Segment]:
    """Values listed as a text lists them, `x, y and z`: each a formula, the commas and `and`
    between them words, a comma inside brackets the formula's own."""
    depths = _depths(subject)
    found: list[Segment] = []
    cursor = 0
    for separator in re.finditer(r",\s*(?:and\s+)?|\s+and\s+", subject):
        if depths[separator.start()] != 0:
            continue
        found.extend((Formula(subject[cursor:separator.start()].strip()), Words(separator[0])))
        cursor = separator.end()
    found.append(Formula(subject[cursor:].strip()))
    return found


def _induction_values(subject: str) -> list[Segment]:
    """What an induction is on: its values, then `using` and the principle it cites, if it cites
    one, the principle's name words as a citation's are; a row may end at `using`, the principle
    on the next."""
    using = _top_level(subject, " using ")
    if using >= 0:
        return _listed(subject[:using]) + [Words(" using "), Words(subject[using + len(" using "):])]
    if subject.endswith(" using") and _depths(subject)[-1] == 0:
        return _listed(subject[:-len(" using")]) + [Words(" using")]
    return _listed(subject)


def _simultaneous_opening(text: str) -> list[Segment] | None:
    """The induction's opening row, whose labelled claims occupy subsequent rows: its values, or
    the derivations of the judgments its claims concern, and the principle it cites, if any. The
    row ends at its `:`, or at `using` when the principle is on the next row."""
    lead = re.match(r"^(?:We|we) prove the following simultaneously, by induction on ", text)
    if lead is None or not (text.endswith(":") or text.endswith(" using")):
        return None
    colon = text.endswith(":")
    subject = text[lead.end():-1] if colon else text[lead.end():]
    prefix = lead[0]
    if subject.startswith("the derivations of "):
        prefix += "the derivations of "
        subject = subject[len("the derivations of "):]
    return [Words(prefix)] + _induction_values(subject) + ([Words(":")] if colon else [])


def segments(sentence: str) -> list[Segment]:
    """`sentence` as words and formulas."""
    text = sentence.strip()
    if "\n" in text:
        # Claims.consequence starts on its own line. Preserve that boundary while
        # retaining bracket/quote context from the complete sentence, before joining
        # the remaining physical rows of a formula for the ordinary slot reader.
        depths = _depths(text)
        for continuation in _LINE_CONSEQUENCE.finditer(text):
            if depths[continuation.start()] != 0:
                continue
            after = text[continuation.start() + 1:].lstrip()
            separator = " "
            if after.startswith(","):
                separator, after = ", ", after[1:].lstrip()
            return segments(text[:continuation.start()]) + [Words(separator)] + segments(after)
        text = " ".join(line.strip() for line in text.splitlines())
    simultaneous = _simultaneous_opening(text)
    if simultaneous is not None:
        return simultaneous
    if _WORDS_ONLY.match(text) or _IMPLICATIONS_SHOWN.fullmatch(text):
        return [Words(text)]
    if _LABEL_CLAIM.match(text):
        return _slots(text)
    label = re.match(r"^\((?:[a-z]|[ivx]+|\d+(?:\.\d+)*)\)\s+", text)
    if label:
        return [Words(label.group(0).strip() + " ")] + segments(text[label.end():])
    if descriptor := _TO_DESCRIPTOR.match(text):
        return [Words(descriptor[0])] + segments(text[descriptor.end():])
    if goal := _to_goal(text):
        return goal
    if motive := _STATED_MOTIVE.fullmatch(text):
        return [Words("We use induction on "), Formula(motive[1]), Words(", proving "),
                Formula(motive[2]), Words(" for "), Formula(motive[3]), Words(", …, "),
                Formula(motive[4])]
    conditional = _IF_LEAD.match(text)
    if conditional and _find_stop(text[conditional.end():], (", then ",)) is not None:
        # Words.ifSentence writes `, then`; Lean's own `if p then a else b`
        # remains a term, including its condition, branches and proof arguments.
        return [Words(conditional[0])] + _slots(text[conditional.end():])
    operation_parts = _operation(text)
    if operation_parts is not None:
        return operation_parts
    binding = _BINDING_LEAD.match(text)
    # Lean's own `let x := t; body` is a term, not ArtaReader's `let x = t` sentence.
    if binding and binding[1] == "let" and _top_level(text, ":=") >= 0:
        return [Formula(text)]
    if binding:
        lead, rest = binding[1], text[binding.end():]
        if not rest:
            return [Words(lead)]
        unique = _top_level(rest, " to be the unique ")
        if lead == "Define" and unique >= 0:
            phrase = " to be the unique "
            introduction: list[Segment] = [Words("Define "), Formula(rest[:unique]), Words(phrase)]
            return introduction + _slots(rest[unique + len(phrase):])
        if rest.endswith(" ="):
            return [Words(lead + " "), Formula(rest)]
        stop = _find_stop(rest)
        if stop is not None and stop[1].strip() in ("be such that", "such that"):
            head: list[Segment] = [Words(lead + " "), Formula(rest[:stop[0]]), Words(stop[1])]
            return head + _slots(rest[stop[0] + len(stop[1]):])
        if lead == "Define" and _top_level(rest, " by ") >= 0:
            k = _top_level(rest, " by ")
            head = [Words("Define "), Binding(*_by_type(rest[:k])), Words(" by ")]
            return head + _slots(rest[k + 4:])
        return [Words(lead + " "), _binding(rest)]
    if text.startswith(("Because ", "because ")):
        lead, rest = text.split(" ", 1)
        # The first complete term ends the reason. Earlier commas may belong to
        # its quantifiers; bracketed commas belong to tuples/list arguments.
        for index, depth in enumerate(_depths(rest)):
            if rest[index] != "," or depth:
                continue
            try:
                parse_term(rest[:index])
            except ParseError:
                continue
            reason: list[Segment] = [Words(lead + " "), Formula(rest[:index]), Words(", ")]
            return reason + segments(rest[index + 1:].lstrip())
    operation = re.match(r"^((?:Dividing|Multiplying) both sides of .+? by)(?: (.*))?$", text)
    if operation:
        return [Words(operation[1] + (" " if operation[2] else ""))] + _slots(operation[2] or "")
    aside = re.match(r"^(Remark:|In each (?:remaining )?case,|Similarly,|Likewise,|To get started,)\s+", text)
    if aside:  # a sentence after the words, itself a sentence
        rest = text[aside.end():]
        if rest.startswith("if "):
            return [Words(aside.group(0)), Words("if ")] + _slots(rest[3:])
        return [Words(aside.group(0))] + segments(rest)
    if text.startswith("using "):
        return [Words(text)]
    induction = re.match(r"^(?:We|we) use (?:strong )?induction on (?!the size of )", text)
    if induction:
        found = _slots(text[induction.end():])
        if found and isinstance(found[0], Formula):
            # The values before `using` or `, for every`, each a formula of its own.
            found = _induction_values(found[0].source) + found[1:]
        return [Words(induction[0])] + found
    by = re.match(r"^(?:By|by) ([^,]+), ", text)
    if by:
        rest = text[by.end():]
        cited: list[Segment] = [Words(by[0])]
        if rest.startswith(("it ", "we ", "there ")):
            inner = segments(rest[0].upper() + rest[1:])
            first = inner[0]
            if isinstance(first, Words):
                inner[0] = Words(rest[0] + first.text[1:])
            return cited + inner
        return cited + _slots(rest)
    for lead in LEADS:
        if text == lead:
            return [Words(text)]
        if text.startswith(lead + " ") or text.startswith(lead + ", "):
            rest = text[len(lead):]
            comma = rest.startswith(", ")
            body = rest[2:] if comma else rest[1:]
            return [Words(lead + ("," if comma else "") + " ")] + _slots(body)
    if text.startswith("If "):
        return [Words("If ")] + _slots(text[3:])
    return _slots(text)


def _by_type(text: str) -> tuple[str, str | None, None]:
    colon = _top_level(text, " : ")
    if colon >= 0:
        return text[:colon].strip(), text[colon + 3:].strip(), None
    return text.strip(), None, None
