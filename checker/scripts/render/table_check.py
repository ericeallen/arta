"""Apply only explicit notation rules to measured source spans.

Everything outside a matched rule keeps the ordinary source typesetter. In particular,
selecting a notation table never licenses the legacy AST printer to omit a binder type,
ring parameter or redundant parentheses.
"""

from __future__ import annotations

import re
from dataclasses import fields, is_dataclass
from typing import TYPE_CHECKING

from render.lean_terms import (
    TERM_CLASSES,
    Ascribe,
    Binder,
    Coe,
    Name,
    ParseError,
    TermSpan,
    parse_term_spans,
)
from render.source_comments import comments_in
from render.token_check import SourceReplacement

if TYPE_CHECKING:
    from render.notation import Rule, Table


def has_formal_annotations(value: object) -> bool:
    """Whether a transformation could consume an ascription, coercion or typed binder."""
    if isinstance(value, (Ascribe, Coe)):
        return True
    if isinstance(value, Binder) and value.rel == ":" and value.bound is not None:
        return True
    if isinstance(value, tuple):
        return any(has_formal_annotations(item) for item in value)
    if is_dataclass(value) and not isinstance(value, type):
        return any(has_formal_annotations(getattr(value, item.name)) for item in fields(value))
    return False


def table_replacements(source: str, table: Table) -> tuple[SourceReplacement, ...]:
    """Largest disjoint explicit substitutions, with every other source token left alone.

    An unsupported fragment has no safe match and receives ordinary source typography.
    A rule spanning an annotation or a comment is ineligible; narrower child rules may
    still match. Rule holes are rendered from their written source, not reconstructed ASTs.
    A matching rule that omits an argument leaves the formula written instead.
    """
    from render.notation import _match, prepare

    if table.source_faithful:
        return ()
    try:
        _, spans = parse_term_spans(source)
    except ParseError:
        return ()
    comments = comments_in(source)
    shortest: dict[int, TermSpan] = {}
    for span in spans:
        previous = shortest.get(id(span.term))
        if previous is None or span.end - span.start < previous.end - previous.start:
            shortest[id(span.term)] = span
    candidates = sorted(shortest.values(), key=lambda span: (-(span.end - span.start), span.start))
    replacements: list[SourceReplacement] = []
    for span in candidates:
        if has_formal_annotations(span.term) or any(
                comment.start < span.end and span.start < comment.end for comment in comments):
            continue
        if any(replacement.start < span.end and span.start < replacement.end
               for replacement in replacements):
            continue
        matched = False
        # Match the actual nodes first, retaining each hole's occurrence when two equal
        # arguments have different written parentheses. Preparation is needed only for
        # lexical projections such as `s.card`, which arrive as one dotted name.
        for term in (span.term, prepare(span.term)):
            choices: tuple[Rule, ...] = (
                (table.names[term.name],) if isinstance(term, Name) and term.name in table.names
                else table.patterns)
            for rule in choices:
                binds: dict[str, object] = {}
                if not _match(rule.pattern, term, binds):
                    continue
                matched = True
                used = {key if key.isdigit() else "#" + key
                        for key in re.findall(r"#\^?([0-9a-z])", rule.template)}
                if not binds.keys() <= used:
                    # Preserve the winning rule's source rather than applying a less
                    # specific rule that happens to mention its missing argument.
                    break
                replacement = _fill_source(rule.template, binds, source, span, spans, table)
                if replacement is None:
                    raise ValueError(f"notation rule {rule.key!r} cannot locate its written argument "
                                     f"in {source[span.start:span.end]!r}")
                if not replacement.strip():
                    raise ValueError(f"notation rule {rule.key!r} has an empty replacement")
                replacements.append(SourceReplacement(span.start, span.end, replacement, rule.key))
                break
            if matched:
                break
    return tuple(sorted(replacements, key=lambda replacement: replacement.start))


def _fill_source(template: str, binds: dict[str, object], source: str, parent: TermSpan,
                 spans: tuple[TermSpan, ...], table: Table) -> str | None:
    from render.notation import APPLICATION, Typesetter
    from render.source_math import source_tex

    supported = True

    def substitute(match: re.Match[str]) -> str:
        nonlocal supported
        base, key = match.groups()
        value = binds.get(key if key.isdigit() else "#" + key)
        fragment: str
        if isinstance(value, str):
            fragment = value
        elif isinstance(value, TERM_CLASSES):
            matches = [span for span in spans if span.term is value
                       and parent.start <= span.start < span.end <= parent.end
                       and span.end - span.start < parent.end - parent.start]
            if matches:
                written = max(matches, key=lambda span: span.end - span.start)
                fragment = source[written.start:written.end]
            elif isinstance(value, Name):
                # A projection such as `x.card` is one lexer token. Its explicit rule
                # consumes that token and binds the name before its dot.
                fragment = value.name
            else:
                supported = False
                return match.group(0)
        else:
            supported = False
            return match.group(0)
        tex = source_tex(fragment, replacements=table_replacements(fragment, table))
        if base and isinstance(value, TERM_CLASSES) \
                and Typesetter(table).render(value).prec < APPLICATION:
            tex = r"\left(" + tex + r"\right)"
        return tex

    rendered = re.sub(r"#(\^?)([0-9a-z])", substitute, template)
    return rendered if supported else None
