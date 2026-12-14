"""One refusal as its producer reports it, and the one comparison every refusal control makes.

A refusal control states the exact refusals it expects: each one's verdict, the condition that fired and
the site its producer names. Each producer maps its own wire form into
`Refusal` in one place. This module holds the value, the comparison, the adapter for the reader's replies,
`Message` (a refusal's text made from its condition and site, so the two cannot disagree) and the golden
format that holds expected refusals too many to state inline.
"""
from __future__ import annotations

from collections import Counter
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
import json
import os
from pathlib import Path
from string import Formatter
import tempfile
from typing import Literal, final

Verdict = Literal["refused", "no verdict"]


@final
@dataclass(frozen=True, order=True)
class Refusal:
    """One answer other than acceptance, as its producer reports it. `condition` is the rule that fired, in
    its producer's terms; `site` is what the producer names for it, in the producer's order, and () when the
    producer reports one message with no separate place."""

    verdict: Verdict
    condition: str
    site: tuple[str, ...]

    def __str__(self) -> str:
        return f"{self.verdict} {self.condition!r} at {list(self.site)!r}"


def refused(condition: str, *site: str) -> Refusal:
    return Refusal("refused", condition, site)


def no_verdict(condition: str, *site: str) -> Refusal:
    return Refusal("no verdict", condition, site)


@final
class Message(str):
    """A refusal's text, `condition.format(*site)`, with the refusal it is made from as `.refusal`.

    The condition is the message's template: its label and fixed words, with one plain `{}` for each site
    value, in order. Each site value is rendered as an f-string's `{value}` renders it, so a message keeps the
    text of the f-string it replaces."""

    refusal: Refusal

    def __new__(cls, condition: str, *site: object) -> Message:
        values = tuple(format(value, "") for value in site)
        fields = [(name, spec, conversion) for _, name, spec, conversion in Formatter().parse(condition)
                  if name is not None]
        if len(fields) != len(values) or any(field != ("", "", None) for field in fields):
            raise ValueError(f"the condition {condition!r} does not take exactly {len(values)} plain fields")
        message = super().__new__(cls, condition.format(*values))
        object.__setattr__(message, "refusal", refused(condition, *values))
        return message

    def __setattr__(self, name: str, value: object) -> None:
        raise AttributeError(f"a Message is immutable: cannot set {name}")

    def __reduce__(self) -> tuple[type[Message], tuple[str, ...]]:
        # Copying or pickling rebuilds the message from its refusal, not from its text.
        return (Message, (self.refusal.condition, *self.refusal.site))


class RefusalMismatch(AssertionError):
    """A control's refusals differ from the ones it expects."""


def mismatch(actual: Iterable[Refusal], expected: Iterable[Refusal]) -> str | None:
    """None when the two are the same multiset of refusals; otherwise each missing and each unexpected one."""
    have, want = Counter(actual), Counter(expected)
    if have == want:
        return None
    lines = [*(f"missing {n} x {r}" for r, n in sorted((want - have).items())),
             *(f"unexpected {n} x {r}" for r, n in sorted((have - want).items()))]
    return "; ".join(lines)


def expect_refusals(case: str, actual: Iterable[Refusal], expected: Iterable[Refusal]) -> None:
    """Raise RefusalMismatch unless `case` gave exactly the expected refusals; () expects acceptance."""
    difference = mismatch(actual, expected)
    if difference is not None:
        raise RefusalMismatch(f"{case}: {difference}")


def by_case(observations: Iterable[tuple[str, Iterable[Refusal]]]) -> dict[str, tuple[Refusal, ...]]:
    """A control's observations, one per case. A case names one input of its control, so a repeated case is a
    ValueError: two inputs that shared a key would otherwise leave one of them unchecked."""
    observed: dict[str, tuple[Refusal, ...]] = {}
    for case, refusals in observations:
        if case in observed:
            raise ValueError(f"the case {case!r} is observed twice")
        observed[case] = tuple(refusals)
    return observed


def expect_all(expected: Mapping[str, Sequence[Refusal]], observed: Mapping[str, Iterable[Refusal]]) -> None:
    """The same cases, each with exactly its expected refusals. Lists every difference before raising."""
    problems = [f"{case}: expected, not observed" for case in expected if case not in observed]
    problems += [f"{case}: observed, not expected" for case in observed if case not in expected]
    for case, want in expected.items():
        if case in observed and (difference := mismatch(observed[case], want)) is not None:
            problems.append(f"{case}: {difference}")
    if problems:
        raise RefusalMismatch(f"{len(problems)} differences:\n" + "\n".join(problems))


def answer_refusal(answer: Mapping[str, object]) -> Refusal | None:
    """A reader reply {status, reason}: None when it reads, its refusal or no verdict otherwise. Any other
    status, or a missing or non-string reason, is a protocol error, never a refusal."""
    status, reason = answer.get("status"), answer.get("reason")
    if status == "read":
        return None
    if not isinstance(reason, str):
        raise ValueError(f"a {status!r} reply without a reason: {answer!r}")
    if status == "refused":
        return refused(reason)
    if status == "no verdict":
        return no_verdict(reason)
    raise ValueError(f"not a reader status: {status!r}")


def _golden_refusal(value: object) -> Refusal:
    if not isinstance(value, dict) or set(value) != {"verdict", "condition", "site"}:
        raise ValueError(f"a refusal is {{verdict, condition, site}}, not {value!r}")
    verdict, condition, site = value["verdict"], value["condition"], value["site"]
    if not isinstance(condition, str) or not isinstance(site, list) or not all(isinstance(s, str) for s in site):
        raise ValueError(f"a refusal's condition is a string and its site a list of strings: {value!r}")
    if verdict == "refused":
        return refused(condition, *site)
    if verdict == "no verdict":
        return no_verdict(condition, *site)
    raise ValueError(f"unknown verdict {verdict!r}")


def read_expected(path: Path) -> dict[str, tuple[Refusal, ...]]:
    """A golden: one JSON line {case, refusals} per case. Every line must parse, and no case may repeat."""
    expected: dict[str, tuple[Refusal, ...]] = {}
    # A line ends at "\n" alone, as write_expected ends it: its json.dumps(ensure_ascii=False) leaves U+0085, U+2028
    # and U+2029 raw inside strings, and str.splitlines would end a line at each of them.
    with path.open(encoding="utf-8", newline="\n") as golden:
        for number, line in enumerate(golden, 1):
            try:
                row = json.loads(line)
                if not isinstance(row, dict) or set(row) != {"case", "refusals"}:
                    raise ValueError("a line is {case, refusals}")
                case, refusals = row["case"], row["refusals"]
                if not isinstance(case, str) or not isinstance(refusals, list):
                    raise ValueError("a case is a string and its refusals a list")
                if case in expected:
                    raise ValueError(f"the case {case!r} appears twice")
                expected[case] = tuple(map(_golden_refusal, refusals))
            except ValueError as error:
                raise ValueError(f"{path}:{number}: {error}") from None
    return expected


def write_expected(path: Path, observed: Mapping[str, Iterable[Refusal]]) -> None:
    """Replace the golden at `path` with `observed`, each case's refusals sorted. Only a control's explicit
    --write-expected option calls this; the suite never does."""
    lines = (json.dumps({"case": case, "refusals": [{"verdict": r.verdict, "condition": r.condition,
                                                      "site": list(r.site)} for r in sorted(refusals)]},
                        ensure_ascii=False) + "\n" for case, refusals in observed.items())
    descriptor, temporary = tempfile.mkstemp(dir=path.parent, prefix=f".{path.name}.", suffix=".tmp")
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8") as out:
            out.writelines(lines)
        os.chmod(temporary, 0o644)
        os.replace(temporary, path)
    except BaseException:
        os.unlink(temporary)
        raise
