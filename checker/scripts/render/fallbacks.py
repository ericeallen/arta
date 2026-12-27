"""Unified fallback accounting for Arta presentation rendering.

Every fallback HTML span (`class="lean-fallback"`) must be minted through a `FallbackToken`
issued by `FallbackLedger.record(...)`, covering parse failures, TeX formatting failures,
comment math fallbacks (`Formulas.paper`), and Temml MathML conversion failures alike.
Pure Python standard library (zero Lean, Lake, Mathlib, or checker imports).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Final, Literal

FallbackStage = Literal["parse", "tex", "mathml", "comment"]
_VALID_STAGES: Final = frozenset(("parse", "tex", "mathml", "comment"))
_TOKEN_KEY: Final = object()


class FallbackAccountingError(RuntimeError):
    """Rendered HTML fallback spans disagreed with the recorded FallbackLedger."""


@dataclass(frozen=True)
class FallbackRecord:
    """One recorded raw fallback site with its line, source fragment, stage, and reason."""
    line: int
    source: str
    stage: FallbackStage
    reason: str

    def __post_init__(self) -> None:
        if self.line < 1:
            raise ValueError(f"FallbackRecord.line must be >= 1, got {self.line}")
        if self.stage not in _VALID_STAGES:
            raise ValueError(f"invalid FallbackRecord.stage: {self.stage!r}")
        if not self.reason:
            raise ValueError("FallbackRecord.reason must be non-empty")


@dataclass(frozen=True)
class FallbackToken:
    """Capability token proving a fallback span was recorded in a `FallbackLedger`."""
    _key: object
    record: FallbackRecord

    def verify(self) -> None:
        if self._key is not _TOKEN_KEY or not isinstance(self.record, FallbackRecord):
            raise TypeError("FallbackToken must be minted by FallbackLedger.record()")


class FallbackLedger:
    """Single point of control for recording every fallback emitted during rendering."""

    def __init__(self) -> None:
        self._records: list[FallbackRecord] = []

    def record(self, line: int, source: str, stage: FallbackStage, reason: str) -> FallbackToken:
        rec = FallbackRecord(line=max(1, line), source=source, stage=stage, reason=reason)
        self._records.append(rec)
        return FallbackToken(_key=_TOKEN_KEY, record=rec)

    @property
    def records(self) -> tuple[FallbackRecord, ...]:
        return tuple(self._records)

    @property
    def sources(self) -> tuple[str, ...]:
        return tuple(rec.source for rec in self._records)

    def __len__(self) -> int:
        return len(self._records)

    def __bool__(self) -> bool:
        return bool(self._records)


def verify_fallback_token(token: object) -> FallbackToken:
    if not isinstance(token, FallbackToken):
        raise TypeError("fallback HTML emission requires a FallbackToken minted by FallbackLedger.record()")
    token.verify()
    return token


def assert_fallback_parity(html_text: str, ledger: FallbackLedger) -> None:
    """The check after rendering: every `class="lean-fallback"` span matches `ledger`."""
    rendered_count = html_text.count('class="lean-fallback"')
    recorded_count = len(ledger)
    if rendered_count != recorded_count:
        raise FallbackAccountingError(
            f"fallback accounting mismatch: rendered HTML has {rendered_count} "
            f'class="lean-fallback" span(s), but FallbackLedger recorded {recorded_count}'
        )
