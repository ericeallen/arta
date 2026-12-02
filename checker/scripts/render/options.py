"""Option headers shared by the parsed publication reader and the text preview."""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, replace


OptionKey = tuple[int, str, str]


@dataclass(frozen=True)
class OptionSetting:
    """One option's header, from its keyword through its value (character offsets)."""
    start: int
    end: int
    line: int
    name: str
    tag: str
    header: str

    @property
    def key(self) -> OptionKey:
        # Distinct values on one row must not stand in for one another. Identical
        # headers still count by multiplicity in the completed page.
        return self.line, self.name, self.header


OptionReader = Callable[[str, int], tuple[OptionSetting, ...]]


@dataclass(frozen=True)
class ParsedOptions:
    """Lean's inventory. Fragment lookup locates exact parsed headers; it never lexes code.

    Layout may trim indentation or join setup rows. Bind each complete fragment to its
    original source range, then select only the parsed options inside that range.
    """
    source: str
    settings: tuple[OptionSetting, ...]

    def within(self, source: str, line: int = 1) -> tuple[OptionSetting, ...]:
        if not source:
            return ()
        rows = self.source.split("\n")
        if not 1 <= line <= len(rows):
            return ()
        row_start = sum(map(len, rows[:line - 1])) + line - 1
        row_end = row_start + len(rows[line - 1]) + 1
        start = self.source.find(source, row_start)
        while row_start <= start < row_end:
            # Bind the whole layout fragment before looking at its options. An
            # isolated header in a same-row comment cannot disclose a term option.
            settings = tuple(replace(setting, start=setting.start - start,
                                     end=setting.end - start)
                             for setting in self.settings
                             if start <= setting.start and setting.end <= start + len(source))
            if settings:
                return settings
            start = self.source.find(source, start + 1)
        return ()
