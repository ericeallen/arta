"""Create-only presentation publication adapter backed by `scripts/publish.py`.

Every file and directory render write delegates directly to the shared
standard-library create-only publisher (`scripts/publish.py`): `-o OUT` creates
a new file or directory exclusively and refuses any existing destination, while
standard output stays the way to refresh a single page in place.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from pathlib import Path, PurePosixPath
from typing import Protocol

from publish import (
    FilePayload,
    FilePublishResult,
    PublishError,
    TreePublishResult,
    preflight_absent_path,
    preflight_new_file,
    preflight_new_tree,
    publish_new_file,
    publish_new_tree,
)

OutputPathError = PublishError


class _PublishableOutput(Protocol):
    @property
    def status(self) -> str: ...
    @property
    def files(self) -> Mapping[PurePosixPath, str]: ...


def publish_presentation(
    output: _PublishableOutput,
    dest: Path,
    *,
    protected_inputs: Sequence[Path] = (),
    book_mode: bool = False,
) -> int:
    """Publish a clean `PresentationOutput` create-only; return exit 1 without touching `dest` on failure."""
    if output.status != "rendered" or not output.files:
        return 1
    if book_mode or len(output.files) > 1:
        payloads = tuple(
            FilePayload(rel_path=Path(rel_path.as_posix()), data=content.encode("utf-8"))
            for rel_path, content in output.files.items()
        )
        publish_new_tree(dest, payloads, protected_sources=protected_inputs)
        return 0
    only_html = next(iter(output.files.values()))
    publish_new_file(dest, only_html.encode("utf-8"), protected_sources=protected_inputs)
    return 0


__all__ = [
    "FilePayload",
    "FilePublishResult",
    "OutputPathError",
    "PublishError",
    "TreePublishResult",
    "preflight_absent_path",
    "preflight_new_file",
    "preflight_new_tree",
    "publish_new_file",
    "publish_new_tree",
    "publish_presentation",
]
