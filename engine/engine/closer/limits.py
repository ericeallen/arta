"""The closer frame limits, read from their one table, engine/closer/sandbox/frame_limits.h.

C includes the table. The macOS launcher reads it with `read`. Lean reads its rendering,
ArtaEngine/Closer/FrameLimits.lean, and `check` requires that file to be exactly the rendering of
the table: the trusted build (engine/runtime/build.py) and the worker's build
(engine/closer/worker/build.sh) run it before they compile any Lean, so no Lean build reads a
stale copy. To change a limit, edit its number in the table and run `write`.

    python3 -m engine.closer.limits check   # exit 1, naming the stale file, unless current
    python3 -m engine.closer.limits write   # render FrameLimits.lean from the table
"""
from __future__ import annotations

import os
import re
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TABLE = Path("engine/closer/sandbox/frame_limits.h")
LEAN = Path("ArtaEngine/Closer/FrameLimits.lean")
# A limit is a positive decimal byte count of at most 18 digits, so C's uint64_t, a frame's u64
# length field, Python and Lean all hold it and any limit plus one exactly.
_DEFINE = re.compile(r"^#define ARTA_MAX_(REQUEST|REPLY) UINT64_C\(([1-9][0-9]{0,17})\)$", re.MULTILINE)


@dataclass(frozen=True)
class Limits:
    """The largest payload, in bytes, of a frame in each direction."""

    request: int
    reply: int


def render_c(limits: Limits) -> str:
    """The table stating `limits`, in the one form `parse` accepts."""
    return f"""\
/* The closer frame limits: the largest payload, in bytes, of a request frame and of a reply frame
 * (R-2 §3, §5.4). This is their one table. C includes it through protocol.h, the macOS launcher
 * reads it through engine/closer/limits.py, and Lean reads ArtaEngine/Closer/FrameLimits.lean, the
 * rendering of it that the trusted build and the worker's build require to be current. To change a
 * limit, edit its number here, then run `python3 -m engine.closer.limits write`; any other edit is
 * refused (limits.py). */
#ifndef ARTA_CLOSER_FRAME_LIMITS_H
#define ARTA_CLOSER_FRAME_LIMITS_H

#include <stdint.h>

#define ARTA_MAX_REQUEST UINT64_C({limits.request})
#define ARTA_MAX_REPLY UINT64_C({limits.reply})

#endif
"""


def parse(text: str) -> Limits:
    """The limits that `text` states. Raises ValueError unless `text` is the table for them in the
    one form `render_c` writes: the table can differ from that form only in its two numbers."""
    found = _DEFINE.findall(text)
    names = [name for name, _ in found]
    if sorted(names) != ["REPLY", "REQUEST"]:
        raise ValueError(f"{TABLE}: expected one ARTA_MAX_REQUEST and one ARTA_MAX_REPLY, found {names}")
    values = {name: int(digits) for name, digits in found}
    limits = Limits(request=values["REQUEST"], reply=values["REPLY"])
    if render_c(limits) != text:
        raise ValueError(f"{TABLE}: differs from the table's form in more than its two numbers")
    return limits


def _read_table(path: Path) -> Limits:
    """Decode `path` as UTF-8 and validate it against the exact `render_c` form."""
    return parse(path.read_bytes().decode("utf-8"))


def read(root: Path = ROOT) -> Limits:
    """The limits in `root`'s table. Raises OSError or ValueError if the table is unreadable."""
    return _read_table(root / TABLE)


def render_lean(limits: Limits) -> str:
    """ArtaEngine/Closer/FrameLimits.lean for `limits`."""
    return f"""\
module

/-! The closer frame limits, rendered by engine/closer/limits.py from their one table,
engine/closer/sandbox/frame_limits.h. Edit the table, not this file: the trusted build and the
worker's build refuse a rendering that is not current. -/
public section
namespace ArtaEngine.Closer.Frame

/-- The largest payload of a request frame, in bytes (`ARTA_MAX_REQUEST`). -/
def requestLimit : Nat := {limits.request}

/-- The largest payload of a reply frame, in bytes (`ARTA_MAX_REPLY`), whether the reply comes from
a launcher or is read back from a record. -/
def replyLimit : Nat := {limits.reply}

end ArtaEngine.Closer.Frame
"""


def check(table: Path, lean: Path) -> str | None:
    """None when `lean` is the rendering of `table`, otherwise why not."""
    try:
        expected = render_lean(_read_table(table)).encode("utf-8")
        actual = lean.read_bytes()
    except (OSError, ValueError) as e:
        return str(e)
    if actual != expected:
        return f"{LEAN} is not the rendering of {TABLE}: run `python3 -m engine.closer.limits write`"
    return None


def write(root: Path = ROOT) -> None:
    """Render `root`'s FrameLimits.lean from its table, replacing the file whole."""
    text = render_lean(read(root))
    target = root / LEAN
    fd, tmp = tempfile.mkstemp(dir=target.parent, prefix=f".{target.name}.")
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        os.replace(tmp, target)
    except BaseException:
        os.unlink(tmp)
        raise


def main(argv: list[str]) -> int:
    """CLI entry point supporting `check` (exit 0/1) and `write` (regenerate FrameLimits.lean)."""
    if argv == ["check"]:
        problem = check(ROOT / TABLE, ROOT / LEAN)
        if problem:
            print(problem, file=sys.stderr)
            return 1
        return 0
    if argv == ["write"]:
        write()
        return 0
    print("usage: python3 -m engine.closer.limits check|write", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
