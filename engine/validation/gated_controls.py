"""Run independent trusted-runtime control groups in private checkouts and gate slots."""

from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
from queue import SimpleQueue
import subprocess
import sys
from tempfile import TemporaryDirectory, gettempdir

from engine.gate import ProcessesLeftRunning, Supervised, gate_command, in_slot
from engine.runtime.build import CACHE_DIRS, INPUTS, ROOT
from validation.git_fixture import run_git

# One build of the trusted runtime in a group's checkout; a cold one took 139 s.
BUILD_SECONDS = 3600
# One control group, every build in it included. The slowest step on record that runs groups, the
# sealed core controls, took 9,581 s cold with its groups in turn in one slot.
GROUP_SECONDS = 14400


def _checkout_parent() -> Path:
    # A configured TMPDIR must work. Don't let tempfile silently fall back outside it.
    return Path(os.environ.get("TMPDIR") or gettempdir()).resolve()


def commit_inputs(work: Path) -> None:
    """Give each build's source stamp a local HEAD before the group edits its inputs."""
    (work / ".gitignore").write_text("".join(f"{name}/\n" for name in sorted(CACHE_DIRS)))
    run_git("-c", "init.defaultBranch=main", "init", "-q", cwd=work)
    run_git("add", "--all", cwd=work)
    run_git("commit", "-q", "-m", "declared inputs", cwd=work)


def _run_group(driver: Path, name: str, lines: SimpleQueue[bytes | None]) -> int:
    """Run the control group `name` of `driver` in a private checkout, putting each line of its
    output on `lines`, then None. Its status: the group's own, 124 when it ran past `GROUP_SECONDS`
    and its process group was stopped, or 125 when it left processes running."""
    try:
        parent = _checkout_parent()
        with TemporaryDirectory(dir=parent, prefix=f"arta-{name}-") as directory:
            work = Path(directory)
            INPUTS.copy_to(ROOT, work)
            commit_inputs(work)
            # The gate admits the source checkout. Lake loads the private package and the
            # driver runs there, with the same TMPDIR even if the caller gave a relative path.
            gate = gate_command()
            command: list[str | Path] = [gate, "lake", "-d", work / "engine/runtime", "env", "env", "-C", work,
                                         sys.executable, driver, "--group", name]
            try:
                with Supervised(command, timeout=GROUP_SECONDS, cwd=ROOT, env={**os.environ, "TMPDIR": str(parent)},
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
                    assert child.stdout is not None
                    while line := child.stdout.readline():
                        lines.put(line)
                    return child.wait()
            except subprocess.TimeoutExpired:
                lines.put(f"control group {name} did not finish within {GROUP_SECONDS} s; "
                          "its process group was stopped\n".encode())
                return 124
            except ProcessesLeftRunning as error:
                lines.put(f"control group {name}: {error}\n".encode())
                return 125
    finally:
        lines.put(None)


def run_groups(driver: str, *groups: Callable[[Path], None]) -> None:
    """Keep dependent mutations in one group and report each group's output in source order.

    The gate's rule (engine/gate.py): a step takes one slot, or one slot per independent unit of
    substantial work, and never acquires a slot while holding one. Each group is such a unit, so
    outside a slot the groups take a slot each, in parallel; inside one they run in turn in it."""
    named = {group.__name__: group for group in groups}
    if not named or len(named) != len(groups):
        raise ValueError("expected distinct, nonempty control groups")
    slot = in_slot()
    if sys.argv[1:]:
        if len(sys.argv) != 3 or sys.argv[1] != "--group" or sys.argv[2] not in named:
            raise SystemExit(f"usage: {driver} [--group {'|'.join(named)}]")
        work = Path.cwd()
        if not slot or work.parent != _checkout_parent() or not work.name.startswith(f"arta-{sys.argv[2]}-"):
            raise SystemExit("run a control group in its private gated checkout")
        named[sys.argv[2]](work)
        return

    # A caller already in a slot must not run simultaneous Lean writers under that slot.
    with ThreadPoolExecutor(max_workers=1 if slot else len(groups)) as workers:
        jobs = []
        for name in named:
            lines: SimpleQueue[bytes | None] = SimpleQueue()
            jobs.append((lines, workers.submit(_run_group, Path(driver).resolve(), name, lines)))
        failure = 0
        for lines, job in jobs:
            while (line := lines.get()) is not None:
                sys.stdout.buffer.write(line)
                sys.stdout.buffer.flush()
            status = job.result()
            if status and not failure:
                failure = status if status > 0 else 128 - status
        if failure:
            raise SystemExit(failure)
