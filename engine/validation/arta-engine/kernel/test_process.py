"""Inject operational outcomes at the subprocess boundary in a private test installation."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import platform
import shlex
import signal
import shutil
import subprocess
import sys
import tempfile
import time

from test_verdict import ROOT, check, checker_groups

if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from engine.gate import LineReader, run_supervised  # noqa: E402


def program(path: Path, source: str) -> None:
    path.write_text("#!/bin/sh\nset -eu\n" + source + "\n", encoding="utf-8")
    path.chmod(0o755)


def gone(pid: int) -> bool:
    """Whether `pid` has ended (and been reaped) within a few seconds."""
    deadline = time.monotonic() + 5
    while time.monotonic() < deadline:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return True
        time.sleep(0.01)
    return False


# Run PROGRAM with the raw environ entries in ENTRIES, one per line, which may lack `=`.
WITH_ENVIRON = r"""#include <stdio.h>
#include <string.h>
#include <unistd.h>
int main(int argc, char **argv) {
  static char entries[64][4096];
  char *envp[64];
  int n = 0;
  FILE *f = argc > 2 ? fopen(argv[1], "rb") : NULL;
  if (f == NULL) return 127;
  while (n < 63 && fgets(entries[n], sizeof entries[n], f) != NULL) {
    entries[n][strcspn(entries[n], "\n")] = '\0';
    envp[n] = entries[n];
    n++;
  }
  envp[n] = NULL;
  execve(argv[2], argv + 2, envp);
  perror("execve");
  return 127;
}
"""

# A stub checker that writes its raw environ to DUMP_PATH and reports verified acceptance.
DUMP_ENVIRON = r"""#include <stdio.h>
extern char **environ;
int main(void) {
  FILE *f = fopen(DUMP_PATH, "w");
  if (f == NULL) return 3;
  for (char **e = environ; *e != NULL; e++) fprintf(f, "%s\n", *e);
  if (fclose(f) != 0) return 3;
  puts(VERIFIED);
  return 0;
}
"""


def compiled(path: Path, source: str, *defines: str) -> None:
    """Build a C control program for this host. An interpreter's view of its environment drops
    the malformed entries these controls pass, so both ends of the environment control are C."""
    src = path.parent / f"{path.name}.c"
    src.write_text(source, encoding="utf-8")
    run_supervised(["cc", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", *defines, "-o", path, src],
                   check=True, timeout=120)


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("export", type=Path)
    args = p.parse_args()
    # The installation's path holds `=` and a space. Each checker's path must reach exec as one word
    # (passed through env, a path holding `=` would read as an assignment).
    with tempfile.TemporaryDirectory(prefix="arta=kernel ") as name:
        root = Path(name).resolve()
        bin_dir, tools = root / "bin", root / "toolchain/bin"
        bin_dir.mkdir()
        tools.mkdir(parents=True)
        binary = bin_dir / "arta-kernel"
        shutil.copy2(args.binary.resolve(), binary)
        # The positive con-agua on this export is always genuine, including under QEMU.
        shutil.copy2(args.binary.resolve().parent / "con-agua", bin_dir / "con-agua")
        shutil.copy2(args.binary.resolve().parent / "arta-exec", bin_dir / "arta-exec")
        profile = root / "cross-check"
        profile.write_text("con-ron\n", encoding="utf-8")
        target = root / "headings.json"
        target.write_text('[{"theorem":["KernelTest","first"]}]', encoding="utf-8")
        argv = [target, args.export.resolve(), args.export.resolve()]
        ron = bin_dir / "con-ron"
        leche = bin_dir / "con-leche"
        lake = tools / "lake"
        shutil.copy2(args.binary.resolve().parent / "foundation.ndjson", bin_dir / "foundation.ndjson")
        # Mutate a private copy after the independent installation pin was fixed.
        installed_foundation = bin_dir / "foundation.ndjson"
        pristine = installed_foundation.read_bytes()
        rows = pristine.splitlines(keepends=True)
        declaration_tags = {"def", "thm", "inductive", "opaque", "quot", "axiom"}
        removed = next(i for i, row in enumerate(rows) if declaration_tags.intersection(json.loads(row)))
        installed_foundation.chmod(0o644)
        installed_foundation.write_bytes(b"".join(rows[:removed] + rows[removed + 1:]))
        check(binary, argv, 2, "one foundation record dropped after hashing", "SHA-256 differs from the pin")
        # A pin names bytes, not what they say. The same foundation saved with a byte-order mark or
        # with CR LF line endings parses to the same records and is another file: it stops at the pin.
        returned = pristine.replace(b"\n", b"\r\n")
        assert len(returned) > len(pristine)
        for label, saved in (("a byte-order mark", b"\xef\xbb\xbf" + pristine), ("CR LF line endings", returned),
                             ("a mark and CR LF line endings", b"\xef\xbb\xbf" + returned)):
            installed_foundation.write_bytes(saved)
            check(binary, argv, 2, f"installed foundation saved with {label}",
                  "installed foundation SHA-256 differs from the pin")
        installed_foundation.write_bytes(pristine)

        export_count = sum(bool(declaration_tags.intersection(json.loads(row)))
                           for row in args.export.read_bytes().splitlines())
        assert export_count > 1
        for checker in (ron, leche):
            profile.write_text(checker.name + "\n", encoding="utf-8")
            program(checker, f"echo '{checker.name}: accepted {export_count - 1} declarations (--verified)'")
            check(binary, argv, 2, f"{checker.name} reports one fewer wire record",
                  f"checker {export_count - 1}, export {export_count}")
        profile.write_text("con-ron\n", encoding="utf-8")
        if platform.system() == "Linux":
            outer_net = shlex.quote(os.readlink("/proc/self/ns/net"))
            program(ron, f'test "$(readlink /proc/self/ns/net)" != {outer_net} || exit 3\n'
                         'if ( : >> "$3" ) 2>/dev/null; then exit 3; fi\n'
                         'test "$(which git)" = /usr/bin/git || exit 3\n'
                         'test ! -e /etc/passwd && test ! -e /etc/resolv.conf || exit 3\n'
                         'if ( : > /etc/alternatives/arta-write-test ) 2>/dev/null; then exit 3; fi\n'
                         "echo 'con-ron: rejected: application type mismatch (--verified)' >&2; exit 1")
            check(binary, argv, 1, "bubblewrap network namespace, snapshot and alternatives mounts",
                  "application type mismatch")
        for label, shell, code in (
            ("silent success", "exit 0", 2),
            ("unverified result", "echo 'con-ron: accepted 1 declarations (--trusted)'", 2),
            ("success text before crash", "echo 'con-ron: accepted 1 declarations (--verified)'; kill -TERM $$", 2),
            ("abnormal termination", "kill -KILL $$", 2),
            ("internal checker error", "exit 3", 2),
            ("resource reported as invalid",
             "echo 'con-ron: rejected: the kernel refused a `Nat` numeral because its size exceeds the maximum (--verified)' >&2; exit 1", 2),
            ("fuel reported as a decline", "echo 'con-ron: declined: resource limit: fuel exhausted (--verified)' >&2; exit 2", 2),
            ("mathematical veto", "echo 'con-ron: rejected: application type mismatch (--verified)' >&2; exit 1", 1),
            ("unknown checker status", "exit 76", 2),
            ("output limit", "head -c 270000 /dev/zero", 2),
            ("invalid UTF-8", "printf '\\377'", 2),
        ):
            program(ron, shell)
            check(binary, argv, code, label)
        program(ron, "echo 'con-ron: rejected: type mismatch in declaration (--verified)' >&2; exit 1")
        with open(os.devnull, "rb") as closed_for_writing:
            result = run_supervised([binary, *argv], stdout=closed_for_writing, stderr=subprocess.PIPE,
                                    timeout=30, recorded_groups=checker_groups(binary))
        assert result.returncode == 2 and b"type mismatch in declaration" in result.stderr, result
        print("Checked final output failure.", flush=True)
        program(leche, "echo 'INTERNAL PANIC: out of memory' >&2; exit 1")
        profile.write_text("con-leche\n", encoding="utf-8")
        check(binary, argv, 2, "Lean runtime allocation failure")
        profile.write_text("con-ron\n", encoding="utf-8")
        # A usable con-leche is present. A missing or broken configured con-ron must not be retried as con-leche.
        program(leche, "echo 'con-leche: accepted 1 declarations (--verified)'")
        ron.unlink()
        check(binary, argv, 2, "missing checker", "con-ron")
        invalid = args.export.resolve().with_name("invalid.ndjson")
        check(binary, [target, args.export.resolve(), invalid], 2,
              "checker loss retains the primary veto", "checker veto: con-agua")
        program(ron, 'test -z "${CON_LECHE_INMODEL:-}" || exit 3\n'
                     "echo 'con-ron: accepted 1 declarations (--verified)'")
        os.environ["CON_LECHE_INMODEL"] = "0"
        check(binary, argv, 2, "completed cross-check counts a different stream", "verified declaration count differs")
        malformed = root / "malformed.ndjson"
        header = b'{"meta":{"format":{"version":"3.1.0"}}}\n'
        for row, status, label, reason in (
            (b'{"in":1,"str":{"pre":1,"str":"cycle"}}', 1, "cycle in the submitted name table",
             "invalid backward reference 1"),
            (b"[" * 17 + b"]" * 17, 2, "submitted row exceeds the nesting limit",
             "comparator work allowance exhausted"),
        ):
            malformed.write_bytes(header + row + b"\n")
            report = check(binary, [target, args.export.resolve(), malformed], status, label, reason)
            assert b"Checking con-agua" not in report
        # The comparator reads the submitted file's own bytes, which are the bytes the checkers
        # read. A leading byte-order mark is not a record, and is refused before a checker runs.
        marked = root / "marked.ndjson"
        marked.write_bytes(b"\xef\xbb\xbf" + args.export.read_bytes())
        report = check(binary, [target, args.export.resolve(), marked], 1,
                       "submitted export saved with a byte-order mark", "malformed solution")
        assert b"Checking con-agua" not in report
        verified = f"con-ron: accepted {export_count} declarations (--verified)"
        program(ron, f'echo "{verified}"')
        program(lake, "echo 'Lean paranoid kernel accepts the solution'; exit 1")
        check(binary, argv, 0, "verified acceptance with a failing Lake installed", verified)
        program(lake, "exit 0")
        check(binary, argv, 0, "verified acceptance with a silent Lake installed", verified)
        # Registration precedes both real checker invocations, including the Linux bwrap launch.
        groups = root / "checker groups"
        supervised = {**os.environ, "ARTA_CHECKER_GROUP_DIR": str(groups)}
        missing = run_supervised([binary, *argv], env=supervised, capture_output=True, timeout=30)
        assert (missing.returncode, missing.stdout) == (2, b"no verdict\n"), missing
        assert b"cannot record checker group" in missing.stderr, missing
        groups.mkdir()
        registered = run_supervised([binary, *argv], env=supervised, capture_output=True, timeout=30)
        assert (registered.returncode, registered.stdout) == (0, b"accepted\n"), registered
        records = list(groups.iterdir())
        assert len(records) == 2, records
        for record in records:
            pid, start = record.read_text().split()
            assert int(pid) > 1 and record.name == f"{pid}.group" and start, record
        print("Checked registration before both checkers and failure to publish.", flush=True)
        if platform.system() == "Darwin":
            # A checker's environment is the driver's five pairs and nothing else, whatever
            # arta-kernel inherits: an entry without `=`, which neither libuv nor unsetenv can see,
            # a name that is not UTF-8, an empty name, a name given twice, and other
            # values for the fixed names. The driver starts from a raw envp, and the stub con-ron
            # writes its raw environ. A relative TMPDIR must not make the checkers' inputs, working
            # directory or HOME relative; the driver runs in the scratch
            # root, so its input directories stay there.
            seen = root / "checker.environ"
            with_environ = root / "with-environ"
            compiled(with_environ, WITH_ENVIRON)
            compiled(ron, DUMP_ENVIRON, f'-DDUMP_PATH="{seen}"', f'-DVERIFIED="{verified}"')
            toolchain = root / "toolchain"
            fixed = [f"PATH={toolchain}/bin:/usr/bin:/bin".encode(), f"LEAN_SYSROOT={toolchain}".encode(),
                     b"LEAN_NUM_THREADS=2", b"LEAN_ABORT_ON_PANIC=1"]
            envp = root / "envp"
            scratch = b"TMPDIR=" + os.fsencode(root)
            for label, inherited in (
                ("an entry without '='", [b"NOEQ_ARTA_PROBE", b"PATH=/evil/bin", b"HOME=/evil/home",
                                          b"LEAN_PATH=/evil/lean", b"LEAN_NUM_THREADS=64", b"DUP_ARTA=1",
                                          b"DUP_ARTA=2", b"TMPDIR=."]),
                ("a name that is not UTF-8 and an empty name", [b"ARTA_KERNEL_\xff=1", b"=EMPTY_NAME", scratch]),
            ):
                envp.write_bytes(b"".join(entry + b"\n" for entry in inherited))
                seen.unlink(missing_ok=True)
                result = run_supervised([with_environ, envp, binary, *argv], capture_output=True, timeout=600,
                                        cwd=root)
                assert (result.returncode, result.stdout) == (0, b"accepted\n"), (label, result)
                entries = seen.read_bytes().splitlines()
                assert entries[:4] == fixed and len(entries) == 5, (label, entries)
                assert entries[4].startswith(b"HOME=" + os.fsencode(root) + b"/"), (label, entries)
                print(f"Checked a checker's environment against {label}.", flush=True)
            # arta-exec's own contract: the pairs are the program's whole environment, whatever
            # arta-exec inherits, and a value may be anything, `--` included. A malformed command
            # line runs nothing and writes nothing to stdout.
            arta_exec = bin_dir / "arta-exec"
            # The kernel also inherits this file in the empty arta-exec environment control below.
            envp.write_bytes(b"NOEQ_ARTA_PROBE\nINHERITED=1\n" + scratch + b"\n")
            for pairs, environ in (([], []), (["A", "1", "B", "x=y"], [b"A=1", b"B=x=y"]),
                                   (["A", "--"], [b"A=--"]), (["A", ""], [b"A="])):
                seen.unlink(missing_ok=True)
                result = run_supervised([with_environ, envp, arta_exec, *pairs, "--", ron], capture_output=True,
                                        timeout=30)
                assert (result.returncode, result.stdout) == (0, f"{verified}\n".encode()), (pairs, result)
                assert seen.read_bytes().splitlines() == environ, (pairs, seen.read_bytes())
            for words, diagnostic in ((["A=B", "1", "--", ron], b"invalid variable name: A=B"),
                                      (["", "1", "--", ron], b"invalid variable name: \n"),
                                      (["A", "1", "A", "2", "--", ron], b"variable given twice: A"),
                                      (["A", "1", ron], b"usage"), (["A", "1", "--"], b"usage"),
                                      (["--", root / "missing"], b"cannot run")):
                seen.unlink(missing_ok=True)
                result = run_supervised([arta_exec, *words], capture_output=True, timeout=30)
                assert (result.returncode, result.stdout) == (127, b"") and diagnostic in result.stderr, (words, result)
                assert not seen.exists(), words
            print("Checked arta-exec's command line and environment.", flush=True)
            # arta-kernel starts arta-exec with an empty environment, so that nothing it inherits
            # reaches arta-exec's loader either. Without arta-exec no checker runs.
            real = root / "arta-exec"
            arta_exec.rename(real)
            started = root / "arta-exec.environ"
            compiled(arta_exec, DUMP_ENVIRON, f'-DDUMP_PATH="{started}"', '-DVERIFIED=""')
            result = run_supervised([with_environ, envp, binary, *argv], capture_output=True, timeout=600)
            assert (result.returncode, started.read_bytes()) == (2, b""), (result, started.read_bytes())
            print("Checked the environment arta-exec starts with.", flush=True)
            arta_exec.unlink()
            check(binary, argv, 2, "missing arta-exec")
            real.rename(arta_exec)
        program(ron, "exec /bin/sleep 12")
        check(binary, ["--timeout-ms", "2500", *argv], 2, "wall timeout", "con-ron timed out", timeout=12)
        # The two interruption controls signal arta-kernel itself, so they start it directly. Every
        # wait in them is bounded, and a failed one kills it before Popen's exit waits for it.
        if platform.system() == "Linux":
            with subprocess.Popen([binary, *argv], stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
                assert child.stderr is not None
                try:
                    lines = LineReader(child.stderr.fileno(), [str(binary), *map(str, argv)])
                    deadline = time.monotonic() + 10
                    while line := lines.readline(deadline):
                        if line == b"Checking con-ron\n":
                            break
                    else:
                        raise AssertionError("paranoid stage never started")
                    child.send_signal(signal.SIGTERM)
                    stdout, rest = child.communicate(timeout=10)
                except BaseException:
                    child.kill()
                    raise
                stderr = lines.take_all() + rest
                assert (child.returncode, stdout) == (2, b"no verdict\n") and b"interrupted" in stderr
            print("Checked Linux parent interruption.", flush=True)
        # Signal only the live parent. It must reap its validator even when that validator ignores TERM.
        if platform.system() == "Darwin":
            stage_pid = root / "stage.pid"
            program(ron, f'trap "" TERM\necho "$$" > "{stage_pid}"\nexec /bin/sleep 15')
            with subprocess.Popen([binary, *argv], stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
                try:
                    deadline = time.monotonic() + 5
                    while not stage_pid.exists() and time.monotonic() < deadline:
                        time.sleep(0.02)
                    if not stage_pid.exists():
                        raise AssertionError("test stage never started")
                    child.send_signal(signal.SIGTERM)
                    stdout, stderr = child.communicate(timeout=4)
                except BaseException:
                    child.kill()
                    raise
                assert (child.returncode, stdout) == (2, b"no verdict\n"), (stdout, stderr)
                assert b"interrupted" in stderr
                try:
                    os.kill(int(stage_pid.read_text()), 0)
                except ProcessLookupError:
                    pass
                else:
                    raise AssertionError("interrupted stage survived")
            print("Checked parent interruption and child cleanup.", flush=True)
            # The keeper sends TERM to this live kernel, which stops its checker. The killed-kernel
            # controls in regression/test_kernel_deadline.py exercise independent session cleanup.
            stage_pid.unlink()
            program(ron, f'trap "" TERM\necho "$$" > "{stage_pid}"\nexec /bin/sleep 60')
            try:
                check(binary, argv, 2, "a kernel run past its deadline", timeout=10)
            except subprocess.TimeoutExpired:
                pass
            else:
                raise AssertionError("the kernel run ended before its deadline")
            if not stage_pid.exists():
                raise AssertionError("the checker never started")
            if not gone(int(stage_pid.read_text())):
                raise AssertionError("the checker outlived its kernel run's deadline")
            print("Checked that a kernel run stopped at its deadline leaves no checker.", flush=True)
    print("Subprocess failure controls passed.", flush=True)


if __name__ == "__main__":
    main()
