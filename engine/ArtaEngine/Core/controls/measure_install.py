"""Measure the native Ch6A control, excluding compilation and the shell running the suite."""
import os
import sys


def main() -> int:
    pid = os.posix_spawn(sys.argv[1], sys.argv[1:], os.environ)
    _, status, usage = os.wait4(pid, 0)
    peak = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    if peak <= 0:
        raise RuntimeError("the operating system did not report peak resident size")
    print(f"Native installation process peak RSS {peak} bytes ({peak / 2**20:.2f} MiB)", flush=True)
    code = os.waitstatus_to_exitcode(status)
    return code if code >= 0 else 128 - code


if __name__ == "__main__":
    sys.exit(main())
