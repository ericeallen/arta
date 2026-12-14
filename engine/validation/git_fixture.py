"""Run Git in a temporary repository, isolated from an outer repository's hook environment and from
user and system configuration. The tests and the published runtime controls make their repositories
with it."""

from __future__ import annotations

from collections.abc import Mapping
import os
from pathlib import Path
import subprocess
from typing import Final

DEFAULT_GIT_TIMEOUT: Final = 15.0

# Repository-local environment variables that Git exports to hooks (`git rev-parse --local-env-vars`),
# including legacy GIT_CONFIG and omitting GIT_CONFIG_PARAMETERS/GIT_CONFIG_COUNT so host/environment
# policy rewrites remain intact (matching Git's own other-repository rule).
GIT_LOCAL_ENV_VARS: Final[frozenset[str]] = frozenset(
    {
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_COMMON_DIR",
        "GIT_CONFIG",
        "GIT_DIR",
        "GIT_GRAFT_FILE",
        "GIT_IMPLICIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_INTERNAL_SUPER_PREFIX",
        "GIT_NO_REPLACE_OBJECTS",
        "GIT_OBJECT_DIRECTORY",
        "GIT_PREFIX",
        "GIT_REPLACE_REF_BASE",
        "GIT_SHALLOW_FILE",
        "GIT_WORK_TREE",
    }
)

ISOLATED_GIT_CONFIG: Final[tuple[str, ...]] = (
    "-c", "user.name=Test",
    "-c", "user.email=test@example.invalid",
    "-c", "commit.gpgsign=false",
    "-c", "tag.gpgsign=false",
    "-c", "tag.forceSignAnnotated=false",
    "-c", f"core.hooksPath={os.devnull}",
    "-c", f"core.excludesFile={os.devnull}",
    "-c", f"core.attributesFile={os.devnull}",
)


class GitCommandError(subprocess.CalledProcessError):
    """CalledProcessError whose string form includes captured Git stderr."""

    def __str__(self) -> str:
        base = super().__str__()
        detail = self.stderr
        if isinstance(detail, bytes):
            detail = detail.decode("utf-8", errors="replace")
        if isinstance(detail, str):
            detail = detail.strip()
        if detail:
            return f"{base}\n{detail}"
        return base


def isolated_git_env(
    base: Mapping[str, str] | None = None,
    *,
    ignore_config_files: bool = True,
) -> dict[str, str]:
    """Return a subprocess environment isolated from outer-repo Git hooks and user/system configs."""
    source = os.environ if base is None else base
    env = {key: value for key, value in source.items() if key not in GIT_LOCAL_ENV_VARS}
    if ignore_config_files:
        env["GIT_CONFIG_NOSYSTEM"] = "1"
        env["GIT_CONFIG_GLOBAL"] = os.devnull
    return env


def run_git(
    *args: str | os.PathLike[str],
    cwd: Path,
    timeout: float = DEFAULT_GIT_TIMEOUT,
    check: bool = True,
    env: Mapping[str, str] | None = None,
    ignore_config_files: bool = True,
) -> subprocess.CompletedProcess[str]:
    """Run Git in a fixture repository with isolated config, clean hook env, and a timeout."""
    completed = subprocess.run(
        ["git", *ISOLATED_GIT_CONFIG, *(os.fspath(arg) for arg in args)],
        cwd=cwd,
        env=isolated_git_env(env, ignore_config_files=ignore_config_files),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        check=False,
        timeout=timeout,
    )
    if check and completed.returncode != 0:
        raise GitCommandError(
            completed.returncode,
            completed.args,
            output=completed.stdout,
            stderr=completed.stderr,
        )
    return completed


def run_git_bytes(
    *args: str | os.PathLike[str],
    cwd: Path,
    timeout: float = DEFAULT_GIT_TIMEOUT,
    check: bool = True,
    env: Mapping[str, str] | None = None,
    ignore_config_files: bool = True,
) -> subprocess.CompletedProcess[bytes]:
    """Run Git returning raw stdout/stderr bytes, with isolated config, clean hook env, and a timeout."""
    completed = subprocess.run(
        ["git", *ISOLATED_GIT_CONFIG, *(os.fspath(arg) for arg in args)],
        cwd=cwd,
        env=isolated_git_env(env, ignore_config_files=ignore_config_files),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        check=False,
        timeout=timeout,
    )
    if check and completed.returncode != 0:
        raise GitCommandError(
            completed.returncode,
            completed.args,
            output=completed.stdout,
            stderr=completed.stderr,
        )
    return completed
