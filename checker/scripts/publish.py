"""Shared standard-library create-only file and tree publisher.

Independent of `scripts/render` and `scripts/period_rewriter`, using only the
Python standard library so it runs under `python3 -I` / `python3 -IB`.

Contract (a user's existing file is never replaced or deleted):
- Validate the entire batch before creating any directory or writing any byte.
- Hold a newly created private directory open without following links, confirm
  it is that directory and empty, claim the absent output directory exclusively
  (`renameatx_np(..., RENAME_EXCL)` on macOS / `renameat2(..., RENAME_NOREPLACE)`
  on Linux, or create directly with mode/empty verification where unavailable),
  confirm the binding, write every subdirectory and file exclusively through
  verified descriptors (`O_DIRECTORY | O_NOFOLLOW` and
  `O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW`), and re-verify the directory and
  parent bindings before reporting success.
- Preserve exact bytes and requested POSIX permission modes (`os.fchmod`).
- Never call `os.replace`, never delete or sweep any directory or file.
- On failure after creating an output directory or file, leave the partial
  output in place and name its path in the raised `PublishError`.
"""
from __future__ import annotations

from collections.abc import Callable, Sequence
import ctypes
import ctypes.util
from dataclasses import dataclass
import errno
import os
from pathlib import Path
import secrets
import stat
import sys


class PublishError(ValueError):
    """Raised when exclusive creation or batch preflight validation fails."""


@dataclass(frozen=True)
class FilePayload:
    """One file to create exclusively inside a newly created output directory."""

    rel_path: Path
    data: bytes
    mode: int | None = None


@dataclass(frozen=True)
class TreePublishResult:
    """Measured result of creating a new output directory tree exclusively."""

    out_dir: Path
    written_paths: tuple[Path, ...]
    written: int


@dataclass(frozen=True)
class FilePublishResult:
    """Measured result of creating a single new output file exclusively."""

    out_path: Path
    written: int = 1


def _close_quietly(fd: int) -> None:
    try:
        os.close(fd)
    except OSError:
        pass


def _write_all(fd: int, data: bytes) -> None:
    view = memoryview(data)
    written = 0
    total = len(view)
    while written < total:
        n = os.write(fd, view[written:])
        if n <= 0:
            raise OSError("short write: os.write returned 0 bytes")
        written += n


def _has_dot_segment(raw_path: str) -> bool:
    stripped = raw_path.rstrip("/")
    if not stripped:
        return True
    parts = stripped.split("/")
    return any(part in (".", "..") for part in parts if part)


def _validate_target_path(path: Path) -> tuple[Path, str]:
    raw = os.fspath(path)
    if not raw or "\x00" in raw:
        raise PublishError(f"refused: invalid output path {path!r}")
    stripped = raw.rstrip("/")
    if not stripped:
        raise PublishError(f"refused: output path {path} cannot be filesystem root")
    tail = stripped.rsplit("/", 1)[-1]
    if tail in ("", ".", ".."):
        raise PublishError(f"refused: output path {path} must name a concrete absent entry")
    if path == path.parent:
        raise PublishError(f"refused: output path {path} cannot be filesystem root")
    leaf = path.name
    if leaf in ("", ".", "..") or "/" in leaf or "\x00" in leaf:
        raise PublishError(f"refused: unsafe output name {leaf!r} in {path}")
    parent = path.parent if str(path.parent) else Path(".")
    return parent, leaf


def _validate_rel_path(rel_path: Path) -> tuple[str, ...]:
    raw = os.fspath(rel_path)
    if not raw or "\x00" in raw:
        raise PublishError(f"refused: empty or null-containing relative output path {rel_path!r}")
    if rel_path.is_absolute() or raw.startswith("/"):
        raise PublishError(f"refused: relative output path {rel_path} must not be absolute")
    if raw.endswith("/") or _has_dot_segment(raw):
        raise PublishError(f"refused: unsafe relative output path {rel_path!r}")
    parts = rel_path.parts
    if not parts:
        raise PublishError(f"refused: empty relative output path {rel_path!r}")
    for part in parts:
        if part in ("", ".", "..") or "/" in part or "\x00" in part:
            raise PublishError(f"refused: unsafe relative path segment {part!r} in {rel_path}")
    return parts


def _stat_identity(path: Path) -> tuple[int, int] | None:
    try:
        st = os.stat(path)
    except OSError:
        return None
    return (st.st_dev, st.st_ino)


def _ancestor_identities(path: Path) -> set[tuple[int, int]]:
    ids: set[tuple[int, int]] = set()
    candidates: list[Path] = [Path(os.path.abspath(str(path)))]
    try:
        resolved = path.resolve()
        if resolved != candidates[0]:
            candidates.append(resolved)
    except OSError:
        pass
    for start in candidates:
        cur = start
        while True:
            ident = _stat_identity(cur)
            if ident is not None:
                ids.add(ident)
            parent = cur.parent
            if parent == cur:
                break
            cur = parent
    return ids


def _check_disjoint_from_sources(target: Path, protected_sources: Sequence[Path]) -> None:
    if not protected_sources:
        return
    if target.is_symlink():
        raise PublishError(f"{target}: symlinks are refused in destination paths")
    target_id = _stat_identity(target)
    target_ancestors = _ancestor_identities(target)
    target_res = target.resolve()
    for src in protected_sources:
        if src.is_symlink():
            raise PublishError(f"{src}: symlinks are refused in source paths")
        src_id = _stat_identity(src)
        if src_id is not None and target_id is not None and src_id == target_id:
            raise PublishError(f"destination {target} overlaps source {src}; write to a separate destination")
        if src_id is not None and src_id in target_ancestors:
            raise PublishError(f"destination {target} overlaps source {src}; write to a separate destination")
        if target_id is not None and target_id in _ancestor_identities(src):
            raise PublishError(f"destination {target} overlaps source {src}; write to a separate destination")
        src_res = src.resolve()
        if src_res == target_res:
            raise PublishError(f"destination {target} overlaps source {src}; write to a separate destination")
        if src.is_dir():
            try:
                target_res.relative_to(src_res)
                raise PublishError(
                    f"destination {target} overlaps source {src}; write to a separate destination"
                )
            except ValueError:
                pass
            try:
                src_res.relative_to(target_res)
                raise PublishError(
                    f"destination {target} overlaps source {src}; write to a separate destination"
                )
            except ValueError:
                pass


def _open_existing_parent_dir(parent: Path, *, label: Path) -> tuple[int, os.stat_result]:
    flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0)
    try:
        parent_fd = os.open(parent, flags)
    except FileNotFoundError as exc:
        raise PublishError(
            f"{label}: parent directory {parent} does not exist"
        ) from exc
    except NotADirectoryError as exc:
        raise PublishError(
            f"{label}: parent path {parent} is not a directory"
        ) from exc
    except OSError as exc:
        raise PublishError(
            f"{label}: cannot open parent directory {parent}: {exc}"
        ) from exc
    try:
        parent_st = os.fstat(parent_fd)
        if not stat.S_ISDIR(parent_st.st_mode):
            raise PublishError(f"{label}: parent path {parent} is not a directory")
    except BaseException:
        _close_quietly(parent_fd)
        raise
    return parent_fd, parent_st


def _verify_parent_binding(parent: Path, expected_st: os.stat_result, *, label: Path) -> None:
    try:
        live_st = os.stat(parent)
    except OSError as exc:
        raise PublishError(
            f"{label}: parent directory {parent} disappeared or changed concurrently: {exc}"
        ) from exc
    if not os.path.samestat(live_st, expected_st):
        raise PublishError(
            f"{label}: parent directory {parent} moved or changed concurrently"
        )


def _assert_absent_at(parent_fd: int, leaf: str, *, label: Path) -> None:
    try:
        st = os.stat(leaf, dir_fd=parent_fd, follow_symlinks=False)
    except FileNotFoundError:
        return
    except OSError as exc:
        raise PublishError(f"{label}: cannot inspect destination: {exc}") from exc
    if stat.S_ISLNK(st.st_mode):
        raise PublishError(f"{label}: destination already exists as a symbolic link; refusing to overwrite")
    raise PublishError(f"{label}: destination already exists; refusing to overwrite")


_RENAME_EXCL_DARWIN = 0x00000004
_RENAME_NOREPLACE_LINUX = 1


def _current_umask() -> int:
    mask = os.umask(0o077)
    os.umask(mask)
    return mask


def _get_exclusive_rename() -> Callable[[int, str, str], None] | None:
    """Return an atomic non-replacing directory rename `(parent_fd, src, dst) -> None` when OS-supported."""
    if sys.platform == "darwin":
        lib_name = ctypes.util.find_library("c") or "libSystem.B.dylib"
        try:
            libc = ctypes.CDLL(lib_name, use_errno=True)
        except OSError:
            return None
        fn = getattr(libc, "renameatx_np", None)
        if fn is None:
            return None
        fn.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint]
        fn.restype = ctypes.c_int

        def _darwin_rename_excl(parent_fd: int, src_name: str, dst_name: str) -> None:
            ctypes.set_errno(0)
            rc = fn(parent_fd, os.fsencode(src_name), parent_fd, os.fsencode(dst_name), _RENAME_EXCL_DARWIN)
            if rc != 0:
                err = ctypes.get_errno()
                raise OSError(err, os.strerror(err), src_name, None, dst_name)

        return _darwin_rename_excl

    if sys.platform.startswith("linux"):
        lib_name = ctypes.util.find_library("c") or "libc.so.6"
        try:
            libc = ctypes.CDLL(lib_name, use_errno=True)
        except OSError:
            return None
        fn = getattr(libc, "renameat2", None)
        if fn is None:
            return None
        fn.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint]
        fn.restype = ctypes.c_int

        def _linux_rename_excl(parent_fd: int, src_name: str, dst_name: str) -> None:
            ctypes.set_errno(0)
            rc = fn(parent_fd, os.fsencode(src_name), parent_fd, os.fsencode(dst_name), _RENAME_NOREPLACE_LINUX)
            if rc != 0:
                err = ctypes.get_errno()
                raise OSError(err, os.strerror(err), src_name, None, dst_name)

        return _linux_rename_excl

    return None


def _mkdir_private_stage(parent_fd: int, *, label: Path) -> str:
    """Create a fresh private 0o700 directory inside `parent_fd` with an unguessable name."""
    for _ in range(16):
        stage_name = f".arta-publish-{secrets.token_hex(12)}"
        try:
            os.mkdir(stage_name, 0o700, dir_fd=parent_fd)
            os.fsync(parent_fd)
            return stage_name
        except FileExistsError:
            continue
        except OSError as exc:
            raise PublishError(f"{label}: cannot create private staging directory: {exc}") from exc
    raise PublishError(f"{label}: could not allocate a fresh private staging directory")


def _verify_dir_binding(
    dir_fd: int,
    dir_st: os.stat_result,
    parent_fd: int,
    entry_name: str,
    parent_st: os.stat_result,
    *,
    label: Path,
) -> None:
    """Confirm `(parent_fd, entry_name)` still names `dir_fd` (not a symlink/substitute) and `..` is `parent_fd`."""
    try:
        entry_st = os.stat(entry_name, dir_fd=parent_fd, follow_symlinks=False)
    except OSError as exc:
        raise PublishError(f"{label}: output directory disappeared or changed concurrently: {exc}") from exc
    if stat.S_ISLNK(entry_st.st_mode):
        raise PublishError(f"{label}: output directory became a symbolic link")
    if not stat.S_ISDIR(entry_st.st_mode) or not os.path.samestat(dir_st, entry_st):
        raise PublishError(f"{label}: output directory was replaced concurrently")
    try:
        dotdot_st = os.stat("..", dir_fd=dir_fd, follow_symlinks=False)
    except OSError as exc:
        raise PublishError(f"{label}: cannot verify parent link of output directory: {exc}") from exc
    if not os.path.samestat(dotdot_st, parent_st):
        raise PublishError(f"{label}: output directory is no longer bound under its expected parent")


def _verify_new_empty_dir(
    dir_fd: int,
    parent_fd: int,
    entry_name: str,
    parent_st: os.stat_result,
    *,
    expected_mode: int,
    label: Path,
) -> os.stat_result:
    """Confirm `dir_fd` is the exact private directory just created under `parent_fd` and is empty."""
    try:
        dir_st = os.fstat(dir_fd)
    except OSError as exc:
        raise PublishError(f"{label}: cannot inspect created directory: {exc}") from exc
    if not stat.S_ISDIR(dir_st.st_mode):
        raise PublishError(f"{label}: created entry is not a directory")
    if hasattr(os, "geteuid") and dir_st.st_uid != os.geteuid():
        raise PublishError(f"{label}: created directory is owned by another user")
    actual_mode = stat.S_IMODE(dir_st.st_mode) & ~stat.S_ISGID
    if actual_mode != expected_mode:
        raise PublishError(
            f"{label}: created directory mode 0o{actual_mode:03o} does not match expected "
            f"0o{expected_mode:03o}; directory may have been swapped"
        )
    _verify_dir_binding(dir_fd, dir_st, parent_fd, entry_name, parent_st, label=label)
    try:
        entries = os.listdir(dir_fd)
    except OSError as exc:
        raise PublishError(f"{label}: cannot list created directory: {exc}") from exc
    if entries:
        raise PublishError(
            f"{label}: newly created directory is not empty ({len(entries)} existing entries); refusing to write"
        )
    return dir_st


def _open_contained_subdir(
    root_fd: int,
    root_st: os.stat_result,
    rel_parts: Sequence[str],
    *,
    root_label: Path,
    created_subdirs: dict[tuple[str, ...], os.stat_result],
    private_mode: int,
    final_mode: int,
) -> int:
    """Walk or create `rel_parts` strictly under `root_fd`, verifying every subdir is owned and empty when created."""
    dir_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    cur_fd = os.dup(root_fd)
    cur_st = root_st
    walked: list[str] = []
    try:
        for part in rel_parts:
            if part in ("", ".", "..") or "/" in part or "\x00" in part:
                raise PublishError(f"refused: unsafe relative output segment {part!r} under {root_label}")
            walked.append(part)
            prefix = tuple(walked)
            display = root_label.joinpath(*walked)
            expected_st = created_subdirs.get(prefix)
            if expected_st is not None:
                try:
                    next_fd = os.open(part, dir_flags, dir_fd=cur_fd)
                except OSError as exc:
                    if exc.errno == errno.ELOOP:
                        raise PublishError(f"refused: output subdirectory {display} is a symbolic link") from exc
                    raise PublishError(f"cannot inspect output directory {display}: {exc}") from exc
                try:
                    next_st = os.fstat(next_fd)
                    if not os.path.samestat(next_st, expected_st):
                        raise PublishError(f"refused: output subdirectory {display} was replaced concurrently")
                    _verify_dir_binding(next_fd, next_st, cur_fd, part, cur_st, label=display)
                except BaseException:
                    _close_quietly(next_fd)
                    raise
            else:
                try:
                    os.mkdir(part, 0o700, dir_fd=cur_fd)
                except FileExistsError as exc:
                    raise PublishError(
                        f"refused: output subdirectory {display} appeared concurrently"
                    ) from exc
                except OSError as exc:
                    raise PublishError(f"cannot create output directory {display}: {exc}") from exc
                os.fsync(cur_fd)
                try:
                    next_fd = os.open(part, dir_flags, dir_fd=cur_fd)
                except OSError as exc:
                    if exc.errno == errno.ELOOP:
                        raise PublishError(f"refused: output subdirectory {display} is a symbolic link") from exc
                    raise PublishError(f"cannot open output directory {display}: {exc}") from exc
                try:
                    next_st = _verify_new_empty_dir(
                        next_fd, cur_fd, part, cur_st, expected_mode=private_mode, label=display
                    )
                    os.fchmod(next_fd, final_mode | (next_st.st_mode & stat.S_ISGID))
                    next_st = os.fstat(next_fd)
                    created_subdirs[prefix] = next_st
                except BaseException:
                    _close_quietly(next_fd)
                    raise
                os.fsync(cur_fd)
            os.close(cur_fd)
            cur_fd = next_fd
            cur_st = next_st
    except BaseException:
        _close_quietly(cur_fd)
        raise
    return cur_fd


def _create_file_exclusive_at(
    dir_fd: int,
    leaf: str,
    data: bytes,
    *,
    mode: int | None,
    label: Path,
) -> os.stat_result:
    """Create `leaf` exclusively under `dir_fd`, write exact bytes, apply mode, and fsync."""
    open_flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    open_mode = 0o600 if mode is not None else 0o666
    try:
        leaf_fd = os.open(leaf, open_flags, open_mode, dir_fd=dir_fd)
    except FileExistsError as exc:
        raise PublishError(f"{label}: destination already exists; refusing to overwrite") from exc
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise PublishError(f"{label}: destination is a symbolic link; refusing to overwrite") from exc
        raise PublishError(f"{label}: cannot create output file exclusively: {exc}") from exc

    try:
        _write_all(leaf_fd, data)
        if mode is not None:
            os.fchmod(leaf_fd, stat.S_IMODE(mode))
        os.fsync(leaf_fd)
        leaf_st = os.fstat(leaf_fd)
    except OSError as exc:
        raise PublishError(
            f"{label}: failed while writing; partial file left in place at {label}: {exc}"
        ) from exc
    finally:
        _close_quietly(leaf_fd)
    try:
        os.fsync(dir_fd)
    except OSError as exc:
        raise PublishError(f"{label}: failed to sync parent directory: {exc}") from exc
    return leaf_st


def _validate_tree_payloads(
    files: Sequence[FilePayload],
) -> list[tuple[tuple[str, ...], bytes, int | None]]:
    validated: list[tuple[tuple[str, ...], bytes, int | None]] = []
    seen_files: set[tuple[str, ...]] = set()
    seen_dirs: set[tuple[str, ...]] = set()
    for item in files:
        if not isinstance(item.data, bytes):
            raise PublishError(f"{item.rel_path}: payload data must be bytes")
        if item.mode is not None and (not isinstance(item.mode, int) or isinstance(item.mode, bool)):
            raise PublishError(f"{item.rel_path}: invalid file mode {item.mode!r}")
        parts = _validate_rel_path(item.rel_path)
        if parts in seen_files:
            raise PublishError(f"{item.rel_path}: duplicate relative output path in batch")
        seen_files.add(parts)
        for depth in range(1, len(parts)):
            seen_dirs.add(parts[:depth])
        validated.append((parts, item.data, item.mode))

    overlap = seen_files & seen_dirs
    if overlap:
        first = sorted(overlap)[0]
        raise PublishError(
            f"{Path(*first)}: relative path conflicts as both file and parent directory in batch"
        )
    return validated


def preflight_absent_path(
    target: Path,
    *,
    protected_sources: Sequence[Path] = (),
) -> None:
    """Verify `target` is valid, disjoint from sources, its parent exists, and `target` does not exist."""
    parent, leaf = _validate_target_path(target)
    _check_disjoint_from_sources(target, protected_sources)
    parent_fd, _ = _open_existing_parent_dir(parent, label=target)
    try:
        _assert_absent_at(parent_fd, leaf, label=target)
    finally:
        _close_quietly(parent_fd)


def preflight_new_file(
    out_path: Path,
    *,
    protected_sources: Sequence[Path] = (),
) -> None:
    """Validate a single-file create-only destination before any write."""
    preflight_absent_path(out_path, protected_sources=protected_sources)


def preflight_new_tree(
    out_dir: Path,
    rel_paths: Sequence[Path],
    *,
    protected_sources: Sequence[Path] = (),
) -> None:
    """Validate an output directory and every relative file path in a tree batch before any write."""
    preflight_absent_path(out_dir, protected_sources=protected_sources)
    seen_files: set[tuple[str, ...]] = set()
    seen_dirs: set[tuple[str, ...]] = set()
    for rel_path in rel_paths:
        parts = _validate_rel_path(rel_path)
        if parts in seen_files:
            raise PublishError(f"{rel_path}: duplicate relative output path in batch")
        seen_files.add(parts)
        for depth in range(1, len(parts)):
            seen_dirs.add(parts[:depth])
    overlap = seen_files & seen_dirs
    if overlap:
        first = sorted(overlap)[0]
        raise PublishError(
            f"{Path(*first)}: relative path conflicts as both file and parent directory in batch"
        )


def publish_new_file(
    out_path: Path,
    data: bytes,
    *,
    mode: int | None = None,
    protected_sources: Sequence[Path] = (),
) -> FilePublishResult:
    """Create a single new output file exclusively without replacing or deleting anything."""
    if not isinstance(data, bytes):
        raise PublishError(f"{out_path}: payload data must be bytes")
    if mode is not None and (not isinstance(mode, int) or isinstance(mode, bool)):
        raise PublishError(f"{out_path}: invalid file mode {mode!r}")
    parent, leaf = _validate_target_path(out_path)
    _check_disjoint_from_sources(out_path, protected_sources)

    parent_fd, parent_st = _open_existing_parent_dir(parent, label=out_path)
    try:
        _assert_absent_at(parent_fd, leaf, label=out_path)
        _verify_parent_binding(parent, parent_st, label=out_path)
        leaf_st = _create_file_exclusive_at(parent_fd, leaf, data, mode=mode, label=out_path)
        try:
            entry_st = os.stat(leaf, dir_fd=parent_fd, follow_symlinks=False)
        except OSError as exc:
            raise PublishError(
                f"{out_path}: created file disappeared or changed concurrently: {exc}"
            ) from exc
        if not os.path.samestat(leaf_st, entry_st):
            raise PublishError(f"{out_path}: created file was replaced concurrently")
        _verify_parent_binding(parent, parent_st, label=out_path)
    finally:
        _close_quietly(parent_fd)
    return FilePublishResult(out_path=out_path, written=1)


def publish_new_tree(
    out_dir: Path,
    files: Sequence[FilePayload],
    *,
    protected_sources: Sequence[Path] = (),
) -> TreePublishResult:
    """Validate the whole batch, hold a verified empty directory open, claim `out_dir` exclusively, and write through it.

    Replaces nothing anywhere and deletes nothing on failure; if writing fails after `out_dir`
    is claimed, the partial directory is left in place and named in the raised `PublishError`.
    """
    parent, out_name = _validate_target_path(out_dir)
    validated = _validate_tree_payloads(files)
    _check_disjoint_from_sources(out_dir, protected_sources)

    umask = _current_umask()
    private_mode = 0o700 & ~umask
    final_mode = 0o777 & ~umask

    parent_fd, parent_st = _open_existing_parent_dir(parent, label=out_dir)
    out_fd: int | None = None
    created_dir = False
    written_paths: list[Path] = []
    try:
        _assert_absent_at(parent_fd, out_name, label=out_dir)
        _verify_parent_binding(parent, parent_st, label=out_dir)

        dir_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
        excl_rename = _get_exclusive_rename()

        if excl_rename is not None:
            stage_name = _mkdir_private_stage(parent_fd, label=out_dir)
            stage_path = parent / stage_name
            try:
                out_fd = os.open(stage_name, dir_flags, dir_fd=parent_fd)
            except OSError as exc:
                if exc.errno == errno.ELOOP:
                    raise PublishError(
                        f"{out_dir}: staging directory {stage_path} became a symbolic link"
                    ) from exc
                raise PublishError(
                    f"{out_dir}: cannot open created staging directory {stage_path}: {exc}"
                ) from exc

            out_st = _verify_new_empty_dir(
                out_fd,
                parent_fd,
                stage_name,
                parent_st,
                expected_mode=private_mode,
                label=stage_path,
            )
            _verify_parent_binding(parent, parent_st, label=out_dir)

            try:
                excl_rename(parent_fd, stage_name, out_name)
            except FileExistsError as exc:
                raise PublishError(
                    f"{out_dir}: output directory already exists; refusing to overwrite "
                    f"(empty staging directory left at {stage_path})"
                ) from exc
            except OSError as exc:
                raise PublishError(
                    f"{out_dir}: cannot claim output directory exclusively "
                    f"(staging directory left at {stage_path}): {exc}"
                ) from exc
            created_dir = True
            os.fsync(parent_fd)

            _verify_dir_binding(out_fd, out_st, parent_fd, out_name, parent_st, label=out_dir)
            if os.listdir(out_fd):
                raise PublishError(
                    f"{out_dir}: newly claimed output directory is not empty; "
                    f"partial output directory left in place at {out_dir}"
                )
            _verify_parent_binding(parent, parent_st, label=out_dir)
        else:
            try:
                os.mkdir(out_name, 0o700, dir_fd=parent_fd)
            except FileExistsError as exc:
                raise PublishError(
                    f"{out_dir}: output directory already exists; refusing to overwrite"
                ) from exc
            except OSError as exc:
                raise PublishError(f"{out_dir}: cannot create output directory: {exc}") from exc
            created_dir = True
            os.fsync(parent_fd)

            try:
                out_fd = os.open(out_name, dir_flags, dir_fd=parent_fd)
            except OSError as exc:
                if exc.errno == errno.ELOOP:
                    raise PublishError(
                        f"{out_dir}: output directory became a symbolic link; partial output directory left in place at {out_dir}"
                    ) from exc
                raise PublishError(
                    f"{out_dir}: cannot open created output directory; partial output directory left in place at {out_dir}: {exc}"
                ) from exc

            out_st = _verify_new_empty_dir(
                out_fd,
                parent_fd,
                out_name,
                parent_st,
                expected_mode=private_mode,
                label=out_dir,
            )
            _verify_parent_binding(parent, parent_st, label=out_dir)

        created_subdirs: dict[tuple[str, ...], os.stat_result] = {}
        for parts, data, mode in validated:
            sub_fd = _open_contained_subdir(
                out_fd,
                out_st,
                parts[:-1],
                root_label=out_dir,
                created_subdirs=created_subdirs,
                private_mode=private_mode,
                final_mode=final_mode,
            )
            try:
                file_label = out_dir.joinpath(*parts)
                _create_file_exclusive_at(sub_fd, parts[-1], data, mode=mode, label=file_label)
                written_paths.append(file_label)
            finally:
                _close_quietly(sub_fd)

        os.fchmod(out_fd, final_mode | (out_st.st_mode & stat.S_ISGID))
        os.fsync(out_fd)
        os.fsync(parent_fd)
        _verify_dir_binding(out_fd, out_st, parent_fd, out_name, parent_st, label=out_dir)
        _verify_parent_binding(parent, parent_st, label=out_dir)
    except PublishError as exc:
        if created_dir and str(out_dir) not in str(exc):
            raise PublishError(
                f"failed while writing to {out_dir}; partial output directory left in place at {out_dir}: {exc}"
            ) from exc
        if created_dir and "partial output directory left in place" not in str(exc):
            raise PublishError(
                f"{exc}; partial output directory left in place at {out_dir}"
            ) from exc
        raise
    except OSError as exc:
        if created_dir:
            raise PublishError(
                f"failed while writing to {out_dir}; partial output directory left in place at {out_dir}: {exc}"
            ) from exc
        raise PublishError(f"{out_dir}: filesystem error: {exc}") from exc
    finally:
        if out_fd is not None:
            _close_quietly(out_fd)
        _close_quietly(parent_fd)

    return TreePublishResult(
        out_dir=out_dir,
        written_paths=tuple(written_paths),
        written=len(written_paths),
    )
