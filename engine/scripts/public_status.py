#!/usr/bin/env python3
"""Generate the four publication pages from the root of a public Arta checkout."""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Collection, Mapping, Sequence
import csv
from dataclasses import dataclass
from datetime import date, datetime, timezone
from enum import Enum
import hashlib
import os
from io import StringIO
from itertools import pairwise
from pathlib import Path
import re
import stat
import subprocess
import sys
from tempfile import mkstemp
from typing import Final, assert_never
from zipfile import BadZipFile

ENGINE = Path("engine")
STAMP = ENGINE / ".arta-revision"
REGRESSION = Path("validation/arta-engine/regression")
# Import the parser installed beside this command. A public export needs no private catalog.
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / REGRESSION))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from status_data import Coverage, VERDICTS, VERSION, Verdict, read_features, read_inventory, rows

PROTOTYPE = "v0.1.0"
PROTOTYPE_PATHS = ("checker", "examples", "metatheory", "semantics")
# The pages a publication may revise without a replay. Exact repository paths, compared as
# strings. Nothing else under PROTOTYPE_PATHS is documentation, whatever its name.
PROTOTYPE_DOCS: Final[frozenset[str]] = frozenset({
    "checker/README.md",
    "examples/README.md",
    "examples/bessel_6_26/README.md",
    "examples/linear_map_zero/README.md",
    "examples/norm_basic/README.md",
    "examples/ordered_degrees_independent/README.md",
    "examples/orthogonality_zero/README.md",
    "examples/orthonormal_length_dim/README.md",
    "examples/orthonormal_linIndep/README.md",
    "examples/parallelogram/README.md",
    "examples/pythagoras/README.md",
    "examples/scalar_neg_smul/README.md",
    "examples/zero_smul/README.md",
    "metatheory/README.md",
})
ABSENT: Final = "000000"  # Git mode: no entry
REGULAR: Final = "100644"  # Git mode: ordinary non-executable file
PATHSPEC_ENV: Final = (
    "GIT_LITERAL_PATHSPECS",
    "GIT_GLOB_PATHSPECS",
    "GIT_NOGLOB_PATHSPECS",
    "GIT_ICASE_PATHSPECS",
)
PATHSPEC_SPECIAL: Final = frozenset("*?[\\")
RAW_DIFF_HEADER: Final = re.compile(
    rb":([0-7]{6}) ([0-7]{6}) (?:[0-9a-f]{40} [0-9a-f]{40}|[0-9a-f]{64} [0-9a-f]{64}) [ADMT]"
)
REPLAY = ENGINE / "publication/prototype-replay.tsv"
REPLAY_COLUMNS = ("prototype revision", "prototype digest", "completed on", "exit")
INVENTORY = ENGINE / "publication/inventory.tsv"
RESULTS = ENGINE / "publication/results.tsv"
PUBLIC_COLUMNS = ("id", "engine commit", "component", "public", "observed on", "arta check")


def require_plain_pathspec(path: str) -> None:
    """Refuse pathspec-special characters so plain paths match literally without :(literal)."""
    if not path or path.startswith(":") or any(ch in PATHSPEC_SPECIAL for ch in path):
        raise ValueError(f"pathspec must be a plain path without magic or glob characters: {path!r}")


for _path in (*PROTOTYPE_PATHS, *PROTOTYPE_DOCS):
    require_plain_pathspec(_path)
for _doc in PROTOTYPE_DOCS:
    if _doc.split("/", 1)[0] not in PROTOTYPE_PATHS:
        raise ValueError(f"documentation path lies outside PROTOTYPE_PATHS: {_doc!r}")


@dataclass(frozen=True)
class TreeChange:
    """One record of `git diff --raw -z --no-renames`: a path and its mode on each side."""
    path: str
    old_mode: str
    new_mode: str


class PrototypeChange(Enum):
    NONE = "none"
    DOCUMENTATION = "documentation"
    CODE = "code"


def parse_raw_diff(raw: bytes) -> tuple[TreeChange, ...]:
    """Total parse of `git diff --raw -z --no-renames` output."""
    if not raw:
        return ()
    if not raw.endswith(b"\0"):
        raise ValueError("unexpected git diff --raw output: truncated record")
    fields = raw[:-1].split(b"\0")
    if len(fields) % 2:
        raise ValueError("unexpected git diff --raw output: unpaired record")
    changes: list[TreeChange] = []
    for index in range(0, len(fields), 2):
        header, raw_path = fields[index], fields[index + 1]
        match = RAW_DIFF_HEADER.fullmatch(header)
        if match is None or not raw_path:
            raise ValueError(f"unexpected git diff --raw record: {header!r}")
        changes.append(TreeChange(
            path=os.fsdecode(raw_path),
            old_mode=match[1].decode("ascii"),
            new_mode=match[2].decode("ascii"),
        ))
    return tuple(changes)


def is_documentation_entry(path: str, mode: str) -> bool:
    """The one definition of a documentation entry; the classifier and the masking use it."""
    return path in PROTOTYPE_DOCS and mode == REGULAR


def is_documentation(change: TreeChange) -> bool:
    return (is_documentation_entry(change.path, change.old_mode)
            and is_documentation_entry(change.path, change.new_mode))


def classify(changes: Sequence[TreeChange]) -> PrototypeChange:
    """NONE for no records, DOCUMENTATION when every record is documentation, CODE otherwise."""
    if not changes:
        return PrototypeChange.NONE
    if all(is_documentation(change) for change in changes):
        return PrototypeChange.DOCUMENTATION
    return PrototypeChange.CODE


def iso_date(value: str) -> date:
    day = date.fromisoformat(value)
    if day.isoformat() != value:
        raise ValueError(f"expected YYYY-MM-DD, got {value!r}")
    return day


@dataclass(frozen=True)
class Observation:
    component: Verdict
    public: Verdict

    @property
    def passed(self) -> bool:
        return self.component == self.public == Verdict.PASSED


@dataclass(frozen=True)
class Measurement:
    commit: str
    observed: date
    command_present: bool
    cases: dict[str, Observation]


def stamped_revision(*, committed: bool) -> str:
    stamp = STAMP.read_bytes()
    revision = stamp.decode("ascii").strip()
    if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", revision):
        raise ValueError(f"{STAMP} must contain the full exported commit")
    if committed and git_bytes("show", f"HEAD:{STAMP}") != stamp:
        raise ValueError(f"{STAMP} differs from its committed public snapshot")
    return revision


def measurement(path: Path, columns: tuple[str, ...], revision: str, cases: Collection[str]) -> Measurement:
    records = rows(path)
    if tuple(records[0]) != columns:
        raise ValueError(f"{path}: expected completed, commit-stamped X-2 results")
    observations: dict[str, Observation] = {}
    observed = iso_date(records[0]["observed on"])
    command = records[0]["arta check"]
    if command not in ("present", "absent"):
        raise ValueError(f"{path}: expected a measurement of the exported engine's command, got {command!r}")
    for row in records:
        key = row["id"]
        if key not in cases or key in observations:
            raise ValueError(f"{path}: unknown or duplicate case {key!r}")
        if row["engine commit"] != revision:
            raise ValueError(f"{path}: {key} commit {row['engine commit']!r} differs from exported commit {revision}")
        if (row["observed on"], row["arta check"]) != (observed.isoformat(), command):
            raise ValueError(f"{path}: inconsistent run metadata at {key}")
        try:
            result = Observation(Verdict(row["component"]), Verdict(row["public"]))
        except ValueError as error:
            raise ValueError(f"{path}: unknown verdict at {key}") from error
        if command == "absent" and result.public != Verdict.PENDING:
            raise ValueError(f"{path}: command absent with a public observation at {key}")
        observations[key] = result
    if missing := set(cases) - observations.keys():
        raise ValueError(f"{path}: missing catalog cases: {', '.join(sorted(missing))}")
    return Measurement(revision, observed, command == "present", observations)


def export_results(run: Measurement) -> bytes:
    """Project only the catalog ID, verdicts and measurement stamp into the public tree."""
    output = StringIO(newline="")
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(PUBLIC_COLUMNS)
    command = "present" if run.command_present else "absent"
    for key, observation in run.cases.items():
        writer.writerow((key, run.commit, observation.component, observation.public, run.observed, command))
    return output.getvalue().encode()


def git_bytes(*args: str) -> bytes:
    env = {key: value for key, value in os.environ.items() if key not in PATHSPEC_ENV}
    proc = subprocess.run(["git", *args], capture_output=True, env=env, timeout=30)
    if proc.returncode:
        raise ValueError(f"git {args[0]}: {proc.stderr.decode(errors='replace').strip()}")
    return proc.stdout


def git(*args: str) -> str:
    return git_bytes(*args).decode()


def prototype_change(base: str, tip: str) -> PrototypeChange:
    raw = git_bytes(
        "diff", "--raw", "-z", "--no-renames", "--no-abbrev",
        "--no-ext-diff", "--ignore-submodules=none", base, tip, "--", *PROTOTYPE_PATHS,
    )
    return classify(parse_raw_diff(raw))


def deleted_documentation() -> list[str]:
    raw = git_bytes("ls-files", "--deleted", "-z", "--", *sorted(PROTOTYPE_DOCS))
    return sorted({os.fsdecode(name) for name in raw.split(b"\0") if name})


def restore_documentation() -> None:
    """Restore any listed documentation paths missing from the working tree from HEAD."""
    deleted = deleted_documentation()
    if not deleted:
        return
    git_bytes("checkout", "HEAD", "--", *deleted)
    for path in deleted:
        print(f"restored {path}", flush=True)


def documentation_entries(revision: str) -> list[str]:
    """Return the sorted paths at revision that satisfy is_documentation_entry."""
    raw = git_bytes("ls-tree", "-z", revision, "--", *sorted(PROTOTYPE_DOCS))
    entries: list[str] = []
    for record in raw.split(b"\0"):
        if not record:
            continue
        metadata, raw_path = record.split(b"\t", 1)
        mode, kind, _oid = metadata.decode("ascii").split()
        path = os.fsdecode(raw_path)
        if kind == "blob" and is_documentation_entry(path, mode):
            entries.append(path)
    return sorted(entries)


def require_ancestor(repo: Path, revision: str, tip: str, diagnostic: str) -> None:
    # merge-base alone dereferences an annotated tag, which is a different object from the measured commit.
    try:
        if git("-C", str(repo), "cat-file", "-t", revision).strip() == "commit":
            git("-C", str(repo), "merge-base", "--is-ancestor", revision, tip)
            return
    except ValueError as error:
        raise ValueError(diagnostic) from error
    raise ValueError(diagnostic)


def prototype_digest(revision: str) -> str:
    """Hash the Git tree entries for every prototype input and verify the working copy matches."""
    if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", revision):
        raise ValueError("expected a full prototype revision")
    require_ancestor(Path("."), revision, "HEAD", f"publish as a descendant of the replayed prototype revision {revision}")
    if git_bytes("status", "--porcelain", "--untracked-files=normal", "--", *PROTOTYPE_PATHS):
        if deleted := deleted_documentation():
            joined = " ".join(deleted)
            raise ValueError(
                f"prototype documentation deleted from working copy: {', '.join(deleted)}; "
                f"run --replay-prototype or `git checkout HEAD -- {joined}` to restore"
            )
        raise ValueError(f"prototype working copy differs from replay revision {revision}")
    entries = git_bytes("ls-tree", "-z", revision, "--", *PROTOTYPE_PATHS)
    if not entries or prototype_change(revision, "HEAD") is PrototypeChange.CODE:
        raise ValueError(f"prototype code differs from replay revision {revision}")
    return hashlib.sha256(entries).hexdigest()


def record_replay() -> None:
    restore_documentation()
    # Later publication commits preserve the revision whose prototype bytes were replayed.
    revision = git("log", "-1", "--format=%H", "HEAD", "--", *PROTOTYPE_PATHS).strip()
    digest = prototype_digest(revision)
    checker = Path("checker/arta-check")
    entry = git("ls-tree", revision, "--", str(checker)).split()
    if (len(entry) != 4 or entry[:2] != ["100755", "blob"] or checker.is_symlink()
            or checker.read_bytes() != git_bytes("cat-file", "blob", entry[2])):
        raise ValueError("prototype replay requires the tracked executable checker/arta-check")
    masked = documentation_entries("HEAD")
    unlinked: list[str] = []
    replay_error: BaseException | None = None
    try:
        for path in masked:
            Path(path).unlink()
            unlinked.append(path)
        result = subprocess.run(["./arta-check"], cwd="checker", timeout=3 * 60 * 60)
        if result.returncode:
            replay_error = ValueError(f"prototype replay exited {result.returncode}")
    except BaseException as error:
        replay_error = error
        raise
    finally:
        if unlinked:
            created = [path for path in unlinked if os.path.lexists(path)]
            directories = [path for path in created if not os.path.islink(path) and os.path.isdir(path)]
            if directories:
                message = "the prototype replay left a directory at documentation path " + ", ".join(directories)
                if replay_error is not None:
                    raise ValueError(f"{message} (after {replay_error})") from replay_error
                raise ValueError(message)
            try:
                git_bytes("checkout", "HEAD", "--", *unlinked)
            except Exception as restore_error:
                if replay_error is not None:
                    raise ValueError(f"{restore_error} (after {replay_error})") from replay_error
                raise
            if created:
                message = "the prototype replay wrote documentation path " + ", ".join(created)
                if replay_error is not None:
                    raise ValueError(f"{message} (after {replay_error})") from replay_error
                raise ValueError(message)
    if replay_error is not None:
        raise replay_error
    if prototype_digest(revision) != digest:
        raise ValueError("prototype changed during replay")
    completed = datetime.now(timezone.utc).date().isoformat()
    REPLAY.parent.mkdir(parents=True, exist_ok=True)
    replace_bytes(REPLAY, ("\t".join(REPLAY_COLUMNS) + "\n" +
                           f"{revision}\t{digest}\t{completed}\t0\n").encode())


def replay_date(today: date) -> date:
    records = rows(REPLAY)
    if len(records) != 1 or tuple(records[0]) != REPLAY_COLUMNS:
        raise ValueError(f"{REPLAY}: expected one prototype replay attestation")
    record = records[0]
    if record["exit"] != "0" or record["prototype digest"] != prototype_digest(record["prototype revision"]):
        raise ValueError(f"{REPLAY}: expected a successful replay of these prototype bytes")
    completed = iso_date(record["completed on"])
    if completed > today:
        raise ValueError(f"{REPLAY}: prototype replay completion is in the future")
    return completed


@dataclass(frozen=True)
class History:
    current: str
    shipped: frozenset[str]
    lean_release: str
    changelog: str


def release_tags() -> dict[str, list[str]]:
    """Group release names by commit, resolving annotated tags."""
    tags: dict[str, list[str]] = {}
    for line in git("tag", "--list", "v*", "--format=%(refname:strip=2)%09%(*objectname)%09%(objectname)").splitlines():
        tag, peeled, direct = line.split("\t")
        if re.fullmatch(VERSION, tag):
            tags.setdefault(peeled or direct, []).append(tag)
    return tags


def history() -> History:
    # Only tags on this checkout's first-parent history count, so a later release
    # on another branch cannot ship a milestone here.
    tags = release_tags()
    # Each publication changes the exported commit or publishes new prototype bytes.
    # An editorial commit between publications has no changelog entry of its own.
    publications = set(git("log", "--first-parent", "--format=%H", f"{PROTOTYPE}..HEAD", "--",
                           str(STAMP), "engine/.compass-revision", *PROTOTYPE_PATHS).splitlines())
    published: dict[str, str] = {}
    sections: list[str] = []
    for line in git("log", "--first-parent", "--format=%H%x09%s", "HEAD").splitlines():
        commit, subject = line.split("\t", 1)
        releases = tags.get(commit, [])
        if len(releases) > 1:
            raise ValueError(f"ambiguous release tags on {commit}: {', '.join(releases)}")
        if releases:
            tag = releases[0]
            published[tag] = commit
            sections.extend(("", f"## {tag}", ""))
        if commit not in publications and PROTOTYPE not in releases:
            continue
        if not sections:
            sections.extend(("", "## Unreleased", ""))
        sections.append(f"- {subject}")
        if PROTOTYPE in releases:
            # Compare release snapshots so code committed ahead of the tag still counts.
            lean_release = next(
                (newer for (newer, tip), (_, base) in pairwise(published.items())
                 if prototype_change(base, tip) is PrototypeChange.CODE),
                PROTOTYPE,
            )
            return History(next(iter(published)), frozenset(published), lean_release,
                           "\n".join(["# Changelog", *sections, ""]))
    raise ValueError(f"public history must reach the prototype tag {PROTOTYPE}")


def table_parts(line: str) -> list[str]:
    """Split at unescaped Markdown pipes, retaining every byte between them."""
    parts = []
    start = 0
    for token in re.finditer(r"\\.|\|", line):
        if token[0] == "|":
            parts.append(line[start:token.start()])
            start = token.end()
    return [*parts, line[start:]]


def roadmap(text: str, shipped: frozenset[str], today: date) -> tuple[str, set[str]]:
    lines = text.splitlines(keepends=True)
    headers = []
    for i, line in enumerate(lines):
        if line.startswith("|"):
            fields = [part.strip().casefold() for part in table_parts(line)]
            if fields[1:3] == ["tag", "date"] and fields[-2:] == ["shipped", ""]:
                headers.append((i, len(fields)))
    if len(headers) != 1:
        raise ValueError("ROADMAP.md needs one milestone table with Tag, Date, …, Shipped")
    header, width = headers[0]
    start = header + 1
    separator = table_parts(lines[start]) if start < len(lines) else []
    if (len(separator) != width or separator[0] or separator[-1].strip()
            or not all(re.fullmatch(r":?-{3,}:?", cell.strip()) for cell in separator[1:-1])):
        raise ValueError("ROADMAP.md: malformed milestone table separator")
    planned: set[str] = set()
    for i in range(start + 1, len(lines)):
        if not lines[i].strip():
            break
        if not lines[i].startswith("|"):
            raise ValueError(f"ROADMAP.md:{i + 1}: expected a milestone row or a blank line after the table")
        cells = table_parts(lines[i])
        if len(cells) != width or cells[-1].strip():
            raise ValueError(f"ROADMAP.md:{i + 1}: milestone row differs from its column count")
        tag_match = re.fullmatch(rf"(`?)({VERSION})\1", cells[1].strip())
        if not tag_match or tag_match[2] in planned:
            raise ValueError(f"ROADMAP.md:{i + 1}: invalid or duplicate milestone")
        tag = tag_match[2]
        planned.add(tag)
        date_cell = cells[2].strip()
        if date_cell not in ("-", "—"):
            deadline = iso_date(date_cell)
            if deadline < today and tag not in shipped:
                raise ValueError(f"ROADMAP.md: {tag} was due {deadline} and is overdue")
        cells[-2] = " yes " if tag in shipped else " no "
        lines[i] = "|".join(cells)
    if PROTOTYPE not in planned:
        raise ValueError(f"ROADMAP.md: missing {PROTOTYPE} milestone")
    return "".join(lines), planned


def feature_rows(run: Measurement, planned: set[str], shipped: frozenset[str]) -> list[str]:
    path = ENGINE / "scripts/public-features.tsv"
    rendered = []
    for feature in read_features(path):
        name, tag, witnesses = feature.name, feature.milestone, feature.witnesses
        if tag not in planned:
            raise ValueError(f"{path}: incomplete, duplicate or unplanned feature {name!r} ({tag})")
        if unknown := set(witnesses) - run.cases.keys():
            raise ValueError(f"{path}: {name}: unknown catalog cases {', '.join(sorted(unknown))}")
        if unpassed := [key for key in dict.fromkeys(witnesses) if not run.cases[key].passed]:
            if tag in shipped:
                raise ValueError(
                    f"{path}: {name}: shipped milestone {tag} has witnesses that did not pass: {', '.join(unpassed)}"
                )
            result = "refused until " + tag
        else:
            result = "checked today"
        description = name.replace("|", r"\|")
        rendered.append(f"| {description} | {result} | {tag} | {' '.join(witnesses)} |")
    return rendered


def status(run: Measurement, inventory: dict[str, Coverage], summary: str, features: list[str], replay: date,
           releases: History) -> str:
    named_count = sum(case.named for case in inventory.values())
    submissions = sum(case.submissions for case in inventory.values())
    standalone_ids = sum(case.submissions > 0 for case in inventory.values())
    if releases.lean_release != PROTOTYPE:
        lean_line = (f"Arta Lean's latest release is {releases.lean_release}. "
                     f"The Arta Lean sources in this checkout were last replayed on {replay}.")
    else:
        match prototype_change(PROTOTYPE, "HEAD"):
            case PrototypeChange.NONE:
                lean_status = f"unchanged since {PROTOTYPE}"
            case PrototypeChange.DOCUMENTATION:
                lean_status = f"unchanged since {PROTOTYPE} apart from its documentation"
            case PrototypeChange.CODE:
                lean_status = f"changed since {PROTOTYPE}"
            case unreachable:
                assert_never(unreachable)
        lean_line = f"Arta Lean is {lean_status}, last replayed on {replay}."
    lean_checks = (
        "Arta Lean checks author files and the text of every published proof, running the Lean code it checks."
        if "v0.4.0" in releases.shipped
        else "Arta Lean checks the text of every published proof."
    )
    lines = [f"# {summary}", "", f"X-2 measured engine commit `{run.commit}` on {run.observed}.",
             "", lean_line,
             "", "## Promised features", "",
             "A feature is checked today when every witness passed at both the component and the public command.",
             "", "| Feature | Status | Milestone | X-2 witnesses |", "| --- | --- | --- | --- |", *features,
             "", f"## X-2 results ({len(run.cases)} cases)", "",
             f"The catalog includes {named_count} named cases and controls. "
             f"The standalone suite has {submissions} submissions across {standalone_ids} IDs.", "",
             "| Layer | " + " | ".join(s.capitalize() for s in VERDICTS) + " |", "| --- |" + " ---: |" * len(VERDICTS)]
    for label, counts in (("Component", Counter(o.component for o in run.cases.values())),
                          ("Public command", Counter(o.public for o in run.cases.values()))):
        lines.append(f"| {label} | " + " | ".join(str(counts[s]) for s in VERDICTS) + " |")
    lines.extend(("", "## Known limits", "",
                  f"{lean_checks} Checking a mathematical export "
                  "alone leaves the written sentences and their citations unchecked.", "",
                  "The Host laws are assumptions about Lean. As published they contradict one another, and the repair "
                  "is planned for v0.4.3. No verdict rests on them: a kernel checks every accepted proof.", ""))
    return "\n".join(lines)


def readme(text: str, block: str) -> str:
    begin = "<!-- BEGIN ARTA STATUS -->"
    end = "<!-- END ARTA STATUS -->"
    pattern = rf"(?ms)(^{begin}\r?\n).*?(^{end}(?=\r?$))"
    if text.count(begin) != 1 or text.count(end) != 1:
        raise ValueError("README.md needs exactly one pair of Arta status markers")
    rendered, count = re.subn(pattern, lambda m: m[1] + block + "\n" + m[2], text)
    if count != 1:
        raise ValueError("README.md: misplaced Arta status markers")
    return rendered


def pages(today: date) -> dict[Path, str]:
    inventory = read_inventory(INVENTORY)
    run = measurement(RESULTS, PUBLIC_COLUMNS, stamped_revision(committed=True), inventory.keys())
    releases = history()
    road, planned = roadmap(Path("ROADMAP.md").read_bytes().decode(), releases.shipped, today)
    features = feature_rows(run, planned, releases.shipped)
    summary = ("The engine provides `arta check`." if run.command_present else "The measured engine has no `arta check` yet.")
    block = f"**{releases.current}** · {summary} [Engine status](STATUS.md)"
    return {Path("STATUS.md"): status(run, inventory, summary, features, replay_date(today), releases),
            Path("CHANGELOG.md"): releases.changelog,
            Path("README.md"): readme(Path("README.md").read_bytes().decode(), block), Path("ROADMAP.md"): road}


# A page's new bytes wait beside it under this prefix until they are renamed over it (row 51).
STAGED: Final = ".status-gen-"


def stage_bytes(path: Path, data: bytes) -> Path:
    """DATA in a new file beside PATH, with PATH's mode, synced to disk before it is renamed."""
    descriptor, name = mkstemp(prefix=f"{STAGED}{path.name}.", dir=path.parent)
    staged = Path(name)
    try:
        with os.fdopen(descriptor, "wb") as output:
            output.write(data)
            output.flush()
            os.fchmod(output.fileno(), stat.S_IMODE(path.stat().st_mode) if path.exists() else 0o644)
            os.fsync(output.fileno())
    except BaseException:
        staged.unlink(missing_ok=True)
        raise
    return staged


def publish(staged: Mapping[Path, Path]) -> None:
    """Rename each staged file over its path, then sync each directory once, so that every name
    is durable after its rename. One that could not be renamed is removed."""
    pending = dict(staged)
    try:
        for path, source in staged.items():
            os.replace(source, path)
            del pending[path]
    finally:
        for source in pending.values():
            source.unlink(missing_ok=True)
    for directory in {path.parent for path in staged}:
        descriptor = os.open(directory, os.O_RDONLY)
        try:
            os.fsync(descriptor)
        finally:
            os.close(descriptor)


def leftovers(path: Path) -> list[Path]:
    """The staged files for PATH that a crash left beside it."""
    prefix = f"{STAGED}{path.name}."
    return sorted(entry for entry in path.parent.iterdir() if entry.name.startswith(prefix))


def remove_leftovers(paths: Collection[Path]) -> None:
    for left in (left for path in paths for left in leftovers(path)):
        left.unlink(missing_ok=True)


def replace_bytes(path: Path, data: bytes) -> None:
    """Replace PATH with DATA: a crash leaves the old bytes or the new, and perhaps a staged file,
    which the next replacement removes."""
    remove_leftovers((path,))
    publish({path: stage_bytes(path, data)})


def update_pages(*, check: bool) -> Collection[Path]:
    """Write every page that differs from its rendering, staging them all before renaming any, so a
    crash rarely leaves a mixed set; one that does leaves pages `--check` finds stale or staged
    files it refuses, and the next run renders and replaces them whole."""
    rendered = pages(datetime.now(timezone.utc).date())
    changed = {path: data for path, data in ((path, page.encode()) for path, page in rendered.items())
               if not (path.exists() and path.read_bytes() == data)}
    if check:
        left = [str(left) for path in rendered for left in leftovers(path)]
        problems = ([f"stale publication pages: {', '.join(map(str, changed))}"] if changed else []) + (
            [f"staged pages a crash left, which the next run removes: {', '.join(left)}"] if left else [])
        if problems:
            raise ValueError("; ".join(problems))
        return rendered.keys()
    remove_leftovers(rendered.keys())
    staged: dict[Path, Path] = {}
    try:
        for path, data in changed.items():
            staged[path] = stage_bytes(path, data)
    except BaseException:
        for source in staged.values():
            source.unlink(missing_ok=True)
        raise
    publish(staged)
    return rendered.keys()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true", help="compare every generated byte without writing")
    action.add_argument("--replay-prototype", action="store_true", help="run checker/arta-check and record its successful replay")
    opts = parser.parse_args()
    if opts.replay_prototype:
        record_replay()
    else:
        update_pages(check=opts.check)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, ImportError, BadZipFile, csv.Error, subprocess.TimeoutExpired) as error:
        sys.exit(str(error))
