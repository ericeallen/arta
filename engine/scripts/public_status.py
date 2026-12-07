#!/usr/bin/env python3
"""Generate the four publication pages from the root of a public Arta checkout."""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Callable, Collection, Iterator
import csv
from dataclasses import dataclass
from datetime import date, datetime, timezone
import hashlib
import json
import os
from io import StringIO
from pathlib import Path
import re
import stat
import subprocess
import sys
from tempfile import NamedTemporaryFile
from zipfile import BadZipFile

ENGINE = Path("engine")
STAMP = ENGINE / ".arta-revision"
REGRESSION = Path("validation/arta-engine/regression")
# Import the parser installed beside this command. A public export needs no private catalog.
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / REGRESSION))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from status_data import Coverage, VERDICTS, Verdict, inventory_bytes, read_inventory, rows

VERSION = r"v(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)"
PROTOTYPE = "v0.1.0"
PROTOTYPE_PATHS = ("checker", "examples", "metatheory", "semantics")
REPLAY = ENGINE / "publication/prototype-replay.tsv"
REPLAY_COLUMNS = ("prototype revision", "prototype digest", "completed on", "exit")
INVENTORY = ENGINE / "publication/inventory.tsv"
RESULTS = ENGINE / "publication/results.tsv"
PUBLIC_COLUMNS = ("id", "engine commit", "component", "public", "observed on", "arta check")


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
    proc = subprocess.run(["git", *args], capture_output=True, timeout=30)
    if proc.returncode:
        raise ValueError(f"git {args[0]}: {proc.stderr.decode(errors='replace').strip()}")
    return proc.stdout


def git(*args: str) -> str:
    return git_bytes(*args).decode()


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
    entries = git_bytes("ls-tree", "-z", revision, "--", *PROTOTYPE_PATHS)
    if not entries or git("diff", "--name-only", revision, "HEAD", "--", *PROTOTYPE_PATHS) or git(
            "status", "--porcelain", "--untracked-files=normal", "--", *PROTOTYPE_PATHS):
        raise ValueError(f"prototype sources differ from replay revision {revision}")
    return hashlib.sha256(entries).hexdigest()


def record_replay() -> None:
    # Later publication commits preserve the revision whose prototype bytes were replayed.
    revision = git("log", "-1", "--format=%H", "HEAD", "--", *PROTOTYPE_PATHS).strip()
    digest = prototype_digest(revision)
    checker = Path("checker/arta-check")
    entry = git("ls-tree", revision, "--", str(checker)).split()
    if (len(entry) != 4 or entry[:2] != ["100755", "blob"] or checker.is_symlink()
            or checker.read_bytes() != git_bytes("cat-file", "blob", entry[2])):
        raise ValueError("prototype replay requires the tracked executable checker/arta-check")
    result = subprocess.run(["./arta-check"], cwd="checker", timeout=3 * 60 * 60)
    if result.returncode:
        raise ValueError(f"prototype replay exited {result.returncode}")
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
    changelog: str


def history() -> History:
    # Resolve annotated tags to commits. Only tags on this checkout's first-parent
    # history count, so a later release on another branch cannot ship a milestone here.
    tags: dict[str, list[str]] = {}
    for line in git("tag", "--list", "v*", "--format=%(refname:strip=2)%09%(*objectname)%09%(objectname)").splitlines():
        tag, peeled, direct = line.split("\t")
        if re.fullmatch(VERSION, tag):
            tags.setdefault(peeled or direct, []).append(tag)

    # Each publication changes the exported commit or publishes new prototype bytes.
    # An editorial commit between publications has no changelog entry of its own.
    publications = set(git("log", "--first-parent", "--format=%H", f"{PROTOTYPE}..HEAD", "--",
                           str(STAMP), "engine/.compass-revision", *PROTOTYPE_PATHS).splitlines())
    published: set[str] = set()
    current = ""
    sections: list[str] = []
    for line in git("log", "--first-parent", "--format=%H%x09%s", "HEAD").splitlines():
        commit, subject = line.split("\t", 1)
        releases = tags.get(commit, [])
        if len(releases) > 1:
            raise ValueError(f"ambiguous release tags on {commit}: {', '.join(releases)}")
        if releases:
            tag = releases[0]
            published.add(tag)
            current = current or tag
            sections.extend(("", f"## {tag}", ""))
        if commit not in publications and PROTOTYPE not in releases:
            continue
        if not sections:
            sections.extend(("", "## Unreleased", ""))
        sections.append(f"- {subject}")
        if PROTOTYPE in releases:
            return History(current, frozenset(published), "\n".join(["# Changelog", *sections, ""]))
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
        deadline = iso_date(cells[2].strip())
        if deadline < today and tag not in shipped:
            raise ValueError(f"ROADMAP.md: {tag} was due {deadline} and is overdue")
        cells[-2] = " yes " if tag in shipped else " no "
        lines[i] = "|".join(cells)
    if PROTOTYPE not in planned:
        raise ValueError(f"ROADMAP.md: missing {PROTOTYPE} milestone")
    return "".join(lines), planned


def feature_rows(run: Measurement, planned: set[str]) -> list[str]:
    path = ENGINE / "scripts/public-features.tsv"
    features = rows(path)
    if tuple(features[0]) != ("feature", "milestone", "witnesses"):
        raise ValueError(f"{path}: expected feature, milestone and witnesses")
    seen: set[str] = set()
    rendered = []
    for feature in features:
        name, tag, witnesses = feature["feature"], feature["milestone"], feature["witnesses"].split()
        if not name.strip() or name in seen or len(name.splitlines()) != 1 or not witnesses or tag not in planned:
            raise ValueError(f"{path}: incomplete, duplicate or unplanned feature {name!r} ({tag})")
        seen.add(name)
        if unknown := set(witnesses) - run.cases.keys():
            raise ValueError(f"{path}: {name}: unknown catalog cases {', '.join(sorted(unknown))}")
        result = "checked today" if all(run.cases[key].passed for key in witnesses) else "refused until " + tag
        description = name.replace("|", r"\|")
        rendered.append(f"| {description} | {result} | {tag} | {' '.join(witnesses)} |")
    return rendered


def status(run: Measurement, inventory: dict[str, Coverage], summary: str, features: list[str], replay: date) -> str:
    named_count = sum(case.named for case in inventory.values())
    submissions = sum(case.submissions for case in inventory.values())
    standalone_ids = sum(case.submissions > 0 for case in inventory.values())
    changed = git("diff", "--name-only", PROTOTYPE, "HEAD", "--", *PROTOTYPE_PATHS)
    prototype = "changed" if changed else "unchanged"
    lines = [f"# {summary}", "", f"X-2 measured engine commit `{run.commit}` on {run.observed}.",
             "", f"The prototype is {prototype} since {PROTOTYPE}, last replayed on {replay}.",
             "", "## Promised features", "",
             "A feature is checked today when every witness passed at both the component and the public command.",
             "", "| Feature | Status | Milestone | X-2 witnesses |", "| --- | --- | --- | --- |", *features,
             "", f"## X-2 results ({len(run.cases)} cases)", "",
             f"The catalog includes {named_count} named cases and controls. "
             f"The standalone suite has {submissions} submissions across {standalone_ids} IDs.", "",
             "| Layer | " + " | ".join(s.title() for s in VERDICTS) + " |", "| --- |" + " ---: |" * len(VERDICTS)]
    for label, counts in (("Component", Counter(o.component for o in run.cases.values())),
                          ("Public command", Counter(o.public for o in run.cases.values()))):
        lines.append(f"| {label} | " + " | ".join(str(counts[s]) for s in VERDICTS) + " |")
    lines.extend(("", "## Known limits", "",
                  "The prototype checks the text of the eleven published proofs. Checking a mathematical export "
                  "alone leaves the written sentences and their citations unchecked.", "",
                  "The Host laws are assumptions whose consistency is unproven. "
                  "A permanent control closes each known route to False.", ""))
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
    features = feature_rows(run, planned)
    summary = ("The engine provides `arta check`." if run.command_present else "The measured engine has no `arta check` yet.")
    block = f"**{releases.current}** · {summary} [Engine status](STATUS.md)"
    return {Path("STATUS.md"): status(run, inventory, summary, features, replay_date(today)), Path("CHANGELOG.md"): releases.changelog,
            Path("README.md"): readme(Path("README.md").read_bytes().decode(), block), Path("ROADMAP.md"): road}


def replace_bytes(path: Path, data: bytes) -> None:
    with NamedTemporaryFile(dir=path.parent, delete=False) as output:
        tmp = Path(output.name)
        try:
            output.write(data)
            output.close()
            tmp.chmod(path.stat().st_mode if path.exists() else 0o644)
            tmp.replace(path)
        finally:
            tmp.unlink(missing_ok=True)


def private_projections(private: Path, revision: str) -> dict[Path, bytes]:
    require_ancestor(private, revision, "refs/heads/c2/arta-engine-main",
                     f"engine revision {revision} is not a commit on private main (c2/arta-engine-main)")
    inputs = (str(REGRESSION), "validation/arta-adversary-lane11")
    if (set(git("-C", str(private), "ls-tree", "-d", "--name-only", revision, "--", *inputs).splitlines()) != set(inputs)
            or git("-C", str(private), "diff", "--name-only", revision, "--", *inputs)
            or git("-C", str(private), "ls-files", "--others", "--exclude-standard", "--", *inputs)):
        raise ValueError(f"private catalog inputs differ from measured commit {revision}")
    sys.path.insert(0, str(private.resolve() / REGRESSION))
    from catalog import HERE, RESULT_COLUMNS, catalog, named
    from public_checks import standalone

    cases = catalog()
    named_ids = {case.id for case in named(HERE / "cases.tsv")}
    submissions = Counter(probe.id for probe in standalone())
    if unknown := submissions.keys() - cases.keys():
        raise ValueError(f"standalone submissions for unknown cases: {sorted(unknown)}")
    inventory = {key: Coverage(key in named_ids, submissions[key]) for key in cases}
    run = measurement(private / ".cache/arta-x2/results.tsv", RESULT_COLUMNS, revision, inventory.keys())
    return {INVENTORY: inventory_bytes(inventory), RESULTS: export_results(run)}


def candidate_entries(directory: Path) -> Iterator[tuple[Path, int]]:
    """Walk the actual candidate, including ignored files, without following directory links."""
    for path in sorted(directory.iterdir()):
        if path == Path(".git"):
            continue
        mode = path.lstat().st_mode
        yield path, mode
        if stat.S_ISDIR(mode):
            yield from candidate_entries(path)


def scan_export(pages: Collection[Path], check_file: Callable[[Path, bytes], None]) -> tuple[str, int]:
    """Check names in every entry. Only the privacy scan recognizes original prototype blobs."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / REGRESSION.parent / "release"))
    from public_rename import check_name

    tag = git("rev-parse", "--verify", f"refs/tags/{PROTOTYPE}").strip()
    if git("cat-file", "-t", tag).strip() != "tag":
        raise ValueError(f"the prototype baseline must be an annotated {PROTOTYPE} tag")
    commit = git("rev-parse", "--verify", tag + "^{commit}").strip()
    entries: dict[Path, tuple[str, str]] = {}
    for entry in git_bytes("ls-tree", "-rz", commit).split(b"\0"):
        if entry:
            metadata, name = entry.split(b"\t", 1)
            git_mode, kind, oid = metadata.decode("ascii").split()
            if kind == "blob":
                entries[Path(os.fsdecode(name))] = git_mode, oid
    tracked = {Path(os.fsdecode(name)) for name in git_bytes("ls-files", "-z").split(b"\0") if name}
    exempt = 0
    for path, mode in candidate_entries(Path(".")):
        if stat.S_ISDIR(mode):
            check_name(path, b"", mode)
            check_file(path, b"")
            continue
        if stat.S_ISLNK(mode):
            data = os.fsencode(os.readlink(path))
            git_mode = "120000"
        elif stat.S_ISREG(mode):
            data = path.read_bytes()
            git_mode = "100755" if mode & stat.S_IXUSR else "100644"
        else:
            raise ValueError(f"{path}: expected a Git blob or directory")
        check_name(path, data, mode)
        baseline = entries.get(path)
        if (path in tracked and path.parts[0] != "engine" and path not in pages
                and baseline is not None and git_mode == baseline[0]
                and data == git_bytes("cat-file", "blob", baseline[1])):
            exempt += 1
        else:
            check_file(path, data)
    return tag, exempt


def update_pages(*, check: bool) -> Collection[Path]:
    stale: list[str] = []
    rendered = pages(datetime.now(timezone.utc).date())
    for path, page in rendered.items():
        data = page.encode()
        if path.exists() and path.read_bytes() == data:
            continue
        if check:
            stale.append(str(path))
        else:
            replace_bytes(path, data)
    if stale:
        raise ValueError("stale publication pages: " + ", ".join(stale))
    return rendered.keys()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true", help="compare every generated byte without writing")
    action.add_argument("--export", type=Path, metavar="ENGINE_REPO",
                        help="verify the complete publication and print its private scan receipt")
    action.add_argument("--check-private", type=Path, metavar="ENGINE_REPO",
                        help="compare the public inventory and results with the landed private batch")
    action.add_argument("--export-results", type=Path, metavar="ENGINE_REPO",
                        help="write the public inventory and results for the landed private batch")
    action.add_argument("--replay-prototype", action="store_true", help="run checker/arta-check and record its successful replay")
    opts = parser.parse_args()
    private = opts.check_private or opts.export_results or opts.export
    if private is not None:
        from check_public_references import load_policy

        policy = load_policy()
        projected = private_projections(private, stamped_revision(committed=False))
        for path, data in projected.items():
            policy.check_export_file(path, data)
        if policy.private_reference(history().changelog.encode()):
            raise ValueError("changelog subject contains a private reference")
        for path, data in projected.items():
            if opts.export_results:
                path.parent.mkdir(parents=True, exist_ok=True)
                replace_bytes(path, data)
            elif path.read_bytes() != data:
                raise ValueError(f"published {path} differs from the private batch")
        if opts.export:
            paths = update_pages(check=True)
            tag, exempt = scan_export(paths, policy.check_export_file)
            print(json.dumps({"prototype_tag_object": tag, "exempt_blobs": exempt, "policy_sha256": policy.digest}))
        return 0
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
