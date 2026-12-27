"""Freeze the published proof texts and their reading contexts independently of Lake targets."""
from __future__ import annotations

import argparse
from collections.abc import Mapping
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Final, Literal, TypedDict

from ArtaCore.Examples.check_release import TheoremEntry, select_theorem
from ArtaCore.Examples.release_bundles import EXAMPLES, ROOT
from ArtaCore.Input.check_corpus import manifest_entries, module_path
from ArtaCore.processes import run
from scripts.corpus_manifest import MANIFEST
from scripts.lean_headers import code_lines, code_text

INDEX = "ArtaCore/Examples/release-theorems.tsv"
PUBLICATION = "published-texts.tsv"
OUTPUT = "frozen-corpus-manifest.json"
# Books that only the renderer's tests read. Some are wrong on purpose, and no reader is given any.
TEST_BOOKS = "scripts/render_document_fixtures/"
EDITION_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*")
# The reviewed Definition commit every frozen text is read against. Only this line
# names it; the tests import it.
DEFINITION_COMMIT: Final = "ce2dbe66d"
SHA256 = re.compile(r"[0-9a-f]{64}")
# These inputs enter the driver through Lean's include_str rather than module imports.
EMBEDDED = ("Corpus/Axler/Counterparts.lean", MANIFEST, INDEX, "lake-manifest.json",
            "ArtaCore/Input/CheckHeadingBuild.lean", "ArtaCore/Input/check_corpus.py")


class Edition(TypedDict):
    definitionCommit: str
    languageEdition: str


class EditionFile(TypedDict):
    path: str
    previousSha256: str | None
    sourceSha256: str
    reason: str


class EditionChange(TypedDict):
    baselineCommit: str
    languageEdition: str
    files: list[EditionFile]


class Context(TypedDict):
    path: str
    sourceSha256: str


class Entry(TypedDict):
    path: str
    role: str
    sourceSha256: str
    dEdition: Edition
    standingContext: Context
    imports: list[str]
    leanToolchain: str
    lakeManifestSha256: str


class Indexed(Entry):
    mode: Literal["M"]
    target: str
    interfaceSha256: str


class AuthorFile(Entry):
    mode: Literal["F"]


@dataclass(frozen=True)
class Text:
    path: str
    role: str
    theorem: TheoremEntry | None  # Only indexed manuscripts have a registered interface.


def regular_file(path: Path) -> Path:
    if path.resolve(strict=True) != path or not path.is_file():
        raise ValueError(f"expected a regular file: {path}")
    return path


def sources(root: Path, *, commit: str | None = None) -> dict[str, bytes]:
    """Read Git-selected inputs from the checkout or a frozen edition's commit."""
    root = root.resolve(strict=True)
    listing = (["ls-tree", "-r", "--name-only", "-z", f"{commit}^{{commit}}"]
               if commit is not None else ["ls-files", "-z"])
    names = run(["git", *listing, "--", "."], cwd=root, check=True, stdout=subprocess.PIPE).stdout
    files: dict[str, bytes] = {}
    for name in names.decode().split("\0")[:-1]:
        if name in (*EMBEDDED, PUBLICATION, "lean-toolchain") or name.endswith((".lean", ".arta")):
            if commit is not None:
                files[name] = run(["git", "show", f"{commit}:./{name}"], cwd=root, check=True,
                                  stdout=subprocess.PIPE).stdout
            else:
                files[name] = regular_file(root / name).read_bytes()
    return files


def inventory(files: Mapping[str, bytes], *, baseline: bool = False) -> list[Text]:
    index, modules = files[INDEX].decode(), files[MANIFEST].decode()
    rows = [line.split("\t") for line in index.splitlines() if line and not line.startswith("#")]
    if [key for _, _, key in rows] != [ex.name for ex in EXAMPLES] or len({r[0] for r in rows}) != len(rows):
        raise ValueError("expected each registered example and target exactly once")
    targets = {name: select_theorem(name, index, modules) for name, _, _ in rows}
    texts = [Text(f"manuscripts/{entry.example.name}/proof.arta.lean", "manuscript", entry)
             for entry in targets.values()]
    texts.append(Text("manuscripts/worked-6.28.arta.lean", "fixture", targets["Corpus.Axler.orthonormal_length_dim"]))
    texts.extend(Text(name, "book", None) for name in files if name.startswith("Corpus/") and name.endswith(".lean"))
    for module, (expected, _) in manifest_entries(modules).items():
        chapter = module_path(module).with_suffix(".lean").as_posix()
        if chapter not in files:
            raise ValueError(f"missing indexed chapter {module}")
        if digest(files[chapter]) != expected:
            raise ValueError(f"source hash differs for indexed chapter {module}")
    # The first edition predates the supplemental index. Still check for unlisted texts below.
    if PUBLICATION in files:
        required = {("starter", "M"), ("starter", "F"), ("fixture", "M"), ("fixture", "F")}
        publication = files[PUBLICATION]
    elif baseline:
        required = set()
        publication = b""
    else:
        raise ValueError(f"register starters and fixtures in {PUBLICATION} before freezing")
    for line in publication.decode().splitlines():
        if not line or line.startswith("#"):
            continue
        role, mode, target, path = line.split("\t")
        if (role not in ("starter", "fixture", "book") or path not in files
                or not path.endswith((".lean", ".arta"))):
            raise ValueError(f"unknown publication role or path: {line}")
        if mode == "M" and target in targets and role != "book":
            texts.append(Text(path, role, targets[target]))
        elif mode == "F" and target == "-":
            texts.append(Text(path, role, None))
        else:
            raise ValueError(f"invalid mode or target: {line}")
        required.discard((role, mode))
    if required:
        raise ValueError(f"missing published texts: {sorted(required)}")
    paths = {text.path for text in texts}
    if len(paths) != len(texts):
        raise ValueError("duplicate publication path")
    for path in paths:
        if not files.get(path):
            raise ValueError(f"missing or empty text: {path}")
    for path in sorted(files.keys() - paths):
        source = files[path]
        book = path.endswith(".lean") and b"arta_book" in source and any(
            re.match(r"\s*arta_book\b", line) for line in code_lines(source.decode()))
        if (book or path.endswith((".arta.lean", ".arta")) or path.startswith(("starters/", "fixtures/"))) \
                and not path.startswith(TEST_BOOKS):
            raise ValueError(f"unregistered text: {path}")
    return sorted(texts, key=lambda t: t.path)


def imports(source: bytes) -> list[str]:
    """Read direct imports in source order without loading the book or needing its build."""
    names: list[str] = []
    for line in code_lines(source.decode()):
        parts = line.split()
        if not parts or parts == ["module"] or parts == ["prelude"]:
            continue
        if "import" not in parts:
            break
        if not re.fullmatch(r"(?:(?:public|meta)\s+)*import\s+(?:all\s+)?[\w.]+", line.strip()):
            raise ValueError(f"unsupported import line: {line}")
        module_path(parts[-1])
        names.append(parts[-1])
    return names


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def edition_digests(files: Mapping[str, bytes], *, baseline: bool = False) -> dict[str, str]:
    """Hash every published text and the release corpus inventory."""
    texts = inventory(files, baseline=baseline)
    return {path: digest(files[path]) for path in [MANIFEST, *(text.path for text in texts)]}


def read_edition_change(record: object, edition: str) -> EditionChange:
    """Parse the reviewed edition entry before using its baseline revision."""
    if record is None:
        raise ValueError("missing the edition change")
    if not isinstance(record, dict) or record.keys() != EditionChange.__required_keys__:
        raise ValueError("invalid edition change")
    baseline: object = record.get("baselineCommit")
    if not isinstance(baseline, str) or not re.fullmatch(r"[0-9a-f]{40}", baseline):
        raise ValueError("expected a full baseline commit hash in the edition change")
    if not EDITION_ID.fullmatch(edition) or record.get("languageEdition") != edition:
        raise ValueError(f"missing the edition change for {edition}")
    rows: object = record.get("files")
    if not isinstance(rows, list):
        raise ValueError("missing files in the edition change")
    files: list[EditionFile] = []
    for row in rows:
        if not isinstance(row, dict) or row.keys() != EditionFile.__required_keys__:
            raise ValueError("invalid file in the edition change")
        path: object = row["path"]
        previous: object = row["previousSha256"]
        current: object = row["sourceSha256"]
        reason: object = row["reason"]
        if (not isinstance(path, str) or not isinstance(reason, str) or not reason.strip()
                or not isinstance(current, str) or not SHA256.fullmatch(current)
                or (previous is not None and (not isinstance(previous, str) or not SHA256.fullmatch(previous)))):
            raise ValueError("expected a path, source digests and a reason per file in the edition change")
        files.append({"path": path, "previousSha256": previous, "sourceSha256": current, "reason": reason})
    paths = [row["path"] for row in files]
    if paths != sorted(set(paths)):
        raise ValueError("expected unique edition paths in canonical order")
    return {"baselineCommit": baseline, "languageEdition": edition, "files": files}


def verify_edition_change(previous: Mapping[str, bytes], current: Mapping[str, bytes], change: EditionChange) -> None:
    """Check every changed or added text against the two independently measured inventories."""
    before, after = edition_digests(previous, baseline=True), edition_digests(current)
    if removed := before.keys() - after.keys():
        raise ValueError(f"frozen texts were removed: {sorted(removed)}")
    changed = {path for path, checksum in after.items() if before.get(path) != checksum}
    recorded = {row["path"]: row for row in change["files"]}
    if changed != recorded.keys():
        missing = sorted(changed - recorded.keys())
        extra = sorted(recorded.keys() - changed)
        raise ValueError(f"edition change must cover every changed file (missing {missing}, extra {extra})")
    for path, row in recorded.items():
        if row["previousSha256"] != before.get(path) or row["sourceSha256"] != after[path]:
            raise ValueError(f"edition change differs from the measured file digests for {path}")


def heading_workers(source: bytes) -> list[str]:
    """Use startModule's selection table. The generated Lean imports are absent from Lake's graph."""
    code = code_text(source.decode(), mask_strings=False)
    body = code.partition("private def startModule ")[2].partition("private initialize")[0]
    table = body.partition("let (reader, preparation) :=")[2].partition("let lib :=")[0].strip()
    pair = r'\("(\w+)",\s*"[^"]*"\)'
    branch = r"if data\.readers\.contains `[\w.]+ then\s+" + pair + r"\s+else\s+"
    program = (r'handle.putStr s!"import ArtaCore.Input.{reader}\n'
               r'def main : IO Unit := ArtaCore.Input.serveHeadings{preparation}\n"')
    if (not re.fullmatch("(?:" + branch + ")*" + pair, table)
            or program not in body or body.count("import ") != 1
            or len(re.findall(r"\breader\b", body)) != 2):
        raise ValueError("unrecognized heading worker selection in startModule")
    return [f"ArtaCore/Input/{name}.lean" for name in re.findall(pair, table)]


def interface_hashes(files: Mapping[str, bytes]) -> dict[str, str]:
    """Verify the driver and worker imports and pin the sources of all local libraries they load."""
    workers = heading_workers(files["ArtaCore/Input/DeclarationContext.lean"])
    pending = ["ArtaCore/Examples/Manuscript.lean", *workers]
    seen: set[str] = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        for module in imports(files[path]):
            if module == "ArtaCore" or module.startswith("ArtaCore."):
                pending.append(module_path(module).with_suffix(".lean").as_posix())
    # A plugin can run initializers outside the static import graph. Cover whole
    # libraries, including modules added since the last build, without hashing binaries.
    libraries = {"ArtaCore.lean", "ArtaReader.lean", "ArtaCli.lean", "lakefile.lean",
                 "correspondence/ArtaSemantics.lean", "correspondence/lakefile.lean"}
    libraries.update(name for name in files if name.endswith(".lean")
                     and name.startswith(("ArtaCli/", "ArtaCore/", "ArtaReader/", "ArtaRender/", "Corpus/",
                                          "correspondence/")))
    return {name: digest(files[name]) for name in seen.union(EMBEDDED, libraries)}


def freeze(files: Mapping[str, bytes], edition: str, *, edition_change: EditionChange | None = None) -> bytes:
    """Return the canonical manifest, so verification also detects extra and missing rows."""
    if not EDITION_ID.fullmatch(edition):
        raise ValueError("expected a language edition ID")
    texts = inventory(files)
    toolchain = files["lean-toolchain"].decode().strip()
    pins: object = json.loads(files["lake-manifest.json"])
    if not toolchain or not isinstance(pins, dict) or not isinstance(pins.get("packages"), list):
        raise ValueError("missing toolchain or dependency pins")
    interface = interface_hashes(files)
    entries: list[AuthorFile | Indexed] = []
    for text in texts:
        theorem = text.theorem
        context = text.path if theorem is None else module_path(theorem.module).with_suffix(".lean").as_posix()
        row: Entry = {
            "path": text.path, "role": text.role, "sourceSha256": digest(files[text.path]),
            "dEdition": {"definitionCommit": DEFINITION_COMMIT, "languageEdition": edition},
            "standingContext": {"path": context, "sourceSha256": digest(files[context])},
            "imports": imports(files[context]), "leanToolchain": toolchain,
            "lakeManifestSha256": digest(files["lake-manifest.json"]),
        }
        if theorem is None:
            entries.append(AuthorFile(mode="F", **row))
        else:
            identity = [theorem.target, theorem.module, theorem.example.name, interface]
            entries.append(Indexed(mode="M", target=theorem.target, **row,
                                   interfaceSha256=digest(json.dumps(identity, sort_keys=True).encode())))
    manifest: dict[str, object] = {"schemaVersion": 1, "entries": entries}
    if edition_change is not None:
        manifest["editionChange"] = edition_change
    return (json.dumps(manifest, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edition", required=True, help="ID from the language edition notice")
    parser.add_argument("--check", action="store_true", help=f"verify {OUTPUT} against the checkout")
    args = parser.parse_args()
    try:
        path = ROOT / OUTPUT
        if not path.exists():
            raise ValueError("missing the edition change")
        installed = regular_file(path).read_bytes()
        document: object = json.loads(installed)
        if not isinstance(document, dict):
            raise ValueError("expected a frozen corpus manifest")
        transition = read_edition_change(document.get("editionChange"), args.edition)
        files = sources(ROOT)
        verify_edition_change(sources(ROOT, commit=transition["baselineCommit"]), files, transition)
        expected = freeze(files, args.edition, edition_change=transition)
        if args.check:
            if installed != expected:
                sys.exit(f"{OUTPUT} differs from published texts or context pins")
            print(f"Verified {OUTPUT}.")
        else:
            sys.stdout.buffer.write(expected)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(f"Cannot freeze the corpus: {error}")


if __name__ == "__main__":
    main()
