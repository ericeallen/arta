"""Try the reader's checks on right texts that a program makes: what the reader makes of a text, both checks accept.

    python3 -m scripts.right_texts                      # one text in 23, as `check-controls` does
    python3 -m scripts.right_texts --sample 1 --jobs 4  # each of them

`right_texts.lean` writes the texts, some 13,000 small theorems with their proofs, and says which kinds there are. This
command builds what it imports, and runs it. It prints how many texts of each form have which outcome:

    accepted     by both checks
    refused      by the reader itself, so the checks are not asked
    unanswered   a check gives no verdict, and none refuses the text
    objected     a check refuses the text
    failed       an error ended a check, or the program

Then it prints each kind of what is said, with one text. It ends with 1 if a text failed, or if a check says of one what
`KNOWN` does not have. Then the check is wrong, not the text: repair the check, and make the text a control (`#accepts`,
in `ArtaReader/CaseControls.lean`).

Try them all before a release, and after a change of `Accounted` or of what the reader's tactics write into a proof.
That takes 20 minutes with four processes, of 4 GB each. A sample has the same texts for any number of processes."""
from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Iterable, Sequence
from concurrent.futures import wait
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
from typing import Final, Literal, get_args

from ArtaCore.Input.check_corpus import git_environment
from ArtaCore.processes import command_pool, run, run_cli
from scripts.build_modules import BUILD_SECONDS

ROOT: Final = Path(__file__).resolve().parents[1]
PROGRAM: Final = ROOT / "scripts" / "right_texts.lean"
ALMANAC: Final = ROOT / "ArtaReader" / "Almanac"
# The texts come in rows of 2, 3, 4 and 37. A step that shares no factor with these has texts from each place of a row.
SAMPLE: Final = 23
REPORT_SECONDS: Final = 60.0

Outcome = Literal["accepted", "refused", "unanswered", "objected", "failed"]


@dataclass(frozen=True)
class Tried:
    """A text of the program, and what became of it. An accepted one is not kept."""

    form: str
    of: str
    outcome: Outcome
    said: tuple[str, ...]
    text: str


@dataclass(frozen=True)
class Limit:
    """What a check cannot do yet, and says of a right text. Take out one of which a whole run has no text."""

    said: tuple[str, ...]  # an expression for each thing said, for the whole of it, so that no other fault is hidden
    of: str                # and one for what the text is of
    why: str


# The analyses whose cases put another value into the claim, and what a text can have beside what it is of.
VALUES: Final = (r"(.*, then )?(the cases of a (number|list|pair|derivation( with a reflexive rule)?)|each case at once"
                 r"|the cases of how a value was computed( with an if)?"
                 r"|an induction (on a (number|list|derivation)|by a principle))")
BESIDE: Final = r"( with a fact| with an equivalence)?"
NO_DERIVATION: Final = r"certificate: derivation: no derivation within the bounds; at depth \d+, "
# v0.4.3 refuses such texts too, each as defective.
KNOWN: Final[tuple[Limit, ...]] = (
    Limit((r"certificate: no verdict: operational: certification could not complete: Arta Lean does not know this "
           r"step of the proof, and cannot tell whether the text leaves something out\. Please report the text and "
           r"the step: the proof has the part Arta\.Rule\.withoutLoss .*",),
          rf"{VALUES}, then a loss of generality( in a group)?(, then .*)?{BESIDE}",
          "a loss of generality at the beginning of a case that puts another value into the claim"),
    Limit((rf"{NO_DERIVATION}no row reads a substitute of several pairs",),
          r"(.*, then )?\(f# 2\) for \(f# 1\), q#' for p#', \(y#'' \+ 1\) for x#'', by .*cited result.*",
          "a cited result as the one reason for the substitution of an expression and, after it, of two variables"),
    Limit((rf"{NO_DERIVATION}no row reads a split\.induction against a under",),
          rf"{VALUES}, then a strong induction on an expression{BESIDE}",
          "a strong induction on an expression at the beginning of a case that puts another value into the claim"),
    Limit((r"certificate: formulas: `.*`: source formula differs from the emitted term: .* against .*",),
          rf"(each case at once, then .*|.*, then each case at once){BESIDE}",
          "a value in one sentence for several cases, as 0, that one of the cases has"),
    Limit((r"validator: the proof does not use the induction hypothesis",
           rf"{NO_DERIVATION}the rest does not use what a split\.induction adds"),
          rf"a strong induction( on an expression)?, then a strong induction( on an expression)?{BESIDE}",
          "a strong induction in another, where `ih` means the hypothesis of the first"),
    Limit((r"validator: the text uses induction, but the proof applies no eliminator with cases",
           r"certificate: extract: a split: the proof's structure around its parts is not one the extraction reads "
           r"\(found the parts \[\] of 1\): P?Empty\.casesOn .*"),
          r"P?Empty( at u = 0)? ", "the cases of a value of a type that has none"),
)


def read(line: str) -> Tried:
    found = json.loads(line)
    outcome = found["outcome"]
    if outcome not in get_args(Outcome):
        raise ValueError(f"no outcome of a text: {line!r}")
    return Tried(found["form"], found["of"], outcome, tuple(found.get("said", ())), found.get("text", ""))


def limit_of(tried: Tried) -> Limit | None:
    """The limit that explains all that the checks say of the text."""
    said = [" ".join(each.split()) for each in tried.said]
    return next((limit for limit in KNOWN if re.fullmatch(limit.of, tried.of) and len(limit.said) == len(said)
                 and all(map(re.fullmatch, limit.said, said))), None)


def kind(said: str) -> str:
    """What is said, without the names and numbers of the text of which it is said."""
    first = " ".join(said.split()) if "extract: " in said or "the step: " in said else said.split("\n")[0]
    return re.sub(r"\w+[₀-₉]+", "v", re.sub("[‹`].*?[›`]", "…", first))[:300]


def chunks() -> list[str]:
    """The chunks of the Almanac, whose types the program finds if they are in scope."""
    return sorted(".".join(path.relative_to(ROOT).with_suffix("").parts) for path in ALMANAC.rglob("*.lean"))


def build() -> None:
    """Build what the program imports, for it tries the checks that are built."""
    if run(["lake", "build", "--wfail", *(f"+{module}" for module in ["ArtaReader.ControlTexts", *chunks()])], cwd=ROOT,
           stdout=sys.stderr, timeout=BUILD_SECONDS).returncode:
        raise ValueError("what the program imports is not built")


def try_part(part: int, parts: int, out: Path) -> str:
    """Try a part of the texts, with their outcomes in OUT, and return what Lean said against the program itself."""
    program = "".join(f"import {chunk}\n" for chunk in chunks()) + PROGRAM.read_text(encoding="utf-8")
    done = run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=program, text=True, capture_output=True,
               env={**git_environment(), "ARTA_RIGHT_TEXTS_PART": f"{part}/{parts}", "ARTA_RIGHT_TEXTS_OUT": str(out)},
               timeout=6 * 3600)
    return "" if done.returncode == 0 else f"part {part}: exit {done.returncode}\n{(done.stdout + done.stderr)[-2000:]}"


def lines(outs: Iterable[Path]) -> list[str]:
    return [line for out in outs if out.exists() for line in out.read_text(encoding="utf-8").splitlines()]


def try_texts(jobs: int, sample: int) -> list[Tried]:
    """Try the texts, one in SAMPLE, and say each minute how many are done."""
    with TemporaryDirectory(prefix="arta-right-texts-") as folder, command_pool(jobs) as pool:
        outs = [Path(folder) / f"{part}.jsonl" for part in range(jobs)]
        running = [pool.submit(try_part, part * sample, jobs * sample, out) for part, out in enumerate(outs)]
        while wait(running, timeout=REPORT_SECONDS).not_done:
            print(f"{len(lines(outs))} texts", file=sys.stderr, flush=True)
        if failures := [failure for each in running if (failure := each.result())]:
            raise ValueError("\n".join(failures))
        return [read(line) for line in lines(outs)]


def show(texts: Sequence[Tried], title: str) -> None:
    """Each kind of what is said of the texts, with their number and one of them."""
    outcomes = Counter(each.outcome for each in texts)
    print(f"\n{title}: {', '.join(f'{number} {outcome}' for outcome, number in outcomes.items()) or 'none'}")
    kinds = [" | ".join(sorted({kind(said) for said in each.said})) for each in texts]
    for said, number in Counter(kinds).most_common():
        example = texts[kinds.index(said)]
        print(f"{number:6} {said}\n       {example.form}: {example.of}")
        if example.outcome != "refused":
            print("".join(f"         {line}\n" for line in example.text.splitlines()), end="")


def report(texts: Sequence[Tried]) -> int:
    """Print what became of the texts, and return 1 if one failed or if a check says of one what `KNOWN` does not have."""
    print("".join(f"{outcome:>11}" for outcome in get_args(Outcome)))
    numbers = Counter((each.form, each.outcome) for each in texts)
    for form in sorted({each.form for each in texts}):
        print("".join(f"{numbers[form, outcome]:11}" for outcome in get_args(Outcome)) + f"  {form}")
    show([each for each in texts if each.outcome == "refused"], "What the reader says")
    said = [each for each in texts if each.outcome not in ("accepted", "refused")]
    for limit in KNOWN:
        show([each for each in said if limit_of(each) is limit], f"Known limit, {limit.why}")
    new = [each for each in said if limit_of(each) is None]
    show(new, "New, what a check says of a right text, or the error that ended it")
    return 1 if new else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=1, help="processes, of 4 GB each (default: %(default)s)")
    parser.add_argument("--sample", type=int, default=SAMPLE, help="try one text in this many (default: %(default)s)")
    parser.add_argument("--json-out", type=Path)
    arguments = parser.parse_args()
    build()
    texts = try_texts(arguments.jobs, arguments.sample)
    if not texts:
        raise ValueError("the program tried no text")
    if arguments.json_out:
        written = json.dumps([vars(each) for each in texts], ensure_ascii=False, indent=1)
        arguments.json_out.write_text(written + "\n", encoding="utf-8")
    return report(texts)


if __name__ == "__main__":
    raise SystemExit(run_cli(main))
