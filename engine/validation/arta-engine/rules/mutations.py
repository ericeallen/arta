"""Run the unchanged sentence and row controls against one deleted premise at a time."""

from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from engine.gate import in_slot


@dataclass(frozen=True)
class Mutation:
    before: str
    after: str
    control: str
    diagnostic: str


SENTENCES = "SentenceControls"
ROWS = "RowControls"
MUTATIONS = (
    Mutation("    profile.reader.checkType ctx domain.term sort\n", "", SENTENCES, "expected assembled Let domain"),
    Mutation("    profile.reader.checkType ctx child.value goal.claim\n", "", SENTENCES, "expected assembled Show value"),
    Mutation("    profile.reader.checkType ctx value goal.claim\n    return .letVar",
             "    return .letVar", SENTENCES, "expected assembled Let lambda"),
    Mutation("    checked.usesResults\n", "", ROWS, "closer global lower bound: expected refusal"),
    Mutation("        let argGoal := Goal.supplied domain\n", "        let argGoal := Goal.supplied fixedDomain\n", ROWS,
             "J-App, A-Hole and A-Closer: unexpected assembly or child target"),
    Mutation("    profile.language.met profile.reader ctx reason child.2.value\n    runRule next (.oBlock",
             "    runRule next (.oBlock", ROWS, "outer reason of a block: expected refusal"),
    Mutation('← fixed.sameKernel proof.value do refuse "written argument changed',
             '(← fixed.sameKernel proof.value) || true do refuse "written argument changed', ROWS,
             "changed written argument: expected written argument changed after preparation, got unexpected assembly"),
    Mutation('fixed.sameKernel proof.value do refuse "written argument changed',
             'fixed.same .exact proof.value do refuse "written argument changed', ROWS,
             "saved written argument: written argument changed after preparation"),
    Mutation('fixed.sameKernel proof.value do refuse "data filler changed',
             'fixed.same .exact proof.value do refuse "data filler changed', ROWS,
             "J-App, A-Hole and A-Closer: data filler changed after preparation"),
    Mutation("actualSite == expectedSite do refuse", "actualSite == actualSite || actualSite == expectedSite do refuse",
             ROWS, "other application slot: expected refusal"),
    Mutation("    let proved ← plan.arms.mapM fun arm => do\n      let child ← proofs[arm.sourceIndex] ",
             "    let proved ← plan.arms.mapFinIdxM fun i arm planned => do\n"
             "      let child ← proofs[(⟨i, planned⟩ : Fin plan.input.arms.size)] ", ROWS,
             "Cases: binder is absent from the selected context"),
)


def main() -> None:
    if not in_slot():
        raise SystemExit("run in the runtime Lake environment through the Arta Lean gate")
    root = Path.cwd()
    fixtures = root / "validation/arta-engine/rules"
    cache = root / ".cache/br1/rules"
    overlay = cache / "mutations"
    owner = Path("ArtaEngine/Rules/Derivation")
    file = overlay / owner.with_suffix(".lean")
    file.parent.mkdir(parents=True, exist_ok=True)
    lib = root / "engine/runtime/.lake/build/lib/lean/ArtaEngine"
    # Lean resolves ArtaEngine in the overlay. Only Rules.Derivation is replaced.
    rules = lib / "Rules"
    package_entries = (entry for entry in lib.iterdir() if entry != rules)
    rule_entries = (entry for entry in rules.iterdir() if entry.name.partition(".")[0] != owner.name)
    for entry in (*package_entries, *rule_entries):
        link = overlay / "ArtaEngine" / entry.relative_to(lib)
        if not link.exists():
            link.symlink_to(entry)
    original = (root / owner.with_suffix(".lean")).read_text()
    env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(overlay), str(cache), os.environ["LEAN_PATH"]))}
    lean = ["lean", "-DwarningAsError=true"]
    sentence = overlay / SENTENCES
    for case in MUTATIONS:
        if original.count(case.before) != 1:
            raise ValueError(f"expected exactly one mutation site for {case.diagnostic}")
        file.write_text(original.replace(case.before, case.after))
        print(f"Compiling independent mutation for {case.diagnostic}", flush=True)
        compile_args = ["-c", str(file.with_suffix(".c"))] if case.control == SENTENCES else []
        subprocess.run([*lean, "-R", overlay, "-o", file.with_suffix(".olean"), *compile_args, file],
                       env=env, check=True)
        if case.control == SENTENCES:
            subprocess.run([*lean, "-R", fixtures, "-c", sentence.with_suffix(".c"), fixtures / f"{SENTENCES}.lean"],
                           cwd=overlay, env=env, check=True)
            obj = file.with_suffix(".o")
            subprocess.run(["leanc", "-O2", "-c", file.with_suffix(".c"), "-o", obj], env=env, check=True)
            archive = root / "engine/runtime/.lake/build/lib/libartaRuntime_ArtaEngine.a"
            subprocess.run(["leanc", "-O2", "-o", sentence, sentence.with_suffix(".c"), obj,
                            cache / "RuleFixtures.o", archive, "-linitialize_minimal"], env=env, check=True)
            command = [str(sentence)]
        else:
            command = [*lean, str(fixtures / f"{case.control}.lean")]
        run = subprocess.run(command, env=env, capture_output=True, text=True)
        output = run.stdout + run.stderr
        if run.returncode != 1 or case.diagnostic not in output:
            raise RuntimeError(f"unexpected exit {run.returncode} for {case.diagnostic}\n{output}")
        print(next(line for line in output.splitlines() if case.diagnostic in line), flush=True)
    print(f"PASS {len(MUTATIONS)} independent mutations refused by the unchanged controls", flush=True)


if __name__ == "__main__":
    main()
