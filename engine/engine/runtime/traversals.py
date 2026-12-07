"""Audit every recursive Lean.Expr inspection in the pinned compiler's base IR."""
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
from typing import Literal, TypedDict


@dataclass(frozen=True)
class Review:
    kind: Literal["transformer", "predicate", "spine reader"]
    bound: str
    control: str
    native: tuple[str, ...] = ()


class Definition(TypedDict):
    module: str
    name: str
    split: bool
    calls: list[str]


OPEN = "unbounded, finding open"
MAPPER = "runtime/TraversalControls.lean"
ADAPTER = "_private.ArtaEngine.Core.Adapter.0.ArtaEngine.Core.Adapter."
PRESENTATION = "ArtaEngine/Core/controls/ViewPrefix.lean.in"
STRUCT = "ArtaEngine.Structural."

# The key is the compiler definition (including specializations), in its owning module.
# Each additional recursive inspection needs a reviewed bound and a control here.
REVIEWED: dict[str, dict[str, Review]] = {
    "ArtaEngine.Core.KernelQuery": {
        "ArtaEngine.Core.Kernel.reopenType": Review("transformer", "the checked result with its local variables",
                                                    PRESENTATION, ("Lean.Expr.replaceFVars", "Lean.Expr.abstract",
                                                                   "Lean.Expr.instantiateRev")),
    },
    "ArtaEngine.Core.Adapter": {
        ADAPTER + "forwardOperand": Review("transformer", "one charged binder of the frozen context per step", "helper/Controls.lean"),
        ADAPTER + "compact": Review("transformer", "each input node charged and depth capped before field contraction", "helper/Controls.lean"),
        ADAPTER + "scopedTermIn.read": Review("transformer", "one charge per node within Codec.depthLimit", PRESENTATION),
        ADAPTER + "repair": Review("transformer", "a failed typing trial descends one paid input layer", PRESENTATION),
        ADAPTER + "openBinder": Review("transformer", "body occurrences prepaid by exprWeight", PRESENTATION,
                                       ("Lean.Expr.instantiate1",)),
        ADAPTER + "closeBinder": Review("transformer", "body occurrences prepaid by exprWeight", PRESENTATION,
                                        ("Lean.Expr.abstract",)),
        ADAPTER + "rewriteType?": Review("transformer", "type occurrences and their universes prepaid", PRESENTATION,
                                         ("Lean.Expr.replaceImpl",)),
    },
    "ArtaEngine.Structural": {
        STRUCT + "transform.go": Review("transformer", "one shared occurrence budget", MAPPER),
    },
}


def native_traversal(name: str) -> bool:
    # Fully qualified compiler names also retain the base name when specialized at a caller.
    return name.startswith(("Lean.ForEachExpr.", "Lean.ReplaceExpr.", "Lean.FindExpr.",
                            "Lean.Expr.instantiate", "Lean.Expr.abstract", "Lean.Expr.replace", "Lean.Expr.find?",
                            "Lean.Expr.findM?", "Lean.Expr.findExt?", "Lean.Expr.forEach", "Lean.Expr.foldConsts",
                            "Lean.Expr.getUsedConstants", "Lean.Expr.collect", "Lean.Expr.liftLooseBVars",
                            "Lean.Expr.lowerLooseBVars"))


def is_recursive(name: str, graph: dict[str, list[str]]) -> bool:
    pending = list(graph[name])
    seen: set[str] = set()
    while pending:
        target = pending.pop()
        if target == name:
            return True
        if target in graph and target not in seen:
            seen.add(target)
            pending.extend(graph[target])
    return False


def audit(prefix: Path, source: Path, modules: list[str], env: dict[str, str]) -> None:
    run = subprocess.run([prefix / "bin/lean", "-DwarningAsError=true", "--run", source, *modules],
                         env=env, check=True, text=True, stdout=subprocess.PIPE)
    rows: list[Definition] = [json.loads(line) for line in run.stdout.splitlines()]
    graph = {row["name"]: row["calls"] for row in rows}
    if len(graph) != len(rows):
        raise ValueError("duplicate compiler definition in traversal census")
    count = 0
    findings: set[str] = set()
    for row in rows:
        name = row["name"]
        calls = {c for c in row["calls"] if native_traversal(c)}
        if not (calls or row["split"] and is_recursive(name, graph)):
            continue
        review = REVIEWED.get(row["module"], {}).get(name)
        if review is None:
            raise ValueError(f"{row['module'].replace('.', '/')}: unreviewed expression traversal {name}")
        if extra := calls.difference(review.native):
            raise ValueError(f"{name}: unreviewed native expression traversal {sorted(extra)}")
        count += 1
        if review.bound == OPEN:
            findings.add(name.split("._at_.")[0])
    print(f"Traversal census: {count} reviewed compiler definitions", flush=True)
    for name in sorted(findings):
        print(f"{name}: {OPEN}", flush=True)
