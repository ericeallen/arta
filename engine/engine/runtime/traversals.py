"""Audit the Lean.Expr walks in the pinned compiler's base IR: walker calls and recursive splits.

Unbounded recursive traversals over raw `Lean.Expr` DAGs can blow stack or time
budgets on shared terms. `audit` runs `TraversalAudit.lean` over every module the
trusted build compiles, including the engine and reader libraries. Each census
definition that directly calls a toolchain walker (`expression_walkers`) or
recursively splits `Lean.Expr` (`recursive_split`) needs a row in `REVIEWED` with
its allowed walkers and bound. The census prints each `OPEN` bound and its
follow-up task on every build.

A recursive definition counts if it splits an expression itself or directly
calls a toolchain splitter. Splitters are nonrecursive definitions outside the
census modules that split an expression themselves or call another splitter.
The call graph records only LCNF `.const` calls, so it misses recursion through
a function argument or local variable (`.fvar`). A split confined to a
nonrecursive census helper is invisible to its caller. Calling a census walker
or a census wrapper around a toolchain walker does not by itself flag a caller,
recursive or otherwise. For native bodies, `takesExpr` looks for `Lean.Expr`
in parameter types without unfolding aliases or inspecting structure fields.

The same records give each definition's string literals, from which `audit` also
finds every definition in those modules that produces the reader's exhaustion
reason, and requires that set to be exactly `PRODUCERS`.
"""
from collections.abc import Collection, Sequence
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
from typing import Literal, TypedDict

from engine.gate import run_supervised


@dataclass(frozen=True)
class Review:
    """Audit record documenting a reviewed `Lean.Expr` traversal's kind, bound, and the walkers it calls."""
    kind: Literal["transformer", "predicate", "spine reader"]
    bound: str
    control: str
    walkers: tuple[str, ...] = ()


class Definition(TypedDict):
    """One record of TraversalAudit.lean's output: a compiled definition, in its owning module."""
    module: str
    name: str
    body: Literal["code", "native", "constructor"]
    split: bool
    calls: list[str]
    strings: list[str]
    takesExpr: bool
    computedField: bool


OPEN = "unbounded, finding open"
MAPPER = "runtime/TraversalControls.lean"
ADAPTER = "_private.ArtaEngine.Core.Adapter.0.ArtaEngine.Core.Adapter."
PRESENTATION = "ArtaEngine/Core/controls/ViewPrefix.lean.in"
STRUCT = "ArtaEngine.Structural."
BOOK_INPUT = "reader/BookInputTests.lean"
MANIFEST = "modules/ManifestControls.lean"
STATED = "modules/StatedControls.lean"
SCOPE = "reader/ScopeTests.lean"
PARALLELOGRAM = "modules/Parallelogram.lean"
QUERY = "_private.ArtaEngine.Core.KernelQuery.0.ArtaEngine.Core."
APP_SPINE = ("Lean.Expr.getAppFn", "Lean.Expr.getAppNumArgs", "_private.Lean.Expr.0.Lean.Expr.getAppArgsAux")
ARITY_ONE = "constant: isAppOfArity at the literal arity 1 reads one application and its head"
INSTANCE_DOMAIN = ("the application spine of one parameter domain of a type fromWire admitted, one path of at most "
                   "InputLimits.termDepth nodes, per call")
SCOPED = "_private.ArtaReader.Scoped.0.ArtaReader.Term."
TEMPLATE = "_private.ArtaReader.Template.0.ArtaReader.Template."
WIRE_HEAD = "_private.ArtaReader.Term.0.ArtaReader.wireFamilyHead"
# The tasks that are to bound the unbounded walks; each OPEN row names its own.
ADAPTER_WALKS = "follow-up task D: charge the Adapter's kernel-expression rendering and fix contractHead's headBeta"

# The key is the compiler definition (including specializations), in its owning module.
# Each additional recursive inspection needs a reviewed bound and a control here.
REVIEWED: dict[str, dict[str, Review]] = {
    "ArtaEngine.Core.KernelQuery": {
        "ArtaEngine.Core.Kernel.reopenType": Review("transformer", "the checked result with its local variables",
                                                    PRESENTATION, ("Lean.Expr.replaceFVars",)),
        # checkType and defEq charge every query's operands by exprWeight and its telescope by ctx.weight.
        QUERY + "observe": Review("transformer", "the operand prepaid by exprWeight and the telescope by ctx.weight, "
                                  "per query; the marker is one sort node", PRESENTATION,
                                  ("Lean.Expr.eqv", "Lean.LocalContext.mkForall")),
        "ArtaEngine.Core.Kernel.equalTypes": Review("transformer", "both types prepaid by exprWeight and the telescope "
                                                    "by ctx.weight, two closures per query", PRESENTATION,
                                                    ("Lean.LocalContext.mkForall", "Lean.LocalContext.mkLambda")),
        QUERY + "levels": Review("predicate", "the closed query type, prepaid as in observe and equalTypes; one visit "
                                 "per distinct subterm", PRESENTATION,
                                 ("Lean.Expr.instBEq", "Lean.collectLevelParams")),
        "_private.Init.Data.Range.Basic.0.Std.Legacy.Range.forIn'.loop._at_." + QUERY + "queryLocals.spec_1":
            Review("predicate", "the local types, in ctx.weight, spent before each query", PRESENTATION,
                   ("Lean.Expr.eqv",)),
        "instBEqOption.beq._at_." + QUERY + "queryLocals.spec_0":
            Review("predicate", "the let values, in ctx.weight, spent before each query", PRESENTATION,
                   ("Lean.Expr.eqv",)),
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
        ADAPTER + "rewriteType?": Review("transformer", "type occurrences and their universes prepaid; the left side "
                                         "is checked to be a constant first, so each comparison with it reads one node",
                                         PRESENTATION, ("Lean.Expr.replaceImpl", "Lean.Expr.eqv") + APP_SPINE),
        "List.forIn'.loop._at_." + ADAPTER + "forwardType.spec_0":
            Review("predicate", "the compared type, charged by exprWeight in the rewriteType? call that returned the "
                   "step", PRESENTATION, ("Lean.Expr.eqv",)),
        ADAPTER + "contractHead": Review("transformer", OPEN, ADAPTER_WALKS, ("Lean.Expr.headBeta",) + APP_SPINE),
        ADAPTER + "kernelCause": Review("predicate", OPEN, ADAPTER_WALKS, ("Lean.Expr.dbgToString",)),
        "ArtaEngine.Core.Adapter.accepts": Review("predicate", OPEN, ADAPTER_WALKS, ("Lean.Expr.dbgToString",)),
        "ArtaEngine.Core.Adapter.insert": Review("predicate", OPEN, ADAPTER_WALKS, ("Lean.Expr.dbgToString",)),
        ADAPTER + "queryResult": Review("predicate", "each rendered expression's occurrences and universes, charged by "
                                        "exprWeight before it is printed", PRESENTATION, ("Lean.Expr.dbgToString",)),
    },
    "ArtaEngine.Modules.SourceShape": {
        "_private.ArtaEngine.Modules.SourceShape.0.ArtaEngine.Modules.captured":
            Review("spine reader", "constant: the only instance binder is a class applied to two arguments",
                   PARALLELOGRAM, ("Lean.Expr.getAppFn",)),
    },
    "ArtaEngine.Structural": {
        STRUCT + "transform.go": Review("transformer", "one shared occurrence budget", MAPPER),
    },
    "ArtaReader.Scoped": {
        SCOPED + "decode": Review("transformer", "one Search step per occurrence within InputLimits.termDepth",
                                  BOOK_INPUT),
    },
    "ArtaReader.Term": {
        WIRE_HEAD: Review("spine reader", "one path of a type fromWire or checkWire decoded first, at most "
                          "InputLimits.termDepth nodes", BOOK_INPUT),
        WIRE_HEAD + ".appHead": Review("spine reader", "one path of a type fromWire or checkWire decoded first, at "
                                       "most InputLimits.termDepth nodes", BOOK_INPUT),
    },
    "ArtaReader.Template": {
        "List.forIn'.loop._at_.ArtaReader.Template.ofHead.spec_3":
            Review("spine reader", "one binder of the checked kernel type per parameter source", MANIFEST),
        TEMPLATE + "fill": Review("transformer", "one parameter domain of the template's type, charged by fromWire "
                                  "at admission, per call, at most 2p+3 passes over p parameters; fromWire charges "
                                  "the output", STATED),
        TEMPLATE + "matchType": Review("predicate", "the template's type, charged by fromWire at admission, per "
                                       "call; at most 2p+3 passes over p parameters, one call per parameter in each; "
                                       "fromWire charges what it binds; eqv compares with a bound variable, one "
                                       "node", STATED, ("Lean.Expr.eqv",)),
        "List.forIn'.loop._at_.ArtaReader.Template.ofBody.spec_2":
            Review("predicate", "the body below its parameter lambdas, charged by fromWire at admission, once per "
                   "written field", BOOK_INPUT, ("Lean.Expr.hasLooseBVar",)),
        TEMPLATE + "instanceAt": Review("spine reader", INSTANCE_DOMAIN, BOOK_INPUT, APP_SPINE),
        "ArtaReader.Template.apply": Review("spine reader", ARITY_ONE, STATED, ("Lean.Expr.isAppOfArity",)),
        TEMPLATE + "stripOutput": Review("spine reader", ARITY_ONE, STATED, ("Lean.Expr.isAppOfArity",)),
    },
    "ArtaReader.Elaborate": {
        # Template.apply, specialized into the elaborator.
        "List.forIn'.loop._at_.ArtaReader.Template.apply._at_.ArtaReader.Meaning.apply._at_._private.ArtaReader."
        "Elaborate.0.ArtaReader.elaborateAt._at_.ArtaReader.elaborateWithNodes.spec_0.spec_11.spec_29.spec_41":
            Review("spine reader", ARITY_ONE, SCOPE, ("Lean.Expr.isAppOfArity",)),
        TEMPLATE + "instanceAt._at_.ArtaReader.Template.apply._at_.ArtaReader.Meaning.apply._at_._private.ArtaReader."
        "Elaborate.0.ArtaReader.elaborateAt._at_.ArtaReader.elaborateWithNodes.spec_0.spec_11.spec_29.spec_40":
            Review("spine reader", INSTANCE_DOMAIN, BOOK_INPUT, APP_SPINE),
    },
}

# ReadingM reserves the exact exhaustion diagnostic (Search.isExhaustion). Reusing it for an ordinary
# refusal would prevent alternatives from recovering that refusal. A producer is a definition whose compiled code
# holds the reason's text (inlining leaves it in each user), or calls the reason or the one conversion
# of Search.Failure to text. Text assembled from pieces escapes this: it guards against reuse of the
# reason, not against the reader's own code.
EXHAUSTION_REASON = "notation search budget exhausted"
REASON = "ArtaReader.Search.exhaustedReason"
CONVERSION = "ArtaReader.Search.instToStringFailure"

# The producers in the census modules, by compiled name, specializations included, each with its role.
# A producer missing here fails the build, and so does an entry that names no producer.
PRODUCERS: dict[str, dict[str, str]] = {
    "ArtaEngine.Check.Book": {
        "IO.ofExcept._at_._private.ArtaEngine.Check.Book.0.ArtaEngine.Check.Book.loadEntry.spec_2":
            "an installed export's load failure, an IO error the installation stage reports as unavailable",
    },
    "ArtaEngine.Modules.SourceShape": {
        "ArtaEngine.Modules.formulaReading": "an unavailable formula reading gives no verdict",
    },
    "ArtaReader.MatchRow": {
        "ArtaReader.RowAdmission.applyDeclaration": "registration reports its exhaustion as refused; edition rows only",
        "ArtaReader.RowAdmission.matchCheckedRowInputs": "row matching gives no verdict when its allowance runs out",
    },
    "ArtaReader.Scoped": {
        "ArtaReader.Search.exhaustedReason": "the reason",
        "ArtaReader.Search.instToStringFailure": "the one conversion of a typed failure to text",
        "ArtaReader.Search.isExhaustion": "the recognizer ReadingM's recovering combinator consults",
    },
}


def exhaustion_producers(rows: Sequence[Definition], census: Collection[str]) -> dict[str, frozenset[str]]:
    """The definitions in the `census` modules that produce the exhaustion reason, by module."""
    found: dict[str, set[str]] = {}
    for row in rows:
        if row["module"] in census and (EXHAUSTION_REASON in row["strings"]
                                        or REASON in row["calls"] or CONVERSION in row["calls"]):
            found.setdefault(row["module"], set()).add(row["name"])
    return {module: frozenset(names) for module, names in found.items()}


def check_producers(rows: Sequence[Definition], census: Collection[str],
                    reviewed: dict[str, dict[str, str]]) -> int:
    """Require the producers of the exhaustion reason to be exactly `reviewed`, naming every one that is
    not, one per line; return their number."""
    found = exhaustion_producers(rows, census)
    problems = [f"{module.replace('.', '/')}: unreviewed producer of the exhaustion reason {name}"
                for module, names in sorted(found.items()) for name in sorted(names - reviewed.get(module, {}).keys())]
    problems += [f"{module.replace('.', '/')}: reviewed producer of the exhaustion reason {name} is no compiled "
                 "definition that produces it"
                 for module, table in sorted(reviewed.items()) for name in sorted(table.keys() - found.get(module, set()))]
    if problems:
        raise ValueError("\n".join(problems))
    return sum(len(names) for names in found.values())


def _with_callers(found: frozenset[str], graph: dict[str, list[str]]) -> frozenset[str]:
    """Include callers at any depth, following only definitions in `graph`."""
    while callers := {name for name, calls in graph.items() if name not in found and not found.isdisjoint(calls)}:
        found = found | callers
    return found


def expression_walkers(rows: Sequence[Definition], census: Collection[str]) -> frozenset[str]:
    """Find recursive splits and native bodies whose parameter types mention `Lean.Expr`, then
    include their callers outside the census. We cannot bound what a native body does with an
    expression, except for a computed field accessor, which reads a stored value."""
    outside = {row["name"]: row for row in rows if row["module"] not in census}
    graph = {name: row["calls"] for name, row in outside.items()}
    splitters = expression_splitters(rows, census)
    found = {name for name, row in outside.items()
             if row["body"] == "native" and row["takesExpr"] and not row["computedField"]
             or recursive_split(row, splitters, graph)}
    return _with_callers(frozenset(found), graph)


def expression_splitters(rows: Sequence[Definition], census: Collection[str]) -> frozenset[str]:
    """Follow splits up chains of nonrecursive toolchain calls, e.g. from `Lean.Expr.fvarId!`
    to its caller `Lean.LocalContext.findFVar?`."""
    outside = {row["name"]: row["calls"] for row in rows if row["module"] not in census}
    nonrecursive = {name: calls for name, calls in outside.items() if not is_recursive(name, outside)}
    direct = frozenset(row["name"] for row in rows if row["split"] and row["name"] in nonrecursive)
    return _with_callers(direct, nonrecursive)


def recursive_split(row: Definition, splitters: frozenset[str], graph: dict[str, list[str]]) -> bool:
    """Whether `row` recurs in the call `graph` and splits `Lean.Expr`, in its own code or by a direct call to
    one of the `splitters`: a recursion that reads its expression only through `isApp`, `appFn!` and `appArg!`
    walks it as one that matches on it does."""
    return (row["split"] or not splitters.isdisjoint(row["calls"])) and is_recursive(row["name"], graph)


def is_recursive(name: str, graph: dict[str, list[str]]) -> bool:
    """Return True iff `name` can reach itself along one or more edges in the LCNF call `graph`."""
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


def audit(prefix: Path, source: Path, modules: list[str], env: dict[str, str], *, timeout: float) -> None:
    """Run `TraversalAudit.lean` on `modules` and fail on any unreviewed `Lean.Expr` traversal."""
    run = run_supervised([prefix / "bin/lean", "-DwarningAsError=true", "--run", source, *modules],
                         env=env, timeout=timeout, check=True, text=True, stdout=subprocess.PIPE)
    rows: list[Definition] = [json.loads(line) for line in run.stdout.splitlines()]
    graph = {row["name"]: row["calls"] for row in rows}
    if len(graph) != len(rows):
        raise ValueError("duplicate compiler definition in traversal census")
    census = frozenset(modules)
    walking = expression_walkers(rows, census)
    splitters = expression_splitters(rows, census)
    count = 0
    findings: dict[str, str] = {}
    for row in rows:
        if row["module"] not in census:
            continue
        name = row["name"]
        calls = walking.intersection(row["calls"])
        if not (calls or recursive_split(row, splitters, graph)):
            continue
        review = REVIEWED.get(row["module"], {}).get(name)
        if review is None:
            raise ValueError(f"{row['module'].replace('.', '/')}: unreviewed expression traversal {name}")
        if extra := calls.difference(review.walkers):
            raise ValueError(f"{name}: unreviewed expression walkers {sorted(extra)}")
        count += 1
        if review.bound == OPEN:
            findings[name] = review.control
    print(f"Traversal census: {count} reviewed compiler definitions", flush=True)
    for name, task in sorted(findings.items()):
        print(f"{name}: {OPEN}, {task}", flush=True)
    producers = check_producers(rows, census, PRODUCERS)
    print(f"Exhaustion reason: {producers} reviewed producers", flush=True)
