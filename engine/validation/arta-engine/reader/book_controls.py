"""Book notation controls shared by the standalone reader and the chapter replay."""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field
from itertools import permutations
from pathlib import Path
import re
from typing import Protocol, cast

from client import Answer, BookRow, Graph, Json, Local, Name, Node, Request, Scope, execute


# Child positions in E-A's topologically sorted kernel expression DAG.
CHILDREN = {"app": (1, 2), "forall": (3, 4), "lam": (3, 4), "let": (2, 3, 4),
            "proj": (3,), "local": (), "bvar": (), "const": (), "sort": (),
            "nat": (), "string": (), "mvar": ()}


def index(value: Json) -> int:
    if type(value) is not int or value < 0:
        raise ValueError(f"invalid graph index {value}")
    return value


@dataclass
class Renaming:
    """One injective map for a declaration and its proof. Ambient levels are rigid."""
    ambient: set[tuple[str | int, ...]]
    pairs: dict[tuple[str | int, ...], tuple[str | int, ...]] = field(default_factory=dict)

    def levels(self, a: Json, b: Json) -> bool:
        if not isinstance(a, list) or not isinstance(b, list) or a[0] != b[0] or len(a) != len(b):
            return False
        if a[0] == "param":
            x, y = tuple(cast(Name, a[1])), tuple(cast(Name, b[1]))
            # The projected telescope already uses the oracle's parameters. A
            # later use of a captured parameter is rigid on both sides; it does
            # not introduce a second, freshly generalized reader parameter.
            if x in self.ambient or y in self.ambient or x[:1] != ("_artaFresh",):
                return x == y
            if x not in self.pairs and y not in self.pairs.values():
                self.pairs[x] = y
            return self.pairs.get(x) == y
        if a[0] == "levelMVar":
            return a == b
        return all(self.levels(u, v) for u, v in zip(a[1:], b[1:], strict=True))


@dataclass(frozen=True)
class Difference:
    path: str
    reader: Node
    oracle: Node


class ArgumentWitnesses(Protocol):
    """A comparison may justify different arguments and record each use of a witness."""
    used: list[dict[str, object]]

    def match_argument(self, left: Graph, fn: int, x: int, right: Graph, y: int,
                       path: str, depth: int, renaming: Renaming) -> bool: ...


def compare(left: Graph, i: int, right: Graph, j: int, renaming: Renaming,
            paths: ArgumentWitnesses | None = None) -> Difference | None:
    exact: set[tuple[int, int]] = set()
    labels = {"app": ("function", "argument"), "lam": ("domain", "body"),
              "forall": ("domain", "body"), "let": ("type", "value", "body"), "proj": ("structure",)}

    def walk(x: int, y: int, path: str, depth: int) -> Difference | None:
        if (x, y) in exact:
            return None
        a, b = left[x], right[y]
        tag = str(a[0])
        same = a[0] == b[0] and len(a) == len(b)
        if same:
            if tag == "const":
                us, vs = cast(list[Json], a[2]), cast(list[Json], b[2])
                same = a[1] == b[1] and len(us) == len(vs) and all(
                    renaming.levels(u, v) for u, v in zip(us, vs, strict=True))
            elif tag == "sort":
                same = renaming.levels(a[1], b[1])
            elif tag in ("lam", "forall"):
                same = a[2] == b[2]
            elif tag == "let":
                same = a[5] == b[5]
            elif tag == "proj":
                same = a[1:3] == b[1:3]
            elif tag != "app":
                same = a == b
        if not same:
            return Difference(path, a, b)
        before = len(paths.used) if paths else 0
        for pos, label in zip(CHILDREN[tag], labels.get(tag, ()), strict=True):
            child_path = f"{path}.{label}"
            lx, ry = index(a[pos]), index(b[pos])
            diff = walk(lx, ry, child_path, depth + int(label == "body"))
            if diff:
                if (paths and tag == "app" and pos == 2
                        and paths.match_argument(left, index(a[1]), lx, right, ry, child_path, depth, renaming)):
                    continue
                return diff
        # Revisit shared subterms that used a witness to report every occurrence.
        if paths is None or len(paths.used) == before:
            exact.add((x, y))
        return None

    return walk(i, j, "term", 0)


def same(a: Answer, b: Answer) -> bool:
    return (a["status"] == b["status"] == "read"
            and compare(a["nodes"], a["expression"], b["nodes"], b["expression"], Renaming(set())) is None)


def logical_row(name: str, op: str, target: str) -> BookRow:
    nodes: Graph = [["sort", ["zero"]], ["forall", ["b"], "explicit", 0, 0],
                    ["forall", ["a"], "explicit", 0, 1]]
    group: Node = ["Logic", name]
    return {"owner": ["Book", name], "target": [target], "type": 2, "nodes": nodes, "group": group,
            "groups": [[group, "neither"]], "tighter": [], "parameters": [0, 1],
            "pattern": {"written": f"p {op} q", "symbols": [op], "fields": [["p", "proposition"], ["q", "proposition"]]}}


def conditions(answer: Answer) -> set[str]:
    """The admission conditions a refusal names."""
    return set(re.findall(r"(?:admission: |; )(\w+) at ", answer.get("reason", "")))


def refusals(requests: Iterable[tuple[Request, str]], exe: Path, export: Path) -> None:
    cases = list(requests)
    answers = execute(exe, export, [q for q, _ in cases])
    for (request, reason), a in zip(cases, answers, strict=True):
        if a["status"] != "refused" or reason not in a["reason"]:
            raise ValueError(f"expected {reason!r} for {request['source']}, got {a.get('reason', a['status'])}")


def paint_request(sample: Request, conjuncts: int) -> Request:
    """Either nested paint may take the final once. Joining copies multiplies the readings."""
    nodes: Graph = [["sort", ["zero"]], ["forall", ["p"], "explicit", 0, 0]]
    locals_: list[Local] = [{"name": [name], "type": ty, "value": None, "nondep": None,
        "binder": "explicit", "kind": "default"} for name, ty in [("P", 0), ("Q", 0), ("R", 0), ("f", 1), ("g", 1)]]
    context: Request = {**sample, "telescope": locals_, "nodes": nodes, "instances": [], "expected": None,
                        "generalize": False}

    def paint_row(name: str, written: str, target: int) -> BookRow:
        return {"owner": ["Book", name], "group": "application", "groups": [], "tighter": [],
                "pattern": {"written": written, "symbols": [], "fields": [["p", "proposition"]]},
                "nodes": nodes, "type": 1, "parameters": [0], "target": target}

    return {**context, "source": " ∧ ".join(["paint paint P once"] * conjuncts),
            "bookRows": [paint_row("paint", "paint p", 3), paint_row("paintOnce", "paint p once", 4)]}


def boundaries(exe: Path, export: Path, sample: Request) -> None:
    context = paint_request(sample, 1)
    nodes = context["nodes"]
    conjunction = logical_row("restriction", "◇", "And")

    def row(name: str, written: str, fields: str, symbols: list[str], group: str = "addition") -> BookRow:
        result: BookRow = {**conjunction, "owner": ["Book", name], "groups": [], "group": group,
                           "pattern": {"written": written, "symbols": [*symbols], "fields": [[s, "proposition"] for s in fields]}}
        if len(fields) == 1:
            return {**result, "nodes": nodes, "type": 1, "parameters": [0], "target": 3}
        return result

    def read(source: str, *rows: BookRow) -> Request:
        return {**context, "source": source, "bookRows": list(rows)}

    # The two selecting edits must recover different terms as well as different row owners.
    paint, once = context["bookRows"]
    fg, gf = execute(exe, export, [read("f (g P)"), read("g (f P)")])
    if fg["status"] != "read" or gf["status"] != "read" or same(fg, gf):
        raise ValueError("expected distinct readings for f (g P) and g (f P)")
    for order in [(paint, once), (once, paint)]:
        short, long, bare = execute(exe, export, [read(text, *order) for text in
                                                ("paint P", "paint P once", context["source"])])
        if short.get("rows") != [paint["owner"]] or long.get("rows") != [once["owner"]]:
            raise ValueError(f"a partial prefix displaced a complete phrase: {short.get('reason')}, {long.get('reason')}")
        choices = [s.strip() for s in bare.get("reason", "").splitlines()[1:]]
        if bare["status"] != "refused" or len(choices) != 2 or len(set(choices)) != 2:
            raise ValueError(f"expected two selecting spellings: {bare}")
        repairs = execute(exe, export, [read(text, *order) for text in choices])
        for term, owners in [(fg, [paint["owner"], once["owner"]]), (gf, [once["owner"], paint["owner"]])]:
            if not any(same(a, term) and a.get("rows") == owners for a in repairs):
                raise ValueError(f"neither spelling selects {owners}: {choices}")

    # A3a is a declaration rule. Even a formula using neither row must refuse.
    prefix = row("pack", "pack p", "p", [], "disjunction")
    infix_pack = row("packInf", "p pack q", "pq", [], "disjunction")
    postfix_pack = row("packPost", "p pack", "p", [], "disjunction")
    prefix_of = row("packOf", "pack of p", "p", [], "disjunction")
    infix_of = row("packInfOf", "p pack of q", "pq", [], "disjunction")
    refusals([(read("P", *pair), "A3a")
              for start, after in [(prefix, infix_pack), (prefix, postfix_pack), (prefix_of, infix_of)]
              for pair in [(start, after), (after, start)]], exe, export)

    # Sharing the first token is legal when the complete word runs differ.
    infix_by = row("packBy", "p pack by q", "pq", [], "disjunction")
    prefix_now = row("packNow", "pack now p", "p", [], "disjunction")
    phrases = [(prefix_of, "pack of P", infix_by, "P pack by Q"),
               (prefix_of, "pack of P", infix_pack, "P pack Q"),
               (prefix, "pack P", infix_of, "P pack of Q"),
               (prefix_now, "pack now P", infix_pack, "P pack Q")]
    uses = [(read(text, *order), owner) for start, first, after, second in phrases
            for order in [(start, after), (after, start)]
            for text, owner in [(first, start["owner"]), (second, after["owner"])]]
    unary, binary, *answers = execute(exe, export, [read("f P"), read("P ∧ Q"), *(q for q, _ in uses)])
    diagnostics = []
    for (query, owner), answer, reference in zip(uses, answers, [unary, binary] * (len(uses) // 2), strict=True):
        if not same(answer, reference) or answer.get("rows") != [owner]:
            diagnostics.append(f"{query['source']} lost {owner}: {answer.get('reason', answer['status'])}")

    delimiter = row("separate", "⟦p = q⟧", "pq", [])
    leading = row("prefix", "◇p", "p", ["◇"])
    infix = row("infix", "p ◇ q", "pq", ["◇"])
    restriction = row("restrict", "p|_q", "pq", [])
    postfix: BookRow = {**conjunction, "owner": ["Book", "postfix"], "groups": [], "group": "application",
                        "parameters": [0], "pattern": {"written": "p*", "symbols": ["*"], "fields": [["p", "proposition"]]}}
    generator: BookRow = {**conjunction, "owner": ["Book", "generator"], "group": "generator", "groups": [],
                          "pattern": {"big": "◇", "domain": "collection"}}
    brackets = row("bracket", "[p]", "p", [])
    separator = row("separate", "⟦p ◇ q⟧", "pq", ["◇"])
    pack = row("packing", "pack p", "p", [], "application")
    squared = row("squared", "p squared", "p", [], "application")
    word_separator = row("separate", "⟦p pack q⟧", "pq", [])
    comma_separator = row("separate", "⟦p, q⟧", "pq", [])
    wrap = row("wrap", "wrap p ⟦ q ⟧", "pq", [])
    bracket_pair = row("pair", "⟬p, q⟭", "pq", [])
    box = row("box", "⟦p⟧", "p", [])
    # Check each conflict at declaration time, including the condition that refused the table.
    checks = [("same symbol in distinct roles", read("◇P", leading, infix), None),
              ("tight delimited argument", read("f⟦P, Q⟧", comma_separator), "application requires a space"),
              ("tight argument in a field", read("wrap f⟦P, Q⟧ ⟦R⟧", wrap, comma_separator),
               "admission: A3b at Book.separate, with Book.wrap"),
              ("nested argument", read("wrap f ⟦P, Q⟧ ⟦R⟧", wrap, comma_separator),
               "admission: A3b at Book.separate, with Book.wrap"),
              ("distinct delimiters", read("wrap f⟬P, Q⟭ ⟦R⟧", wrap, bracket_pair), "application requires a space"),
              ("two possible field ends", read("wrap f ⟦P⟧ ⟦Q⟧", wrap, box),
               "admission: A3b at Book.box, with Book.wrap"),
              ("fixed infix as separator", read("⟦P = Q = R⟧", delimiter),
               "admission: A3b at Book.separate, with the fixed row 'infix='"),
              ("book prefix inside a delimited field", read("⟦f (◇P) ◇ Q⟧", leading, separator), None),
              ("prefix or field separator", read("⟦f pack P pack Q⟧", pack, word_separator),
               "admission: A3b at Book.separate, with Book.packing"),
              ("lopsided operator", read("⟦f ◇P ◇ Q⟧", leading, separator), "invalid operator spacing"),
              ("grouped lopsided operator", read("⟦(f ◇P) ◇ Q⟧", leading, separator), "invalid operator spacing"),
              ("spaced prefix", read("pack P∧Q", pack), "loosely spaced"),
              ("leading trivia", read(" pack P∧Q", pack), "loosely spaced"),
              ("spaced suffix", read("P squared∧Q", squared), "loosely spaced"),
              ("grouped spaced prefix", read("(pack P)∧Q", pack), None),
              ("grouped spaced suffix", read("(P squared)∧Q", squared), None),
              ("postfix head of tight call", read("P*(Q)", postfix), None),
              ("ordinary list after a symbol", read("◇[P]", generator, leading), "explicit list needs its range"),
              ("ordinary brackets", read("◇[P]", generator, leading, brackets),
               "admission: A2 at Book.bracket, with the fixed row 'list1'"),
              ("right spacing of infix", read("P◇f Q", infix), "loosely spaced"),
              ("right spacing of prefix", read("◇f Q", leading), "loosely spaced"),
              ("book restriction", read("P|_Q", restriction), None)]
    for written in ("p {q}", "p |q|", "p ⟨q pack⟩", "p ‖q pack‖", "p [q pack]",
                    "p the list q", "p for all q", "p for every q", "p there exists q"):
        checks.append((written, read("P", row("collision", written, "pq", [])), "A3a"))
    for (label, _, reason), result in zip(checks, execute(exe, export, [q for _, q, _ in checks]), strict=True):
        if (result["status"] != ("read" if reason is None else "refused") or
                reason is not None and reason not in result.get("reason", "")):
            diagnostics.append(f"{label}: {result.get('reason', result['status'])}")
    if diagnostics:
        raise ValueError("\n".join(diagnostics))
    refusals([(read("P", row("frame", f"p {word} q", "pq", [])), "R5:")
              for word in ("∏", "if", "then", "else", "If", "Then", "Else")], exe, export)
    linked = row("linked", "p is linked to q", "pq", [], "relation")
    specific = row("specific", "p is linked to for each q", "pq", [], "relation")
    refusals([(read("P is linked to for some x, Q", *order),
               "admission: L at Book.specific, with Book.linked, the fixed row 'for each'")
              for order in [(specific, linked), (linked, specific)]], exe, export)
    literal = row("qualifies", "p qualifies for all q", "pq", [], "relation")
    phrase, expected = execute(exe, export, [read("P qualifies for all Q", literal), read("P ∧ Q")])
    if not same(phrase, expected) or phrase.get("rows") != [literal["owner"]]:
        raise ValueError(f"word-quantifier literals lost their book reading: {phrase.get('reason')}")
    # Kernel expressions from e92dccc76 for P ∧ Q, f ⟦P, Q⟧ and f (P ∧ Q) ∧ R.
    pq: Graph = [["const", ["And"], []], ["local", 0], ["app", 0, 1], ["local", 1], ["app", 2, 3]]
    applied: Graph = [*pq, ["local", 3], ["app", 5, 4]]
    nested: Graph = [*applied, ["app", 0, 6], ["local", 2], ["app", 7, 8]]
    openings = [(read("wrap P ⟦ Q ⟧", wrap), pq), (read("wrap P⟦Q⟧", wrap), pq),
                (read("f ⟦P, Q⟧", comma_separator), applied),
                (read("wrap f ⟬P, Q⟭ ⟦R⟧", wrap, bracket_pair), nested)]
    for (query, graph), result in zip(openings, execute(exe, export, [q for q, _ in openings]), strict=True):
        owners = [r["owner"] for r in query["bookRows"]]
        if (result["status"] != "read" or result["rows"] != owners
                or compare(result["nodes"], result["expression"], graph, len(graph) - 1, Renaming(set())) is not None):
            raise ValueError(f"{query['source']} lost its kernel term or row owners: {result.get('reason')}")
    comma_prefix = row("marked", ",mark p", "p", [], "application")
    grouped, native, call, native_call = execute(exe, export, [read("⟦f (◇P) ◇ Q⟧", leading, separator),
        read("f (f P) ∧ Q"), read("P*(Q)", postfix), read("P ∧ Q")])
    if not same(grouped, native):
        raise ValueError("a prefix inside the field changed the enclosing operation or its argument")
    if not same(call, native_call):
        raise ValueError("a postfix head changed its tight call")
    # A prefix that begins with a comma meets the comma of a fixed row (A3b) before any field separator.
    refusals([(read("⟦f ,mark P, Q⟧", *order), "admission: A3b at Book.marked")
              for order in [(comma_prefix, comma_separator), (comma_separator, comma_prefix)]], exe, export)
    dagger = logical_row("daggerBinary", "†", "Or")
    suffix: BookRow = {**postfix, "owner": ["Book", "daggerSuffix"],
                       "pattern": {"written": "p†", "symbols": ["†"], "fields": [["p", "proposition"]]}}
    with_one = execute(exe, export, [read("P†(Q)", dagger), read("P ∨ Q"),
                                     read("P†(Q)", suffix), read("P ∧ Q")])
    if not same(with_one[0], with_one[1]) or not same(with_one[2], with_one[3]):
        raise ValueError("a tight parenthesis must allow either operator role when declared alone")
    # Declared together, the binary and postfix daggers are refused by R2, as step 5's reference refuses them.
    for pair in [(dagger, suffix), (suffix, dagger)]:
        result, = execute(exe, export, [read("P†(Q)", *pair)])
        if result["status"] != "refused" or conditions(result) != {"R2"}:
            raise ValueError(f"the binary and postfix daggers: {result.get('reason', result['status'])}")
    # Negation associates right in the parser, as in admission: a book infix in the negation group
    # reads under a prefix negation and nests to the right, and a row may restate that association but not give
    # it another.
    turnstile = row("turnstile", "p ⊣ q", "pq", ["⊣"], "negation")
    under, grouped_under, chain, grouped_chain, restated = execute(exe, export, [
        read("¬ P ⊣ Q", turnstile), read("¬ (P ⊣ Q)", turnstile), read("P ⊣ Q ⊣ R", turnstile),
        read("P ⊣ (Q ⊣ R)", turnstile), read("P ⊣ Q", {**turnstile, "groups": [["negation", "right"]]})])
    if not same(under, grouped_under):
        raise ValueError(f"a book infix in negation lost its reading under ¬: {under.get('reason', under['status'])}")
    if not same(chain, grouped_chain):
        raise ValueError(f"a book infix in negation does not nest to the right: {chain.get('reason', chain['status'])}")
    if restated["status"] != "read":
        raise ValueError(f"restating negation's association was refused: {restated.get('reason', restated['status'])}")
    refusals([(read("P ⊣ Q", {**turnstile, "groups": [["negation", "neither"]]}), "admission: G1 at Book.turnstile")],
             exe, export)
    refusals([(read("P", {**paint, "parameters": [bad]}),
               "bookRows[0].parameters[0]: a preceding field takes written arguments")
              for bad in ("infer", "instance")], exe, export)
    refusals([(read("P", {**paint, "parameters": [0, 0]}), "bookRows[0].parameters[1]: invalid field permutation"),
              (read("P", {**paint, "parameters": []}), "bookRows[0].parameters: invalid field permutation")],
             exe, export)

    print("Passed field separators, fixed and book spacing, postfix calls, ordinary brackets, and restriction.", flush=True)


def article_readings(exe: Path, export: Path, sample: Request) -> None:
    binary = logical_row("copula", "◇", "And")
    nodes: Graph = [*binary["nodes"], ["forall", ["c"], "explicit", 0, binary["type"]]]
    variables: list[Local] = [{"name": [n], "type": i, "value": None, "nondep": None,
                               "binder": "explicit", "kind": "default"}
                              for n, i in [("f", 3), ("x", 0), ("y", 0), ("z", 0), ("w", 0), ("a", 0)]]

    def phrase(name: str, text: str, fields: str, group: str) -> BookRow:
        row: BookRow = {**binary, "owner": ["Book", name], "group": group, "groups": [],
                        "pattern": {"written": text, "symbols": [], "fields": [[n, "term"] for n in fields]}}
        if len(fields) == 3:
            return {**row, "target": 0, "nodes": nodes, "type": 3, "parameters": [0, 1, 2]}
        return row

    article = phrase("article", "p is a sum of q", "pq", "relation")
    copula = phrase("copula", "p is q", "pq", "relation")
    ternary = phrase("sumWith", "p sum of q with r", "pqr", "addition")
    paired = phrase("withPair", "p with q", "pq", "product")
    rows = [article, copula, ternary, paired]
    scope: Scope = {**sample["scope"], "opens": [], "moduleConstants": []}
    q: Request = {**sample, "scope": scope, "telescope": variables, "nodes": nodes, "instances": [],
                  "generalize": False, "expected": None, "source": "x is a sum of y with z"}
    # Every declaration order must fail at the first conflict and name the conditions it violates.
    refusals([({**q, "source": " ∧ ".join([q["source"]] * n), "bookRows": rows},
               "admission: L at Book.article, with Book.copula, the fixed row 'article', Book.sumWith")
              for n in (2, 8)], exe, export)
    orders = list(permutations(rows))
    for order, result in zip(orders, execute(exe, export, [{**q, "bookRows": list(order)} for order in orders]),
                             strict=True):
        # A3b needs both sumWith and withPair. L needs article, copula and sumWith.
        # Only the first completed conflicts can be reported by incremental admission.
        a3b = max(order.index(ternary), order.index(paired))
        lexical = max(order.index(article), order.index(copula), order.index(ternary))
        first = min(a3b, lexical)
        expected = {name for name, index in (("A3b", a3b), ("L", lexical)) if index == first}
        if (result["status"] != "refused" or conditions(result) != expected
                or not result["reason"].startswith(f"bookRows[{first}].pattern.written ")):
            raise ValueError(f"the four article rows in order {[r['owner'] for r in order]}: "
                             f"{result.get('reason', result['status'])}")
    print("Admission refuses the four article rows in every declaration order, as step 5's reference does.", flush=True)
