"""Wire types and subprocess client for the fixed Arta reader."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Final, NotRequired, TypeAlias, TypedDict, cast

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from engine.gate import Supervised  # noqa: E402

# captured_names.py gives one reader run, its export load and a batch of thousands of answers, 120 s.
# Each request here gets that long to be written and answered, the first one's including the load.
ANSWER_SECONDS: Final = 120


def run_seconds(requests: int) -> int:
    """How long one reader may take to load its export, answer `requests` requests and exit."""
    return ANSWER_SECONDS * (requests + 1)


Name: TypeAlias = list[str | int]
Json: TypeAlias = str | int | bool | None | list["Json"] | dict[str, "Json"]
Node: TypeAlias = list[Json]
Graph: TypeAlias = list[Node]


class Local(TypedDict):
    name: Name
    type: int
    value: int | None
    binder: str
    kind: str
    nondep: bool | None


Instance = TypedDict("Instance", {"class": Name, "term": int})


class Scope(TypedDict):
    """A request's scope holds exactly one of `module` and `bindings`; a capture's may hold both
    (`request_scope`)."""
    module: NotRequired[Name]
    namespace: Name
    opens: list[Node]
    options: NotRequired[list[Node]]  # Lean capture only, removed by request_scope.
    scoped: list[Name]
    moduleConstants: list[Name]
    bindings: NotRequired[list[tuple[Name, list[str | tuple[str, list[Name]]]]]]


class AuthoredBody(TypedDict):
    body: int


class DeclaredType(TypedDict):
    target: Name | int | AuthoredBody
    nodes: Graph
    type: int


class BookRow(DeclaredType):
    owner: Name
    pattern: dict[str, Json]
    group: Json
    groups: list[Node]
    tighter: list[Node]
    parameters: list[str | int]


class Request(TypedDict):
    version: int
    source: str
    start: int
    generalize: bool
    quotation: bool
    bookRows: list[BookRow]
    nodes: Graph
    scope: Scope
    telescope: list[Local]
    instances: list[Instance]
    expected: int | None


class PathWitness(TypedDict):
    primary: int
    alternative: int
    type: int
    normal: int


class Answer(TypedDict, total=False):
    status: str
    reason: str
    nodes: Graph
    expression: int
    parenthesized: str
    closed: int
    paths: list[PathWitness]
    rows: list[Name]


def request_scope(captured: Scope) -> Scope:
    """Lean uses options when capturing bindings. Send the resulting bindings or the
    fallback module, leaving the options in the capture."""
    scope = captured.copy()
    scope.pop("options", None)
    if "bindings" in scope:
        scope.pop("module", None)
    return scope


def execute(exe: Path, export: Path, requests: list[Request]) -> list[Answer]:
    """One reader's answers to `requests`, in order. Each request is written and answered within
    `ANSWER_SECONDS`, and the reader then exits within that long again; otherwise its process group
    is stopped and the call fails."""
    answers: list[Answer] = []
    with Supervised([exe, export], timeout=run_seconds(len(requests)),
                    stdin=subprocess.PIPE, stdout=subprocess.PIPE) as reader:
        assert reader.stdin is not None and reader.stdout is not None
        for i, req in enumerate(requests, 1):
            deadline = time.monotonic() + ANSWER_SECONDS
            try:
                reader.stdin.write((json.dumps(req, ensure_ascii=False) + "\n").encode(), deadline)
                line = reader.stdout.readline(deadline)
            except subprocess.TimeoutExpired as error:
                raise RuntimeError(f"reader gave no answer within {ANSWER_SECONDS} s "
                                   f"at request {i} of {len(requests)}") from error
            if not line:
                raise RuntimeError(f"reader exited {reader.wait(deadline)} at request {i} of {len(requests)}")
            answers.append(cast(Answer, json.loads(line)))
            if i % 50 == 0 or i == len(requests):
                print(f"Read {i}/{len(requests)} requests", flush=True)
        reader.stdin.close()
        deadline = time.monotonic() + ANSWER_SECONDS
        if reader.stdout.read_chunk(deadline) or reader.wait(deadline) != 0:
            raise RuntimeError("extra reader output or unsuccessful exit")
    return answers
