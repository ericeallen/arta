# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Codecs: one value per type that both parses and renders JSON, so a reader and a
writer of a format cannot disagree. Every parse is total: it names the JSON path of
the first problem instead of guessing, and no field has a default."""
from __future__ import annotations

import copy
import json
import re
from collections.abc import Callable, Sequence
from dataclasses import dataclass, fields
from enum import Enum
from typing import Final, Generic, TypeVar, cast

type JSON = None | bool | int | float | str | list[JSON] | dict[str, JSON]

T = TypeVar("T")
E = TypeVar("E", bound=Enum)


@dataclass(frozen=True)
class FormatError:
    """Why a document is not in its format: the JSON path of the first problem and what it is."""
    path: str
    message: str

    def __str__(self) -> str:
        return f"{self.path}: {self.message}"


class Refusal(Exception):
    def __init__(self, path: str, message: str) -> None:
        super().__init__(f"{path}: {message}")
        self.error = FormatError(path, message)





@dataclass(frozen=True)
class Codec(Generic[T]):
    parse: Callable[[JSON, str], T]
    render: Callable[[T], JSON]


def describe(value: JSON) -> str:
    return type(value).__name__ if value is not None else "null"


def parse_nat(value: JSON, path: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise Refusal(path, f"expected a natural number, found {describe(value)}")
    return value


def parse_int(value: JSON, path: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise Refusal(path, f"expected an integer, found {describe(value)}")
    return value


def parse_bool(value: JSON, path: str) -> bool:
    if not isinstance(value, bool):
        raise Refusal(path, f"expected a boolean, found {describe(value)}")
    return value


def parse_string(value: JSON, path: str) -> str:
    if not isinstance(value, str):
        raise Refusal(path, f"expected a string, found {describe(value)}")
    return value


def identity(value: T) -> T:
    return value


def parse_object(value: JSON, path: str) -> dict[str, JSON]:
    """Any JSON object, kept as written: for a record another program owns."""
    if not isinstance(value, dict):
        raise Refusal(path, f"expected an object, found {describe(value)}")
    return copy.deepcopy(value)


JSON_OBJECT: Final[Codec[dict[str, JSON]]] = Codec(parse_object, lambda value: copy.deepcopy(value))
JSON_VALUE: Final[Codec[JSON]] = Codec(lambda value, _path: copy.deepcopy(value), copy.deepcopy)
NAT: Final[Codec[int]] = Codec(parse_nat, identity)
INT: Final[Codec[int]] = Codec(parse_int, identity)
BOOL: Final[Codec[bool]] = Codec(parse_bool, identity)
STRING: Final[Codec[str]] = Codec(parse_string, identity)


def pattern(regex: str, what: str) -> Codec[str]:
    compiled = re.compile(regex)

    def parse(value: JSON, path: str) -> str:
        text = parse_string(value, path)
        if compiled.fullmatch(text) is None:
            raise Refusal(path, f"expected {what}, found {text!r}")
        return text
    return Codec(parse, identity)


NAME: Final = pattern(r"\S(?:.*\S)?", "a nonempty name without surrounding space")
IDENT: Final = pattern(r"[A-Za-z0-9_.:-]+", "an identity of letters, digits and _.:-")
SHA256: Final = pattern(r"[0-9a-f]{64}", "a lowercase SHA-256 digest")
RELATIVE_PATH: Final = pattern(r"(?!/)(?!.*(?:^|/)\.\.(?:/|$))[^\x00]+", "a relative path without ..")


def list_of(item: Codec[T]) -> Codec[tuple[T, ...]]:
    def parse(value: JSON, path: str) -> tuple[T, ...]:
        if not isinstance(value, list):
            raise Refusal(path, f"expected a list, found {describe(value)}")
        return tuple(item.parse(element, f"{path}[{index}]") for index, element in enumerate(value))

    def render(values: tuple[T, ...]) -> JSON:
        return [item.render(element) for element in values]
    return Codec(parse, render)


def optional(item: Codec[T]) -> Codec[T | None]:
    def parse(value: JSON, path: str) -> T | None:
        return None if value is None else item.parse(value, path)

    def render(value: T | None) -> JSON:
        return None if value is None else item.render(value)
    return Codec(parse, render)


def enum_of(kind: type[E]) -> Codec[E]:
    by_value = {member.value: member for member in kind}

    def parse(value: JSON, path: str) -> E:
        if not isinstance(value, str) or value not in by_value:
            raise Refusal(path, f"expected one of {sorted(by_value)}, found {value!r}")
        return by_value[value]

    def render(member: E) -> JSON:
        return cast(str, member.value)
    return Codec(parse, render)


def fields_of(value: JSON, path: str, keys: Sequence[str]) -> dict[str, JSON]:
    if not isinstance(value, dict):
        raise Refusal(path, f"expected an object, found {describe(value)}")
    missing = [key for key in keys if key not in value]
    if missing:
        raise Refusal(path, f"missing field {missing[0]!r}")
    extra = sorted(set(value) - set(keys))
    if extra:
        raise Refusal(path, f"unknown field {extra[0]!r}")
    return value


def camel(name: str) -> str:
    head, *rest = name.split("_")
    return head + "".join(part.capitalize() for part in rest)


def struct(structure: type[T], /, **codecs: Codec[object]) -> Codec[T]:
    """A record whose JSON keys are its field names in camelCase, every one required."""
    names = [field.name for field in fields(cast(type, structure))]
    if sorted(names) != sorted(codecs):
        raise TypeError(f"codecs for {structure.__name__} do not match its fields")
    keys = [camel(name) for name in names]

    def parse(value: JSON, path: str) -> T:
        document = fields_of(value, path, keys)
        return structure(**{name: codecs[name].parse(document[key], f"{path}.{key}")
                       for name, key in zip(names, keys, strict=True)})

    def render(value: T) -> JSON:
        return {key: codecs[name].render(getattr(value, name))
                for name, key in zip(names, keys, strict=True)}
    return Codec(parse, render)


def tagged(value: JSON, path: str) -> tuple[str, JSON]:
    """An object with exactly one key, which names the variant."""
    if not isinstance(value, dict) or len(value) != 1:
        raise Refusal(path, f"expected an object with one variant key, found {describe(value)}")
    ((tag, payload),) = value.items()
    return tag, payload


def pair(value: JSON, path: str, size: int) -> list[JSON]:
    if not isinstance(value, list) or len(value) != size:
        raise Refusal(path, f"expected a list of {size}")
    return value


def erase(item: Codec[T]) -> Codec[object]:
    return cast(Codec[object], item)



def _no_duplicate_keys(pairs: list[tuple[str, JSON]]) -> dict[str, JSON]:
    result: dict[str, JSON] = {}
    for key, value in pairs:
        if key in result:
            raise Refusal("$", f"duplicate key {key!r}")
        result[key] = value
    return result


def _no_constant(name: str) -> JSON:
    raise Refusal("$", f"{name} is not JSON")


def parse_json(raw: bytes) -> JSON:
    """Strict JSON: UTF-8, no duplicate keys, no NaN or Infinity."""
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as error:
        raise Refusal("$", f"not UTF-8: {error}") from None
    try:
        return cast(JSON, json.loads(text, object_pairs_hook=_no_duplicate_keys,
                                     parse_constant=_no_constant))
    except json.JSONDecodeError as error:
        raise Refusal("$", f"not JSON: {error}") from None
