"""Untrusted hole-free agreement export builder for `arta-kernel --agreement`."""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
from typing import Any, TypedDict

Name = tuple[str | int, ...]

REGISTRY_PATH = Path(__file__).resolve().with_name("registry.json")


class RegistryEntry(TypedDict):
    key: str
    heading: list[str | int]
    reference: list[str | int]
    declHash: str
    levels: int
    exportSha256: str


class RegistryData(TypedDict):
    entries: list[RegistryEntry]


def format_row(obj: dict[str, Any]) -> str:
    """Emit one format-3.1.0 NDJSON row in Arena's canonical compressed form."""
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n"


def parse_name(dotted: str) -> Name:
    return tuple(dotted.split("."))


def name_to_list(name: Name) -> list[str | int]:
    return list(name)


def agreement_name(heading: Name) -> Name:
    return ("_arta_reference", *heading)


def load_registry(path: Path = REGISTRY_PATH) -> RegistryData:
    data: RegistryData = json.loads(path.read_text(encoding="utf-8"))
    return data


def find_registry_entry(registry: RegistryData, heading: Name) -> RegistryEntry:
    wanted = list(heading)
    for entry in registry["entries"]:
        if entry["heading"] == wanted:
            return entry
    raise ValueError(f"heading not found in registry: {'.'.join(map(str, heading))}")


@dataclass
class ExportScan:
    names: dict[int, Name]
    name_count: int
    level_count: int
    expr_count: int
    level_rows: dict[int, dict[str, Any]]
    expr_rows: dict[int, dict[str, Any]]
    decls: list[tuple[str, dict[str, Any]]]
    declared: set[Name]
    heading_params: dict[Name, list[Name]]
    heading_types: dict[Name, int]


def _decl_names(tag: str, fields: dict[str, Any], names: dict[int, Name]) -> list[Name]:
    if tag == "inductive":
        out: list[Name] = []
        for part in ("types", "ctors", "recs"):
            for item in fields[part]:
                out.append(names[int(item["name"])])
        return out
    return [names[int(fields["name"])]]


def scan_export(path: Path, *, keep_tables: bool = True) -> ExportScan:
    names: dict[int, Name] = {0: ()}
    name_count = 0
    level_count = 0
    expr_count = 0
    level_rows: dict[int, dict[str, Any]] = {}
    expr_rows: dict[int, dict[str, Any]] = {}
    decls: list[tuple[str, dict[str, Any]]] = []
    declared: set[Name] = set()
    heading_params: dict[Name, list[Name]] = {}
    heading_types: dict[Name, int] = {}

    with path.open("r", encoding="utf-8") as stream:
        first = True
        for line in stream:
            if first:
                first = False
                continue
            row: dict[str, Any] = json.loads(line)
            if "in" in row:
                idx = int(row["in"])
                name_count += 1
                if "str" in row:
                    edge = row["str"]
                    names[idx] = names[int(edge["pre"])] + (str(edge["str"]),)
                elif "num" in row:
                    edge = row["num"]
                    names[idx] = names[int(edge["pre"])] + (int(edge["i"]),)
                else:
                    raise ValueError(f"unknown name row: {row}")
            elif "il" in row:
                idx = int(row["il"])
                level_count += 1
                if keep_tables:
                    level_rows[idx] = row
            elif "ie" in row:
                idx = int(row["ie"])
                expr_count += 1
                if keep_tables:
                    expr_rows[idx] = row
            else:
                if len(row) != 1:
                    raise ValueError(f"unexpected export row: {row}")
                tag, fields = next(iter(row.items()))
                unit_names = _decl_names(tag, fields, names)
                declared.update(unit_names)
                if tag != "inductive":
                    decl_name = unit_names[0]
                    heading_params[decl_name] = [names[int(p)] for p in fields["levelParams"]]
                    heading_types[decl_name] = int(fields["type"])
                if keep_tables:
                    decls.append((tag, fields))

    return ExportScan(
        names=names,
        name_count=name_count,
        level_count=level_count,
        expr_count=expr_count,
        level_rows=level_rows,
        expr_rows=expr_rows,
        decls=decls,
        declared=declared,
        heading_params=heading_params,
        heading_types=heading_types,
    )


class TailBuilder:
    """Emit re-indexed format-3.1.0 cells and declarations continuing an existing export."""

    def __init__(self, next_in: int, next_il: int, next_ie: int) -> None:
        self.next_in = next_in
        self.next_il = next_il
        self.next_ie = next_ie
        self.rows: list[str] = []
        self.emitted_names: dict[Name, int] = {(): 0}
        self.copied_levels: dict[int, int] = {0: 0}
        self.copied_exprs: dict[int, int] = {}

    def emit_name(self, name: Name) -> int:
        if name in self.emitted_names:
            return self.emitted_names[name]
        parent_idx = self.emit_name(name[:-1])
        idx = self.next_in
        self.next_in += 1
        part = name[-1]
        if isinstance(part, str):
            self.rows.append(format_row({"in": idx, "str": {"pre": parent_idx, "str": part}}))
        else:
            self.rows.append(format_row({"in": idx, "num": {"pre": parent_idx, "i": part}}))
        self.emitted_names[name] = idx
        return idx

    def emit_level_param(self, name_idx: int) -> int:
        idx = self.next_il
        self.next_il += 1
        self.rows.append(format_row({"il": idx, "param": name_idx}))
        return idx

    def emit_level_succ(self, child_idx: int) -> int:
        idx = self.next_il
        self.next_il += 1
        self.rows.append(format_row({"il": idx, "succ": child_idx}))
        return idx

    def emit_expr_sort(self, level_idx: int) -> int:
        idx = self.next_ie
        self.next_ie += 1
        self.rows.append(format_row({"ie": idx, "sort": level_idx}))
        return idx

    def emit_expr_const(self, name_idx: int, level_idxs: list[int]) -> int:
        idx = self.next_ie
        self.next_ie += 1
        self.rows.append(format_row({"ie": idx, "const": {"name": name_idx, "us": level_idxs}}))
        return idx

    def emit_expr_app(self, fn_idx: int, arg_idx: int) -> int:
        idx = self.next_ie
        self.next_ie += 1
        self.rows.append(format_row({"ie": idx, "app": {"fn": fn_idx, "arg": arg_idx}}))
        return idx

    def copy_level(self, src: ExportScan, old_idx: int) -> int:
        if old_idx in self.copied_levels:
            return self.copied_levels[old_idx]
        stack: list[tuple[int, bool]] = [(old_idx, False)]
        while stack:
            cur, expanded = stack.pop()
            if cur in self.copied_levels:
                continue
            row = src.level_rows[cur]
            if "param" in row:
                n_idx = self.emit_name(src.names[int(row["param"])])
                new_idx = self.next_il
                self.next_il += 1
                self.rows.append(format_row({"il": new_idx, "param": n_idx}))
                self.copied_levels[cur] = new_idx
            elif "succ" in row:
                child = int(row["succ"])
                if not expanded:
                    stack.append((cur, True))
                    stack.append((child, False))
                else:
                    new_idx = self.next_il
                    self.next_il += 1
                    self.rows.append(format_row({"il": new_idx, "succ": self.copied_levels[child]}))
                    self.copied_levels[cur] = new_idx
            elif "max" in row or "imax" in row:
                tag = "max" if "max" in row else "imax"
                a, b = int(row[tag][0]), int(row[tag][1])
                if not expanded:
                    stack.append((cur, True))
                    stack.append((b, False))
                    stack.append((a, False))
                else:
                    new_idx = self.next_il
                    self.next_il += 1
                    self.rows.append(
                        format_row({"il": new_idx, tag: [self.copied_levels[a], self.copied_levels[b]]})
                    )
                    self.copied_levels[cur] = new_idx
            else:
                raise ValueError(f"unknown level row: {row}")
        return self.copied_levels[old_idx]

    def copy_expr(self, src: ExportScan, old_idx: int) -> int:
        if old_idx in self.copied_exprs:
            return self.copied_exprs[old_idx]
        stack: list[tuple[int, bool]] = [(old_idx, False)]
        while stack:
            cur, expanded = stack.pop()
            if cur in self.copied_exprs:
                continue
            row = src.expr_rows[cur]
            if "bvar" in row:
                new_idx = self.next_ie
                self.next_ie += 1
                self.rows.append(format_row({"ie": new_idx, "bvar": int(row["bvar"])}))
                self.copied_exprs[cur] = new_idx
            elif "natVal" in row:
                new_idx = self.next_ie
                self.next_ie += 1
                self.rows.append(format_row({"ie": new_idx, "natVal": str(row["natVal"])}))
                self.copied_exprs[cur] = new_idx
            elif "strVal" in row:
                new_idx = self.next_ie
                self.next_ie += 1
                self.rows.append(format_row({"ie": new_idx, "strVal": str(row["strVal"])}))
                self.copied_exprs[cur] = new_idx
            elif "sort" in row:
                l_idx = self.copy_level(src, int(row["sort"]))
                new_idx = self.next_ie
                self.next_ie += 1
                self.rows.append(format_row({"ie": new_idx, "sort": l_idx}))
                self.copied_exprs[cur] = new_idx
            elif "const" in row:
                c = row["const"]
                n_idx = self.emit_name(src.names[int(c["name"])])
                us = [self.copy_level(src, int(u)) for u in c["us"]]
                new_idx = self.next_ie
                self.next_ie += 1
                self.rows.append(format_row({"ie": new_idx, "const": {"name": n_idx, "us": us}}))
                self.copied_exprs[cur] = new_idx
            elif "app" in row:
                fn, arg = int(row["app"]["fn"]), int(row["app"]["arg"])
                if not expanded:
                    stack.append((cur, True))
                    stack.append((arg, False))
                    stack.append((fn, False))
                else:
                    new_idx = self.next_ie
                    self.next_ie += 1
                    self.rows.append(
                        format_row(
                            {"ie": new_idx, "app": {"fn": self.copied_exprs[fn], "arg": self.copied_exprs[arg]}}
                        )
                    )
                    self.copied_exprs[cur] = new_idx
            elif "proj" in row:
                p = row["proj"]
                base = int(p["struct"])
                if not expanded:
                    stack.append((cur, True))
                    stack.append((base, False))
                else:
                    n_idx = self.emit_name(src.names[int(p["typeName"])])
                    new_idx = self.next_ie
                    self.next_ie += 1
                    self.rows.append(
                        format_row(
                            {
                                "ie": new_idx,
                                "proj": {
                                    "typeName": n_idx,
                                    "idx": int(p["idx"]),
                                    "struct": self.copied_exprs[base],
                                },
                            }
                        )
                    )
                    self.copied_exprs[cur] = new_idx
            elif "lam" in row or "forallE" in row:
                tag = "lam" if "lam" in row else "forallE"
                b = row[tag]
                dom, body = int(b["type"]), int(b["body"])
                if not expanded:
                    stack.append((cur, True))
                    stack.append((body, False))
                    stack.append((dom, False))
                else:
                    n_idx = self.emit_name(src.names[int(b["name"])])
                    new_idx = self.next_ie
                    self.next_ie += 1
                    self.rows.append(
                        format_row(
                            {
                                "ie": new_idx,
                                tag: {
                                    "name": n_idx,
                                    "binderInfo": str(b["binderInfo"]),
                                    "type": self.copied_exprs[dom],
                                    "body": self.copied_exprs[body],
                                },
                            }
                        )
                    )
                    self.copied_exprs[cur] = new_idx
            elif "letE" in row:
                b = row["letE"]
                ty, val, body = int(b["type"]), int(b["value"]), int(b["body"])
                if not expanded:
                    stack.append((cur, True))
                    stack.append((body, False))
                    stack.append((val, False))
                    stack.append((ty, False))
                else:
                    n_idx = self.emit_name(src.names[int(b["name"])])
                    new_idx = self.next_ie
                    self.next_ie += 1
                    self.rows.append(
                        format_row(
                            {
                                "ie": new_idx,
                                "letE": {
                                    "name": n_idx,
                                    "nondep": bool(b["nondep"]),
                                    "type": self.copied_exprs[ty],
                                    "value": self.copied_exprs[val],
                                    "body": self.copied_exprs[body],
                                },
                            }
                        )
                    )
                    self.copied_exprs[cur] = new_idx
            else:
                raise ValueError(f"unknown expr row: {row}")
        return self.copied_exprs[old_idx]

    def _remap_member(self, src: ExportScan, part: str, fields: dict[str, Any]) -> dict[str, Any]:
        out: dict[str, Any] = {
            "name": self.emit_name(src.names[int(fields["name"])]),
            "type": self.copy_expr(src, int(fields["type"])),
            "levelParams": [self.emit_name(src.names[int(p)]) for p in fields["levelParams"]],
        }
        if "value" in fields:
            out["value"] = self.copy_expr(src, int(fields["value"]))
        if "all" in fields:
            out["all"] = [self.emit_name(src.names[int(n)]) for n in fields["all"]]
        if "ctors" in fields:
            out["ctors"] = [self.emit_name(src.names[int(n)]) for n in fields["ctors"]]
        if "induct" in fields:
            out["induct"] = self.emit_name(src.names[int(fields["induct"])])
        if "rules" in fields:
            out["rules"] = [
                {
                    "ctor": self.emit_name(src.names[int(r["ctor"])]),
                    "nfields": int(r["nfields"]),
                    "rhs": self.copy_expr(src, int(r["rhs"])),
                }
                for r in fields["rules"]
            ]
        for key in (
            "isUnsafe",
            "hints",
            "safety",
            "kind",
            "numParams",
            "numIndices",
            "numNested",
            "isRec",
            "isReflexive",
            "cidx",
            "numFields",
            "numMotives",
            "numMinors",
            "k",
        ):
            if key in fields:
                out[key] = fields[key]
        _ = part
        return out

    def copy_decl(self, src: ExportScan, tag: str, fields: dict[str, Any]) -> None:
        if tag == "inductive":
            remapped = {
                part: [self._remap_member(src, part, item) for item in fields[part]]
                for part in ("types", "ctors", "recs")
            }
            self.rows.append(format_row({"inductive": remapped}))
        else:
            self.rows.append(format_row({tag: self._remap_member(src, tag, fields)}))

    def emit_eq_refl_agreement(
        self,
        agree_name: Name,
        ref_name: Name,
        heading_type_idx: int,
        level_params: list[Name],
    ) -> None:
        """Emit `theorem agree_name.{us} : @Eq.{1} Prop T ref_name.{us} := @Eq.refl.{1} Prop T`."""
        agree_idx = self.emit_name(agree_name)
        ref_idx = self.emit_name(ref_name)
        eq_idx = self.emit_name(("Eq",))
        eq_refl_idx = self.emit_name(("Eq", "refl"))
        level_one = self.emit_level_succ(0)
        prop_expr = self.emit_expr_sort(0)
        eq_const = self.emit_expr_const(eq_idx, [level_one])
        eq_prop = self.emit_expr_app(eq_const, prop_expr)
        eq_prop_t = self.emit_expr_app(eq_prop, heading_type_idx)
        param_names = [self.emit_name(p) for p in level_params]
        param_levels = [self.emit_level_param(p) for p in param_names]
        ref_const = self.emit_expr_const(ref_idx, param_levels)
        agree_type = self.emit_expr_app(eq_prop_t, ref_const)
        refl_const = self.emit_expr_const(eq_refl_idx, [level_one])
        refl_prop = self.emit_expr_app(refl_const, prop_expr)
        agree_val = self.emit_expr_app(refl_prop, heading_type_idx)
        self.rows.append(
            format_row(
                {
                    "thm": {
                        "all": [agree_idx],
                        "levelParams": param_names,
                        "name": agree_idx,
                        "type": agree_type,
                        "value": agree_val,
                    }
                }
            )
        )

    def render(self) -> str:
        return "".join(self.rows)


def build_agreement_export(
    challenge: Path,
    ref_export: Path,
    heading: Name,
    reference: Name,
    out_path: Path,
    agree_name: Name | None = None,
) -> None:
    """Build the hole-free agreement NDJSON export omitting `heading` and adding `ref_export`'s
    missing declarations plus `theorem _arta_reference.K.{us} : @Eq.{1} Prop T R.{us} := @Eq.refl.{1} Prop T`."""
    names: dict[int, Name] = {0: ()}
    name_count = 0
    level_count = 0
    expr_count = 0
    ch_declared: set[Name] = set()
    heading_type_idx: int | None = None
    heading_params: list[Name] | None = None

    with challenge.open("r", encoding="utf-8") as src, out_path.open("w", encoding="utf-8") as dst:
        first = True
        for line in src:
            if first:
                first = False
                dst.write(line)
                continue
            row: dict[str, Any] = json.loads(line)
            if "in" in row:
                idx = int(row["in"])
                name_count += 1
                if "str" in row:
                    edge = row["str"]
                    names[idx] = names[int(edge["pre"])] + (str(edge["str"]),)
                elif "num" in row:
                    edge = row["num"]
                    names[idx] = names[int(edge["pre"])] + (int(edge["i"]),)
                else:
                    raise ValueError(f"unknown name row: {row}")
                dst.write(line)
            elif "il" in row:
                level_count += 1
                dst.write(line)
            elif "ie" in row:
                expr_count += 1
                dst.write(line)
            else:
                if len(row) != 1:
                    raise ValueError(f"unexpected export row: {row}")
                tag, fields = next(iter(row.items()))
                unit_names = _decl_names(tag, fields, names)
                if heading in unit_names:
                    if tag not in ("axiom", "thm"):
                        raise ValueError(f"heading {heading} has unexpected kind {tag}")
                    heading_type_idx = int(fields["type"])
                    heading_params = [names[int(p)] for p in fields["levelParams"]]
                    continue
                ch_declared.update(unit_names)
                dst.write(line)

        if heading_type_idx is None or heading_params is None:
            raise ValueError(f"heading missing from challenge: {'.'.join(map(str, heading))}")

        ref = scan_export(ref_export, keep_tables=True)
        builder = TailBuilder(name_count + 1, level_count + 1, expr_count)
        for tag, fields in ref.decls:
            unit_names = _decl_names(tag, fields, ref.names)
            if not any(n in ch_declared for n in unit_names):
                builder.copy_decl(ref, tag, fields)
        builder.emit_eq_refl_agreement(
            agree_name if agree_name is not None else agreement_name(heading),
            reference,
            heading_type_idx,
            heading_params,
        )
        dst.write(builder.render())
