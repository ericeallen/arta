"""An accepted record reports its target, each input's digest, the challenge, the replayed
solution, the kernel's answer and the installation, and with any one of them absent it does not
validate; nor does one that reports a failed Arta rules audit. Every record the controls wrote,
whatever its verdict, validates against the release schema.

Usage: accepted.py SCHEMA RECORDS..., where each RECORDS file holds records that the
statement-page controls wrote, one per line.
"""
import json
from pathlib import Path
import sys

from jsonschema import Draft202012Validator

# An unobserved fact is null on the wire.
ABSENT = None
REPORTED = ("target", "challengeObservedSha256", "solution_export", "kernel", "installation")
FAILED_AUDIT = {"result": "fail", "reason": "rule 7 failed"}


def absences(record: dict[str, object]) -> list[tuple[str, dict[str, object]]]:
    """Each way of leaving out one fact that an accepted record reports."""
    cases: list[tuple[str, dict[str, object]]] = [(f"without {field}", {**record, field: ABSENT}) for field in REPORTED]
    inputs = record["inputs"]
    if not isinstance(inputs, list):
        raise ValueError("an accepted record without an input list")
    for index, item in enumerate(inputs):
        if not isinstance(item, dict):
            raise ValueError(f"an accepted record holds an input it did not observe: {item!r}")
        changed = [*inputs[:index], {**item, "observedSha256": ABSENT}, *inputs[index + 1:]]
        cases.append((f"without the digest of input {index}", {**record, "inputs": changed}))
    return cases


def contradictions(record: dict[str, object]) -> list[tuple[str, dict[str, object]]]:
    """Each fact an accepted record cannot report."""
    return [("with a failed rules audit", {**record, "Arta rules": FAILED_AUDIT})]


def main(schema_file: Path, record_files: list[Path]) -> int:
    schema = json.loads(schema_file.read_bytes())
    Draft202012Validator.check_schema(schema)
    validator = Draft202012Validator(schema)
    records: list[dict[str, object]] = [
        json.loads(line) for records in record_files for line in records.read_bytes().splitlines()]
    problems = [f"an invalid record: {error.message}: {json.dumps(record)}"
                for record in records for error in validator.iter_errors(record)]
    accepted = [record for record in records if str(record["verdict"]).startswith("accepted")]
    if not accepted:
        problems.append("no accepted record to check")
    problems += [f"an accepted record validated {what}: {json.dumps(record)}"
                 for record in accepted for what, changed in [*absences(record), *contradictions(record)]
                 if validator.is_valid(changed)]
    for problem in problems:
        print(problem, file=sys.stderr)
    if problems:
        return 1
    print(f"{len(records)} records validate; none of the {len(accepted)} accepted ones validates with an absent"
          " target, input digest, challenge, replayed solution, kernel answer or installation, or with a failed"
          " rules audit.")
    return 0


if __name__ == "__main__":
    match sys.argv[1:]:
        case [schema_file, *record_files] if record_files:
            sys.exit(main(Path(schema_file), [Path(name) for name in record_files]))
        case _:
            sys.exit("usage: accepted.py SCHEMA RECORDS...")
