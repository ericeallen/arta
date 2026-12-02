"""Express the frozen sources in the record presentation checked by RecordIso.lean."""

from __future__ import annotations

import sys
from pathlib import Path


def in_record_coordinates(source: str) -> str:
    # Only the two branch payload types and their projections change coordinates.
    # Numeric projections on SplitPart still elaborate to its first and second fields.
    return (
        source.replace("List (Name × Proof)", "List (SplitPart Proof)")
        .replace("List (Name × List Name × Proof)", "List (CaseArm Proof)")
        .replace("arms[i]!.2.1", "arms[i]!.binders")
        .replace("arms[i]!.2.2", "arms[i]!.proof")
        .replace("parts.map Prod.fst", "parts.map SplitPart.label")
        .replace("(parts.take i).map Prod.fst", "(parts.take i).map SplitPart.label")
        # RecordIso restores this proof from the immediately preceding alignment.
        .replace("(d.side = none → sideJ = none ∧ sideTerm = none) → ", "")
        .replace(".Cases _ _ side _ _ arms", ".Cases _ _ side _ arms")
        .replace("presence side absent ", "presence side ")
        .replace("ProofOrSlot", "ProofOrObligation")
        .replace("SlotOwnsCloser", "ObligationOwnsCloser")
    )


# Lean discards anonymous examples during elaboration. Give the six archived
# examples the same names as the live regression theorems, preserving the proofs.
EXAMPLE_NAMES = {
    "Sanity.lean": (
        "subst_preserves_free_replacement", "lambda_closes_only_binder", "no_automatic_equation_mark",
    ),
    "OutlineCloserAudit.lean": (
        "raw_reading_owns_no_closer", "block_inherits_no_closer", "closure_contains_unlisted_dependency",
    ),
}

# Replay the seven reviewed pieces of notation on the historical declarations.
# Their macro bodies are syntax templates. Even the added U argument is quoted,
# so replay does not change an archived judgment or use the notation in its proofs.
HOST_NOTATION = """scoped notation:45 H:46 " ⟦" Sg:46 "; " U:46 "; " Γ:46 " ⊢ " a:46 " : " A:46 "⟧" => Host.typing H Sg U Γ a A
scoped notation:45 H:46 " ⟦" Sg:46 "; " U:46 "; " Γ:46 " ⊢ " a:46 " ≡ " b:46 "⟧" => Host.equal H Sg U Γ a b
"""
RULE_NOTATION = """scoped notation:45 Γ:46 " ⊢ " p:46 " ⇐ " G:46 " ⇝ " e:46 =>
  Judgment.mk Γ (Subject.proof p) G e
scoped notation:45 Γ:46 " ⊢ₒ " R:46 " ; " J:46 " ⇐ " ψ:46 " ⇝ " e:46 =>
  Judgment.mk Γ (Subject.obligation R J) ψ e
scoped notation:45 Γ:46 " ⊢ⱼ " j:46 " ⇒ " e:46 " : " ψ:46 =>
  Judgment.mk Γ (Subject.just j) ψ e
scoped notation:45 Γ:46 " ⊢ₐ " a:46 " ⇒ " e:46 " ⇐ " A:46 =>
  Judgment.mk Γ (Subject.argument a) A e
scoped notation:45 Γ:46 " ⊢ᵦ " b:46 " ⇒ " e:46 " ⇐ " A:46 =>
  Judgment.mk Γ (Subject.component b) A e
"""


def name_examples(source: str, names: tuple[str, ...]) -> str:
    examples = source.split("\nexample ")
    if len(examples) != len(names) + 1:
        raise ValueError("the number of archived examples changed")
    return examples[0] + "".join(
        f"\ntheorem {name} {rest}" for name, rest in zip(names, examples[1:])
    )


def transport(root: Path) -> None:
    for path in sorted((root / "Arta").glob("*.lean")):
        original = path.read_text()
        source = in_record_coordinates(original)
        if path.name in EXAMPLE_NAMES:
            source = name_examples(source, EXAMPLE_NAMES[path.name])
        if path.name == "Host.lean":
            source = source.replace("namespace Host\n", HOST_NOTATION + "\nnamespace Host\n")
        if path.name == "Rules.lean":
            source = source.replace("/-- Single derivation family", RULE_NOTATION + "\n/-- Single derivation family")
        if path.name == "Syntax.lean":
            # This is the entire change to the recursive grammar. Repr and the
            # default value use the same product coordinates as their old instances.
            records = """structure SplitPart (P : Type) where
  label : Name
  proof : P
  deriving Inhabited
instance [Repr P] : Repr (SplitPart P) where
  reprPrec p := reprPrec (p.label, p.proof)

structure CaseArm (P : Type) where
  caseName : Name
  binders : List Name
  proof : P
  deriving Inhabited
instance [Repr P] : Repr (CaseArm P) where
  reprPrec a := reprPrec (a.caseName, a.binders, a.proof)
"""
            source = source.replace("end Head\nmutual", f"end Head\n{records}\nmutual")
        if source != original:
            path.write_text(source)


if __name__ == "__main__":
    transport(Path(sys.argv[1]))
