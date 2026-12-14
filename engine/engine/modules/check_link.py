"""Verify the compiled modular worker binary stays free of proof-library code.

Checks that the linked symbol table includes `initialize_artaModules_Worker`, excludes
`ArtaEngineSoundness` and `ConLeche.MainTheorem`, and keeps only the `ConLeche.Verify` initializers
(`REACH_VERIFY`) required by `ConLeche.Driver.Reach`.
"""

import os
from pathlib import Path
import sys

from engine.runtime.build import symbols


# The pinned ConLeche.Driver.Reach imports Verify.Cached.DeclNames. These
# initializers form its transitive Verify dependencies in the worker.
REACH_VERIFY = {
    "AbstractRange", "Cached_DeclNames", "Cached_Erase", "Cached_GuardsC",
    "Cached_IndWalksC", "Cached_OpsC", "Cached_WalkersC", "EnvBound",
    "InstList", "Shift", "Subst",
}


def check(binary: Path) -> None:
    """Inspect `binary`'s linked symbols for the worker entry point and forbidden proof modules."""
    linked = symbols(binary, dict(os.environ))
    if "initialize_artaModules_Worker" not in linked:
        raise ValueError("missing modular worker initializer")
    verify = "initialize_con_x2dleche_ConLeche_Verify_"
    extra = {s.removeprefix(verify) for s in linked if s.startswith(verify)} - REACH_VERIFY
    proofs = {s for s in linked if "ArtaEngineSoundness" in s or "ConLeche_MainTheorem" in s}
    if extra or proofs:
        raise ValueError(f"proof library linked into the modular worker: {min(extra | proofs)}")
    print("Modular worker link passed the proof-library check.", flush=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
