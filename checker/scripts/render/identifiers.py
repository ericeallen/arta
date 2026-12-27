"""The Greek letter spellings, the library's names of the number sets, and the book heading/number patterns, shared by
rendering and headers."""

from typing import Final

GREEK: Final[dict[str, str]] = {
    "α": "alpha", "β": "beta", "γ": "gamma", "δ": "delta", "ε": "varepsilon", "ϵ": "epsilon",
    "ζ": "zeta", "η": "eta", "θ": "theta", "ϑ": "vartheta", "ι": "iota", "κ": "kappa",
    "μ": "mu", "ν": "nu", "ξ": "xi", "π": "pi", "ρ": "rho", "σ": "sigma", "τ": "tau",
    "υ": "upsilon", "φ": "varphi", "ϕ": "phi", "χ": "chi", "ψ": "psi", "ω": "omega",
    "Γ": "Gamma", "Δ": "Delta", "Θ": "Theta", "Λ": "Lambda", "Ξ": "Xi", "Π": "Pi",
    "Σ": "Sigma", "Υ": "Upsilon", "Φ": "Phi", "Ψ": "Psi", "Ω": "Omega",
}
# Fortress's rule: a name that spells a Greek letter is that letter.
GREEK_NAMES: Final = frozenset(GREEK.values()) | {"epsilon", "phi", "lambda"}

# The names that Lean's library gives to the number sets, each with the TeX of its set.
NUMBER_SETS: Final[dict[str, str]] = {
    "Nat": r"\mathbb{N}", "Int": r"\mathbb{Z}", "Rat": r"\mathbb{Q}", "Real": r"\mathbb{R}", "Complex": r"\mathbb{C}",
}

# Parts are adjacent to their number; the title follows the declaration's name instead.
NUMBER_PART: Final = r"\((?:[a-z]|[ivxlcdm]+)\)"
BOOK_NUMBER: Final = rf"\d+(?:\.\d+)?(?:[eE][+-]?\d+)?(?:{NUMBER_PART})?"
CHAPTER_NUMBER: Final = rf"\d+\.\d+(?:{NUMBER_PART})?"
HEADING_WORDS: Final = ("Theorem", "Lemma", "Proposition", "Corollary", "Example", "Exercise",
                        "Conjecture", "Definition")
