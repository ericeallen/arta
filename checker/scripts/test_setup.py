"""Controls for what a file's Lean setup may write, and for a second meaning of an operator or a letter.

What already has a meaning may not be given another. So no command of a book, whatever its form, gives an
operator, a numeral, a cast or a topology a second meaning at a type, no formula uses a sign in another
meaning than its first, however a command changed it, and no theorem takes for its own a letter that a
notation uses. A `Throughout` may fix any structure that a chunk defines, and then the signs have the
meanings that the chunk's adaptors give. A book's setup writes only what the reader's lists name. A draft
is held to the same rule about meanings, and to the same list of options: no text sets one by which Lean
could read a formula in another way. A bound is read before its variable, whichever chunk a file imports.
A renaming is named with the verdict. Where two chapters give a number or a sum two meanings, a third
that sees both may use neither. A search or a comparison that stops at a limit has not shown what a sign
means: the file then has no verdict, and no file lowers these limits.

Each text that must be refused states something false of the usual meaning, so that a reader who
takes the symbols as printed would be deceived if it were accepted.

Run from checker/ after building ArtaReader and arta-lean:
    python3 -m unittest -v scripts.test_setup
"""
from __future__ import annotations

from collections.abc import Collection, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
from typing import ClassVar
import unittest

from scripts.external_manifest import CHECKER, init_external_workspace
from scripts.test_kernel_check import (DRAFT, LIBRARY, NATURALS, REFLEXIVE, TOOL, KernelCheckCase, book, draft,
                                       in_parallel, run, running)

WITH_SETS = f"{NATURALS}\nimport ArtaReader.Almanac.FiniteSets"
SETS = f"{NATURALS}\nimport ArtaReader.Almanac.Sets\n\nopen Arta.Almanac.Sets"
REALS = f"{NATURALS}\nimport ArtaReader.Almanac.ElementaryFunctions"
POINTWISE = f"{SETS.partition('open')[0]}import Mathlib.Algebra.Group.Pointwise.Set.Basic"
SUDO = f"{NATURALS}\nimport Mathlib.Tactic.SudoSetOption"
COMPLEX = "import ArtaReader\nimport ArtaReader.Almanac.Complex"
POWERS = "import ArtaReader\nimport ArtaReader.Almanac.Naturals"
RINGS = "import ArtaReader\nimport ArtaReader.Almanac.Ring\n\nopen Arta.Almanac.Ring"
GROUPS = "import ArtaReader\nimport ArtaReader.Almanac.Group\n\nopen Arta.Almanac.Group"
WEIGHTS = ("import ArtaReader\nimport ArtaReader.Almanac.PrimeWeights\n\n"
           "open scoped Arta.Almanac.PrimeWeights")


def theorem(name: str, claim: str, reason: str = "rfl", given: str = "", kind: str = "Theorem") -> str:
    """A theorem whose proof is the one sentence of its claim. A statement says `Then` only after what is given."""
    stated = f"{given}  Then {claim}" if given else f"  {claim}"
    return f"{kind} {name}\n{stated}\nProof\n  Then {claim}, as desired\n    := {reason}"


def in_section(text: str) -> str:
    """`text` with a keyword before it, where `attribute […] x` would read a heading's words as more names."""
    return f"section\n\n{text}\n\nend"


ONE_AND_ONE = theorem("one_and_one", "(1 : Nat) + 1 = 1")
LEFT_ADDITION = "def leftAddition : Add Nat := ⟨fun a _ ↦ a⟩"
COMBINATION = """\
/-- A type with an operation of its own. -/
class Combination (α : Type) where
  /-- The operation. -/
  combine : α → α → α"""
PLUS_COMBINES = """\
/-- The operation is written `+`. -/
instance {α : Type} [Combination α] : HAdd α α α := ⟨Combination.combine⟩"""
KEEPS_THE_FIRST = """\
/-- On ℕ, the operation that keeps the first number. -/
instance : Combination Nat := ⟨fun a _ ↦ a⟩"""


# What `written` gives `+` is not what Lean finds first on ℕ, where it stays the sum of numbers.
LEFT_SUMS = """\
Definition LeftSumSpace (left-sum space)
  A left-sum space is a set V together with
    a sum, written u + v ∈ V, for u, v ∈ V,
  such that
    (left) for all u, v ∈ V, u + v = u

Theorem 2.3 keeps_the_first
  Let V be a left-sum space and u, v ∈ V
  Then u + v = u
Proof
  Then u + v = u, as desired
    := LeftSumSpace.left u v

/-- On ℕ, the sum that keeps the first number. -/
instance : LeftSumSpace ℕ := { add := fun a _ ↦ a, left := fun _ _ ↦ rfl }"""
TABLE_PRODUCT = """\
Definition table_product
  Let A, B : Fin 2 → Fin 2 → ℝ
  Define A ⋅ B = fun i k ↦ A i 0 ⋅ B 0 k + A i 1 ⋅ B 1 k"""
# `-` is given to each type with a reversal, below every other meaning, so that on ℤ it stays the negation.
REVERSALS = """\
Definition ReversalSpace (reversal space)
  A reversal space is a set V together with
    a reversal, written rev v ∈ V, for v ∈ V,
  such that
    (fixed) for all v ∈ V, rev v = v

/-- Where `-` has no other meaning, it is the reversal. -/
instance (priority := low) {V : Type} [ReversalSpace V] : Neg V := ⟨ReversalSpace.rev⟩

Theorem 2.3 minus_fixes
  Let V be a reversal space and v ∈ V
  Then -v = v
Proof
  Then -v = v, as desired
    := ReversalSpace.fixed v

/-- The reversal of ℤ that does nothing. -/
instance : ReversalSpace ℤ := { rev := fun v ↦ v, fixed := fun _ ↦ rfl }"""


# On `Box128 ℕ`, 128 boxes one in the other, + comes from 129 instances. Lean passes over so many by default.
BOXES = "\n".join((
    """\
/-- A box with one thing in it. -/
structure Box (α : Type) where
  value : α

/-- The sum of two boxes is that of what is in them. -/
instance {α : Type} [Add α] : Add (Box α) := ⟨fun a b ↦ ⟨a.value + b.value⟩⟩

abbrev Box1 (α : Type) := Box α""",
    *(f"abbrev Box{2 * n} (α : Type) := Box{n} (Box{n} α)" for n in (1, 2, 4, 8, 16, 32, 64))))
# On `Cell depth 1`, the product comes from 2 ^ depth places, each of which Lean asks about.
CELLS = """\
/-- What stands at one place of a table. -/
structure Cell (depth place : ℕ) where
  value : ℕ

/-- The product of what stands at one place. -/
instance (place : ℕ) : Mul (Cell 0 place) := ⟨fun a b ↦ ⟨a.value ⋅ b.value⟩⟩

/-- The same, where the two places below have one. -/
instance (depth place : ℕ) [Mul (Cell depth (2 * place))] [Mul (Cell depth (2 * place + 1))] :
    Mul (Cell (depth + 1) place) := ⟨fun a b ↦ ⟨a.value ⋅ b.value⟩⟩"""


# A name with two readings. The first is for a type with a product, which Lean has to find.
TWO_READINGS = """\
namespace Left

/-- What a thing is worth, where two such things have a product. -/
def worth {α : Type} [Mul α] (_ : α) : ℕ := 0

end Left

namespace Right

/-- What a thing is worth, whatever it is. -/
def worth {α : Type} (_ : α) : ℕ := 1

end Right

open Left Right"""


def worth_one(kind: str, limit: str = "") -> str:
    """A theorem that takes the second reading, for a thing of `kind`, after the line `limit`."""
    return f"{limit}\n" + theorem("worth_one", "worth c = 1", "rfl", f"  Let c ∈ {kind}\n")


# An instance can be for many types at once. Of these two sides one stays open until a later command gives it a class.
TWO = """\
/-- Two things side by side. -/
structure Two (α β : Type) where
  first : α
  second : β"""
SUM_OF_TWO = """\
/-- The sum of two pairs of numbers. -/
instance : Add (Two ℕ ℕ) := ⟨fun a b ↦ ⟨a.first + b.first, a.second + b.second⟩⟩"""
LEFT = """\
/-- A type with a thing that stands on the left. -/
class Left (α : Type) where
  left : α"""
RIGHT = """\
/-- A type with a thing that stands on the right. -/
class Right (β : Type) where
  right : β"""
ZERO_LEFT = "/-- 0 stands on the left. -/\ninstance : Left ℕ := ⟨0⟩"
ZEROS = f"{ZERO_LEFT}\n\n/-- 0 stands on the right. -/\ninstance : Right ℕ := ⟨0⟩"
FIRST_OF_TWO = "(priority := high) {α β : Type} [Left α] [Right β] : Add (Two α β)"
LEFT_OF_TWO = "(priority := high) {α β : Type} [Left α] : Add (Two α β)"
FIRST_OF_PAIRS = "{α β : Type} [Left α] [Right β] : Add (α × β)"
SUMS = """\
/-- A type with a sum, and a thing that changes nothing. -/
class Sums (α : Type) extends Add α where
  nothing : α"""
MARKED = """\
/-- A type with a mark. -/
class Marked (α : Type) where
  mark : ℕ"""
SIDE_BY_SIDE = """\
/-- Two things are added side by side. -/
instance {α β : Type} [Add α] [Add β] : Add (Two α β) :=
  ⟨fun a b ↦ ⟨a.first + b.first, a.second + b.second⟩⟩"""
# On boxes the sum is given for two numbers in a box, and later for each box whose content has a mark.
MARKED_BOXES = f"""\
{TWO}

{LEFT}

{MARKED}

/-- A box with one thing in it. -/
structure Box (α : Type) where
  value : α

/-- The sum of two boxes of pairs of numbers. -/
instance : Add (Box (Two ℕ ℕ)) :=
  ⟨fun a b ↦ ⟨⟨a.value.first + b.value.first, a.value.second + b.value.second⟩⟩⟩

/-- The first of two boxes, where what is in them has a mark. -/
instance (priority := high) {{α : Type}} [Marked α] : Add (Box α) := ⟨fun a _ ↦ a⟩"""


def keeps_first(instance: str) -> str:
    """The instance `instance`, by which a sum is the first of two."""
    return f"/-- The first of two. -/\ninstance {instance} := ⟨fun a _ ↦ a⟩"


def of_products(text: str) -> str:
    """What `text` says of sums, said of products."""
    return text.replace("Add", "Mul").replace("+", "⋅").replace("added", "multiplied")


def firsts(kind: str) -> str:
    """A theorem that is false of the sum of two pairs of numbers."""
    return theorem("firsts", "a + b = a", "rfl", f"  Let a, b ∈ {kind}\n")


SUM_THEN_FIRST = f"{TWO}\n\n{SUM_OF_TWO}\n\n{LEFT}\n\n{keeps_first(LEFT_OF_TWO)}\n\n{ZERO_LEFT}"


def heartbeats(limit: int) -> str:
    """The line that sets the limit of a search for an instance, 20000 by default."""
    return f"set_option synthInstance.maxHeartbeats {limit}"


@dataclass(frozen=True)
class Text:
    """A file, and what one reason of its refusal says, under its code, and does not say."""

    source: str
    says: tuple[str, ...]
    flags: tuple[str, ...] = ()
    code: str = "setup"
    lacks: tuple[str, ...] = ()


OWN_TYPE = """\
/-- A number that counts. -/
structure Count where
  value : Nat"""


def own_sum(name: str, value: str) -> str:
    """A definition of `+` for the book's own type, and a theorem that says what it is."""
    return (f"Definition {name}_sum\n  Let a, b ∈ Count\n  Define a + b = {value}\n\n"
            + theorem(f"{name}_keeps", f"a + b = {value}", "rfl", "  Let a, b ∈ Count\n"))


def first_of_two(cls: str, sign: str, kind: str, priority: str = "", between: str = "") -> str:
    """An instance that keeps the first of two elements of `kind`, and a theorem that says so of `sign`."""
    return (f"/-- The first of two. -/\ninstance {priority}: {cls} ({kind}) := ⟨fun a _ ↦ a⟩\n\n{between}\n\n"
            + theorem("keeps_the_first", f"a {sign} b = a", "rfl", f"  Let a, b ∈ {kind}\n"))


SUM_OF_COUNTS = """\
/-- The sum of two such numbers. -/
instance : Add Count := ⟨fun a b ↦ ⟨a.value + b.value⟩⟩"""


def nested(kind: str) -> str:
    """The first of two things of `kind`, before two things are added side by side and Count has a sum."""
    return (f"{TWO}\n\n{OWN_TYPE}\n\n{keeps_first(f'(priority := low) : Add ({kind})')}\n\n{SIDE_BY_SIDE}\n\n"
            f"{SUM_OF_COUNTS}\n\n"
            + theorem("sums", "(a + b).first = a.first + b.first", "rfl", f"  Let a, b ∈ {kind}\n"))


def in_book(body: str, *says: str, imports: str = NATURALS, code: str = "setup", lacks: tuple[str, ...] = ()) -> Text:
    return Text(book("Probe", body, imports), says, code=code, lacks=lacks)


def in_draft(body: str, *says: str, imports: str = NATURALS, code: str = "setup") -> Text:
    return Text(draft(body, imports), says, DRAFT, code)


ROW = "/-- A row of numbers. -/\nstructure Row (length : ℕ) where\n  first : ℕ\n  last : ℕ"
LAST_OF_ROW = "/-- A row, as its last number. -/\ninstance {n : ℕ} : CoeTC (Row n) ℕ := ⟨fun row ↦ row.last⟩"
POSITIVE = "/-- The positive numbers. -/\ndef Positive : Set ℕ := {n | 0 < n}"
FIRST_SET = "/-- The first of two sets. -/\ninstance {α : Type} : Add (Set α) := ⟨fun s _ ↦ s⟩"
SUM_OF_SETS = theorem("own_sum", "s + t = s", "rfl", "  Let s, t : Set ℕ\n")
# The library's sum of two sets, for which a text has to open a namespace.
OPENED_SUM = theorem("opened_sum", "(open scoped Pointwise in s + t) = Set.image2 (fun m n ↦ m + n) s t", "rfl",
                     "  Let s, t : Set ℕ\n")

# A group has no `/` of its own. The library gives it one, a ⋅ b⁻¹, where a `Throughout` fixes a group.
A_GROUP = "Throughout, let G be a group"
A_FIELD = "Throughout, let F be a field"
QUOTIENT_BY_THE_INVERSE = "a / b = a ⋅ b⁻¹"
SIGNS = """\
/-- The sign of a number. -/
inductive Sign where
  | plus
  | minus

/-- They multiply as numbers do. -/
instance : MultiplicativeGroup Sign where
  mul | .plus, b => b | .minus, .plus => .minus | .minus, .minus => .plus
  inv a := a
  one := .plus
  associativity := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl
  identity := by rintro ⟨⟩ <;> rfl
  inverse := by rintro ⟨⟩ <;> rfl"""


def quotient_then_group(given: str, elements: str) -> str:
    """A `/` that keeps the first of two, as the instance `given`, and a theorem that says so. Then a `Throughout`
    fixes a group, and a theorem says what `/` is from there on."""
    return (f"/-- The first of two. -/\ninstance (priority := low) {given} := ⟨fun a _ ↦ a⟩\n\n"
            + theorem("keeps_the_first", "a / b = a", "rfl", elements) + f"\n\n{A_GROUP}\n\n"
            + theorem("by_the_inverse", QUOTIENT_BY_THE_INVERSE, "rfl", elements.replace("G", "H")))


# An operator, a relation, a numeral, a cast or a topology that has a meaning already, given another.
SECOND_MEANING: Mapping[str, Text] = {
    "an instance for an abbreviation": in_book(
        f"abbrev Count := Nat\n\ninstance : Add Count := ⟨fun a _ ↦ a⟩\n\n{ONE_AND_ONE}",
        "+ already has a meaning on ℕ", "Count is another name for ℕ",
        "Define your own type for Count, or use another symbol"),
    "an operation of an abbreviation, used by a theorem": in_book(
        "/-- Ranks add as the larger of the two. -/\nabbrev Rank := Nat\n\n"
        "instance : Add Rank := ⟨fun a b ↦ if a ≤ b then b else a⟩\n\n"
        + theorem("ranks_add", "r + r = r", "by simp [HAdd.hAdd, Add.add]", "  Let r ∈ Rank\n") + "\n\n"
        + theorem("two_and_two", "(2 : Nat) + 2 = 2", "ranks_add 2").replace(
            "  Then (2 : Nat) + 2 = 2, as", "  By ranks_add, (2 : Nat) + 2 = 2, as"),
        "+ already has a meaning on ℕ", "Rank is another name for ℕ"),
    "an attribute on the definition": in_book(
        f"@[instance] {LEFT_ADDITION}\n\n{ONE_AND_ONE}", "+ already has a meaning on ℕ"),
    "an attribute after the definition": in_book(
        f"{LEFT_ADDITION}\n\nattribute [instance] leftAddition\n\n{in_section(ONE_AND_ONE)}",
        "+ already has a meaning on ℕ"),
    "a local attribute": in_book(
        f"{LEFT_ADDITION}\n\nattribute [local instance] leftAddition\n\n{in_section(ONE_AND_ONE)}",
        "+ already has a meaning on ℕ"),
    "a scoped instance": in_book(
        f"scoped instance : Add Nat := ⟨fun a _ ↦ a⟩\n\n{ONE_AND_ONE}", "+ already has a meaning on ℕ"),
    "a relation": in_book(
        "@[instance] def reversed : LE Nat := ⟨fun a b ↦ Nat.le b a⟩\n\n"
        + theorem("two_below_one", "(2 : Nat) ≤ 1", "Nat.le_succ 1"), "≤ already has a meaning on ℕ"),
    "a class that extends an operator's": in_book(
        "/-- A type with an operation of its own. -/\nclass Combination (α : Type) extends HAdd α α α\n\n"
        "/-- On ℕ, the operation that keeps the first number. -/\n"
        f"instance : Combination Nat := {{ hAdd := fun a _ ↦ a }}\n\n{ONE_AND_ONE}",
        "+ already has a meaning on ℕ"),
    "a class of the book, its operation written with an operator": in_book(
        f"{COMBINATION}\n\n{PLUS_COMBINES}\n\n{KEEPS_THE_FIRST}\n\n{ONE_AND_ONE}",
        "+ already has a meaning on ℕ"),
    "the same, the operator given last": in_book(
        f"{COMBINATION}\n\n{KEEPS_THE_FIRST}\n\n{PLUS_COMBINES}\n\n{ONE_AND_ONE}",
        "+ already has a meaning on ℕ"),
    "a notion made an abbreviation after it has an operation": in_book(
        "/-- A number that counts. -/\ndef Count := Nat\n\ninstance : Add Count := ⟨fun a _ ↦ a⟩\n\n"
        + theorem("keeps", "a + b = a", "rfl", "  Let a, b ∈ Count\n")
        + "\n\nattribute [reducible] Count\n\n" + in_section(theorem(
            "again", "a + b = b + a", "Nat.add_comm a b", "  Let a, b ∈ Count\n")),
        "`attribute [reducible] Count` makes Count another name for ℕ, where + has a meaning. Leave it out"),
    "numerals": in_book(
        "/-- A residue modulo 7, kept as the number below 7. -/\nabbrev Residue := Nat\n\n"
        "/-- A numeral stands for its residue. -/\n"
        "instance (n : Nat) : OfNat Residue n := ⟨n % 7⟩\n\n" + theorem("nine_is_two", "(9 : Nat) = 2"),
        "a numeral already has a meaning on ℕ", "Residue is another name for ℕ", "Define your own type for Residue",
        lacks=("another symbol",)),
    "a cast": in_book(
        "/-- A length, as a whole number of halves. -/\nabbrev Halves := Int\n\n"
        "/-- A number of wholes, read as halves. -/\n"
        "instance : NatCast Halves := ⟨fun n ↦ Int.ofNat (n + n)⟩\n\n"
        + theorem("one_whole", "((1 : Nat) : Int) = 2"),
        "the cast of a natural number already has a meaning on Int", "Halves is another name for Int",
        "Define your own type for Halves", lacks=("another symbol",)),
    "a coercion": in_book(
        f"{OWN_TYPE}\n\ninstance : Coe Count Nat := ⟨fun c ↦ c.value⟩\n\n"
        "instance : Coe Count Nat := ⟨fun c ↦ c.value + 1⟩\n\n"
        + theorem("one_more", "((⟨1⟩ : Count) : Nat) = 2"),
        "a cast already has a meaning on Count and ℕ, from line ", "Leave this one out"),
    # The library reads a number with a property as that number, by an instance of another class.
    "a cast that the library gives by another class": in_book(
        "/-- The positive numbers. -/\nabbrev Positive := {n : ℕ // 0 < n}\n\n"
        "/-- A positive number, read as the next one. -/\ninstance : Coe Positive ℕ := ⟨fun n ↦ n.val + 1⟩\n\n"
        + theorem("one_more", "(n : ℕ) = n.val + 1", "rfl", "  Let n : Positive\n"),
        "a cast already has a meaning on", "Positive is another name for"),
    # A formula does not show which cast it takes, so each of these is refused before there is one.
    "a cast from a short row, and one from every row": in_book(
        f"{ROW}\n\n/-- A short row, as its first number. -/\ninstance : CoeOut (Row 2) ℕ := ⟨fun row ↦ row.first⟩\n\n"
        f"{LAST_OF_ROW}\n\n" + theorem("last", "(row : ℕ) = row.last", "rfl", "  Let row : Row 2\n"),
        "a cast already has a meaning on Row 2 and ℕ"),
    "a cast from every type of a class": in_book(
        "/-- A type whose elements have a size. -/\nclass Sized (α : Type) where\n  size : α → ℕ\n\n"
        "/-- What has a size, as its size. -/\ninstance {α : Type} [Sized α] : CoeTC α ℕ := ⟨Sized.size⟩\n\n"
        "/-- The numbers below 3 have the size of the next one. -/\n"
        "instance : Sized (Fin 3) := ⟨fun n ↦ n.val + 1⟩\n\n"
        + theorem("one_more", "(n : ℕ) = n.val + 1", "rfl", "  Let n : Fin 3\n"),
        "a cast means on α and ℕ for every type of a class", "Give a cast from or to a type of your own"),
    # The sum of two numbers has a meaning, whatever type its value has.
    "a sum of numbers with values in a type of the book": in_book(
        f"{OWN_TYPE}\n\ninstance : HAdd Nat Nat Count := ⟨fun a _ ↦ ⟨a⟩⟩\n\n"
        + theorem("two_and_three", "((2 : Nat) + (3 : Nat) : Count) = ⟨2⟩"), "+ already has a meaning on ℕ"),
    "a topology": in_book(
        "/-- An instant, as a real number. -/\nabbrev Instant := ℝ\n\n"
        "/-- Every set of instants is open. -/\ninstance : TopologicalSpace Instant where\n"
        "  IsOpen _ := True\n  isOpen_univ := trivial\n  isOpen_inter _ _ _ _ := trivial\n"
        "  isOpen_sUnion _ _ := trivial\n\n"
        + theorem("every_set_is_open", "IsOpen s", "trivial", "  Let s : Set ℝ\n"),
        "`TopologicalSpace` already has a meaning on ℝ", "Instant is another name for ℝ",
        "Define your own type for Instant", imports=REALS, lacks=("another symbol",)),
    # The definition is for every set, and ℕ is one.
    "a definition for every set": in_book(
        "Definition left_zero (left-zero product)\n  Let X be a set\n  Let x, y ∈ X\n  Define x ⋅ y = x\n\n"
        + theorem("product_of_naturals", "m ⋅ n = m", "rfl", "  Let m, n ∈ ℕ\n"),
        "⋅ already has a meaning on ℕ", imports=SETS),
    "a structure's own way to write its scaling, for ℂ": in_book(
        "Definition ScaleSpace (scale space)\n  A scale space is a set V together with\n"
        "    a scaling, written a • v ∈ V, for a ∈ ℝ and v ∈ V,\n  such that\n"
        "    (fixed) for all a ∈ ℝ and v ∈ V, a • v = v\n\n"
        "/-- On ℂ, the scaling that changes nothing. -/\n"
        "instance : ScaleSpace ℂ := { smul := fun _ v ↦ v, fixed := fun _ _ ↦ rfl }\n\n"
        + theorem("zero_times_i", "(0 : ℝ) • Complex.I = Complex.I"),
        "• already has a meaning on ℝ and ℂ", imports=COMPLEX),
    # The product that Lean has for two functions is no sign of the text, but the one that a book defines is.
    "a product of tables, defined twice": in_book(
        f"{TABLE_PRODUCT}\n\nDefinition zero_product\n  Let A, B : Fin 2 → Fin 2 → ℝ\n"
        "  Define A ⋅ B = fun _ _ ↦ 0",
        "⋅ already has a meaning on Fin 2 → Fin 2 → ℝ", imports=REALS, code="frontend"),
    # A namespace that has ended takes its sum with it, but not what the reader read there.
    "a sum for each of two parts of a book": in_book(
        f"{OWN_TYPE}\n\nnamespace Left\n\n{own_sum('left', 'a')}\n\nend Left\n\n"
        f"namespace Right\n\n{own_sum('right', 'b')}\n\nend Right",
        "+ already has a meaning on Count, from line ", "Use another symbol", lacks=("a type of your own",)),
    # After its section the same text could mean something else.
    "a local sum on a type of the book": in_book(
        f"{OWN_TYPE}\n\n{SUM_OF_COUNTS.replace('instance', 'local instance')}\n\n{REFLEXIVE}",
        "`local` gives + this meaning only to the end of the section. Leave `local` out"),
    # What `in` gives ends with the command after it, which is the one that it deceives in.
    "an attribute for one theorem": in_book(
        f"{LEFT_ADDITION}\n\nattribute [local instance] leftAddition in\n{ONE_AND_ONE}",
        "+ already has a meaning on ℕ"),
    # A sum that Lean finds only past a limit is a sum: a file could raise the limit.
    "a sum of more parts than Lean takes": in_book(
        f"{BOXES}\n\n{first_of_two('Add', '+', 'Box128 ℕ')}", "+ already has a meaning on Box"),
    "the same, of low priority": in_book(
        f"{BOXES}\n\n{first_of_two('Add', '+', 'Box128 ℕ', '(priority := low) ')}", "+ already has a meaning on Box"),
    "a product that takes Lean long to find": in_book(
        f"{CELLS}\n\n{heartbeats(400000)}\n\n{first_of_two('Mul', '⋅', 'Cell 12 1')}",
        "⋅ already has a meaning on Cell 12 1"),
    "a limit lowered before the instance": in_book(
        f"{BOXES}\n\n{heartbeats(1)}\n\n{first_of_two('Add', '+', 'Box8 ℕ', between=heartbeats(20000))}",
        "+ already has a meaning on Box"),
    # Lean has a sum of two pairs of numbers, and takes this one instead from the last command on.
    "a sum of pairs whose sides have classes": in_book(
        f"{LEFT}\n\n{RIGHT}\n\n{keeps_first(FIRST_OF_PAIRS)}\n\n{ZEROS}\n\n{firsts('ℕ × ℕ')}",
        "+ already has a meaning on ℕ × ℕ", imports=SETS),
    "the same, the pairs given last": in_book(
        f"{LEFT}\n\n{RIGHT}\n\n{ZEROS}\n\n{keeps_first(FIRST_OF_PAIRS)}\n\n{firsts('ℕ × ℕ')}",
        "+ already has a meaning on ℕ × ℕ", imports=SETS),
    "a sum of pairs whose left side has a class": in_book(
        f"{LEFT}\n\n{keeps_first(FIRST_OF_PAIRS.replace(' [Right β]', ''))}\n\n{ZERO_LEFT}\n\n{firsts('ℕ × ℕ')}",
        "+ already has a meaning on ℕ × ℕ", imports=SETS),
    "a sum of two things whose sides have classes": in_book(
        f"{TWO}\n\n{SUM_OF_TWO}\n\n{LEFT}\n\n{RIGHT}\n\n{keeps_first(FIRST_OF_TWO)}\n\n{ZEROS}\n\n{firsts('Two ℕ ℕ')}",
        "+ already has a meaning on Two ℕ ℕ"),
    "a sum of two things whose left side has a class": in_book(
        f"{SUM_THEN_FIRST}\n\n{firsts('Two ℕ ℕ')}", "+ already has a meaning on Two ℕ ℕ"),
    "the same, the sum given last": in_book(
        f"{TWO}\n\n{SUM_OF_TWO}\n\n{LEFT}\n\n{ZERO_LEFT}\n\n{keeps_first(LEFT_OF_TWO)}\n\n"
        + firsts("Two ℕ ℕ"), "+ already has a meaning on Two ℕ ℕ"),
    # A formula is asked about wherever a reader reads one.
    "the same, in a step of a proof alone": in_book(
        f"{SUM_THEN_FIRST}\n\nTheorem one_is_one\n  Let a ∈ Two ℕ ℕ\n  Then 1 = 1\nProof\n"
        "  Then a + a = a\n    := rfl\n  Then 1 = 1, as desired\n    := rfl", "+ already has a meaning on Two ℕ ℕ"),
    "the same, in a definition alone": in_book(
        f"{SUM_THEN_FIRST}\n\nDefinition doubled\n  Let a ∈ Two ℕ ℕ\n  Define D(a) = a + a",
        "+ already has a meaning on Two ℕ ℕ"),
    "the same, in a definition of the setup alone": in_book(
        f"{SUM_THEN_FIRST}\n\n/-- Twice two things. -/\ndef twice (a : Two ℕ ℕ) : Two ℕ ℕ := a + a\n\n{REFLEXIVE}",
        "+ already has a meaning on Two ℕ ℕ"),
    "the same, in a standing sentence alone": in_book(
        f"{SUM_THEN_FIRST}\n\nThroughout, let a ∈ Two ℕ ℕ\n\nThroughout, suppose a + a = a\n\n{REFLEXIVE}",
        "+ already has a meaning on Two ℕ ℕ"),
    # The second sum is the only one in the first theorem, but not in the next, which supposes a class of n.
    "a sum of rows, where one theorem supposes a class": in_book(
        f"{ROW}\n\n/-- A length with a mark. -/\nclass Marked (length : ℕ) where\n  mark : ℕ\n\n"
        + keeps_first("{n : ℕ} [Marked n] : Add (Row n)")
        + "\n\n/-- The second of two. -/\ninstance {n : ℕ} : Add (Row n) := ⟨fun _ b ↦ b⟩\n\n"
        + theorem("seconds", "a + b = b", "rfl", "  Let n ∈ ℕ and a, b ∈ Row n\n") + "\n\n"
        + theorem("seconds_again", "a + b = b", "rfl", "  Let n ∈ ℕ and a, b ∈ Row n\n  Let i : Marked n\n"),
        "+ already has a meaning on Row n"),
    "a quotient of signs, after which a standing group brings another": in_book(
        f"{SIGNS}\n\n" + quotient_then_group(": Div Sign", "  Let a, b ∈ Sign\n"),
        "This file and ArtaReader.Almanac.Group each say what / means on Sign. Keep only one of them here",
        imports=GROUPS),
    # Lean asks about a sum between two types before it asks about one on a type.
    "a sum between two types whose sides have classes": in_book(
        f"{TWO}\n\n{SUM_OF_TWO}\n\n{LEFT}\n\n{RIGHT}\n\n"
        + keeps_first("{α β : Type} [Left α] [Right β] : HAdd (Two α β) (Two α β) (Two α β)")
        + f"\n\n{ZEROS}\n\n{firsts('Two ℕ ℕ')}", "+ already has a meaning on Two ℕ ℕ"),
    "an operator for each type with an operation, which two things have": in_book(
        f"{TWO}\n\n{SUM_OF_TWO}\n\n{COMBINATION}\n\n{PLUS_COMBINES}\n\n{LEFT}\n\n{RIGHT}\n\n"
        + keeps_first("{α β : Type} [Left α] [Right β] : Combination (Two α β)")
        + f"\n\n{ZEROS}\n\n{firsts('Two ℕ ℕ')}", "+ already has a meaning on Two ℕ ℕ"),
    # The older sum comes from an instance of a richer class.
    "a sum of two things that is part of more": in_book(
        f"{TWO}\n\n{SUMS}\n\n/-- The sum of two pairs of integers. -/\ninstance : Sums (Two ℤ ℤ) :=\n"
        "  { add := fun a b ↦ ⟨a.first + b.first, a.second + b.second⟩, nothing := ⟨0, 0⟩ }\n\n"
        + keeps_first("(priority := high) {α β : Type} [Add α] : Add (Two α β)") + f"\n\n{firsts('Two ℤ ℤ')}",
        "+ already has a meaning on Two ℤ ℤ", imports=SETS),
    # Two instances lead from the last command to the sum of two boxes, and both leave the right side open.
    "a sum of boxes, two instances away": in_book(
        f"{MARKED_BOXES}\n\n/-- Two things have a mark where the left one has something to stand there. -/\n"
        f"instance {{α β : Type}} [Left α] : Marked (Two α β) := ⟨0⟩\n\n{ZERO_LEFT}\n\n{firsts('Box (Two ℕ ℕ)')}",
        "+ already has a meaning on Box (Two ℕ ℕ)"),
    "the same, where one of them is for each type of a class": in_book(
        f"{MARKED_BOXES}\n\n/-- A type with a sign. -/\nclass Signed (α : Type) where\n  sign : ℕ\n\n"
        "/-- What has a sign has a mark. -/\ninstance {α : Type} [Signed α] : Marked α := ⟨0⟩\n\n"
        f"{ZERO_LEFT}\n\n/-- Two things have a sign where the left one has something to stand there. -/\n"
        f"instance {{α β : Type}} [Left α] : Signed (Two α β) := ⟨0⟩\n\n{firsts('Box (Two ℕ ℕ)')}",
        "+ already has a meaning on Box (Two ℕ ℕ)"),
    # One instance stands twice, or three times, on the way from the last command: a sum of two things is that of
    # what stands on each side, which is again two things.
    "a sum of two things in two things": in_book(nested("Two ℕ (Two Count Count)"),
                                                 "+ already has a meaning on Two ℕ (Two Count Count)"),
    "the same, one deeper": in_book(nested("Two ℕ (Two ℕ (Two Count Count))"),
                                    "+ already has a meaning on Two ℕ (Two ℕ (Two Count Count))"),
    # The library adds pairs as soon as what stands on each side has a sum.
    "a sum of pairs that the library gives from a later sum": in_book(
        f"{OWN_TYPE}\n\n{keeps_first('(priority := low) : Add (Count × Count)')}\n\n{SUM_OF_COUNTS}\n\n"
        + theorem("sums", "(p + q).1 = p.1 + q.1", "rfl", "  Let p, q ∈ Count × Count\n"),
        "+ already has a meaning on Count × Count", imports=SETS),
}

DEEP = "set_option maxRecDepth 1000000"


def tallies(steps: int) -> str:
    """Two values of 0 on a type of the book. They are the same by definition, and Lean sees it after `steps` steps."""
    return ("/-- A tally. -/\ndef Tally : Type := Nat\n\n"
            "/-- 0, after as many steps as its argument says. -/\ndef slow : Nat → Nat\n  | 0 => 0\n  | n + 1 => slow n\n\n"
            "/-- The empty tally. -/\ninstance : Zero Tally := ⟨(0 : Nat)⟩\n\n"
            f"/-- The empty tally, the long way. -/\ninstance : Zero Tally := ⟨slow {steps}⟩\n\n{REFLEXIVE}")


# Lean stops before it can say whether there is a product already, or whether two values of 0 are the same. So the
# check cannot tell, and says so.
STOPPED_AT_A_LIMIT: Mapping[str, Text] = {
    "two numerals that Lean does not compare to the end": in_book(
        tallies(100000), "this says what 0 means on Tally", "cannot tell whether that is a second meaning",
        code="recursion-depth-limit"),
    "the same in a draft": in_draft(
        tallies(100000), "this says what 0 means on Tally", "cannot tell whether that is a second meaning",
        code="recursion-depth-limit"),
    "two numerals that Lean does not compare in time": in_book(
        f"{DEEP}\n\n{tallies(100000)}", "this says what 0 means on Tally",
        "cannot tell whether that is a second meaning", "set_option arta.comparisonHeartbeats", code="heartbeat-limit"),
    "a product that Lean does not find in time": in_book(
        f"{CELLS}\n\n{first_of_two('Mul', '⋅', 'Cell 20 1')}", "this says what ⋅ means on Cell 20 1",
        "cannot tell whether that is a second meaning", code="heartbeat-limit"),
    "a product that Lean does not find in time, in a draft": in_draft(
        f"{CELLS}\n\n{first_of_two('Mul', '⋅', 'Cell 20 1')}", "this says what ⋅ means on Cell 20 1",
        "cannot tell whether that is a second meaning", code="heartbeat-limit"),
    # The sum of two things that came first is that of what stands on each side, and Lean looks for it in the cells.
    "a formula whose older meaning Lean does not find in time": in_book(
        f"{CELLS}\n\n{TWO}\n\n{LEFT}\n\n{of_products(SIDE_BY_SIDE)}\n\n{of_products(keeps_first(LEFT_OF_TWO))}\n\n"
        + f"{ZERO_LEFT}\n\n" + theorem("firsts", "a ⋅ b = a", "rfl", "  Let a, b ∈ Two ℕ (Cell 20 1)\n"),
        "this uses ⋅ on Two ℕ (Cell 20 1)", "cannot tell whether that is a second meaning", code="heartbeat-limit"),
    "a letter for an element": in_book(
        f"{CELLS}\n\nDefinition value_of\n  Let c ∈ Cell 20 1\n  Define S(c) = c.value\n\n"
        + theorem("values_agree", "S.value = c.value", "‹S(c) = S.value›.symm",
                  "  Let c, S ∈ Cell 20 1\n  Suppose S(c) = S.value\n"),
        "S already has a meaning here", "writes `S(c)`", "cannot tell whether a reader can take it for the variable S",
        code="heartbeat-limit"),
}

# Lean multiplies two pairs one place at a time, and Arta's text not at all, so neither of these gives a second
# meaning. But the reader never sees the instance, and pairs are no notion of the book.
DUAL_NUMBERS = "⟨fun z w ↦ (z.1 ⋅ w.1, z.1 ⋅ w.2 + z.2 ⋅ w.1)⟩"
SQUARE_OF_A_PAIR = theorem("square_of_a_pair", "((0, 1) : ℕ × ℕ) ⋅ (0, 1) = (0, 0)")
NOT_THE_BOOKS: Mapping[str, Text] = {
    "a product of pairs": in_book(
        f"instance : Mul (ℕ × ℕ) := {DUAL_NUMBERS}\n\n{SQUARE_OF_A_PAIR}",
        "this says what ⋅ means on ℕ × ℕ", "not a notion of this book"),
    "the same, for an abbreviation of pairs": in_book(
        f"abbrev Dual := ℕ × ℕ\n\ninstance : Mul Dual := {DUAL_NUMBERS}\n\n{SQUARE_OF_A_PAIR}",
        "this says what ⋅ means on ℕ × ℕ (Dual is another name for ℕ × ℕ)", "not a notion of this book"),
    # Without `local` it would be refused for the same reason.
    "the same, for one section": in_book(
        f"local instance : Mul (ℕ × ℕ) := {DUAL_NUMBERS}\n\n{SQUARE_OF_A_PAIR}",
        "this says what ⋅ means on ℕ × ℕ", "not a notion of this book"),
    # No instance says yet what the relation is there.
    "an order of the complex numbers": in_book(
        "/-- One complex number is below another when their real parts are equal. -/\n"
        "instance : LE ℂ := ⟨fun z w ↦ z.re = w.re⟩\n\n" + theorem("i_is_below_zero", "Complex.I ≤ 0"),
        "ℂ", "not a notion of this book", imports=COMPLEX),
}

PLUS_ONE = "Definition plus_one\n  Let n ∈ ℕ\n  Define S(n) = n + 1"
# A `with` clause, a structure's axiom and parent, and a part's heading are read after their command.
STILL_SETS = """\
Definition Still (still set)
  A still set is a set V together with
    a move, written u ⋄ v ∈ V, for u, v ∈ V,
  such that
    (still) for all u, v ∈ V, u ⋄ v = u"""
GRADED_SETS = """\
Definition Graded (graded set)
  Let k ∈ ℕ
  A graded set over k is a set V together with
    a grade, written g v ∈ ℕ, for v ∈ V,
  such that
    (bounded) for all v ∈ V, g v ≤ k"""
NOTATION = ("S already has a meaning here", "writes `S(3)`", "plus_one")
APPLIED = (*NOTATION, "the variable S applied to 3")
MULTIPLIED = (*NOTATION, "the product of S and 3")

# A letter that one text writes at the head of a notation and gives to a variable of which a reader could take
# the notation to speak: a function has a value at 3, and a number a product with 3.
LETTER_OF_A_NOTATION: Mapping[str, Text] = {
    "a letter of the book's own notation": in_book(
        f"{PLUS_ONE}\n\n" + theorem("value_at_three", "S(3) = 4", "rfl", "  Let S : ℕ → ℕ\n"), *APPLIED),
    "the same, with a supposition about the variable": in_book(
        f"{PLUS_ONE}\n\n" + theorem("value_at_three", "S(3) = 4", "rfl", "  Let S : ℕ → ℕ\n  Suppose S 3 = 0\n"),
        *APPLIED),
    "the notation in the statement, the variable in the proof": in_book(
        f"{PLUS_ONE}\n\nTheorem value_at_three\n  S(3) = 4\nProof\n  Let S = fun n : ℕ ↦ 2 ⋅ n\n"
        "  Then S(3) = 4, as desired\n    := rfl", *APPLIED),
    "a standing variable": in_book(
        f"{PLUS_ONE}\n\nThroughout, let S : ℕ → ℕ\n\n" + theorem("value_at_three", "S(3) = 4"), *APPLIED),
    # Lean applies a map of the book's own kind as it applies a function.
    "a letter for a map": in_book(
        f"{PLUS_ONE}\n\nDefinition Doubling (doubling)\n  A doubling is a function T : ℕ → ℕ such that\n"
        "    (double) for all n ∈ ℕ, T n = 2 ⋅ n\n\n"
        + theorem("value_at_three", "S(3) = 4", "rfl", "  Let S be a doubling\n"), *APPLIED),
    "a letter for a number": in_book(
        f"{PLUS_ONE}\n\nTheorem value_at_three\n  S(3) = 4\nProof\n  Let S = 5\n"
        "  Then S(3) = 4, as desired\n    := rfl", *MULTIPLIED),
    "the same, where a limit is lowered first": in_book(
        f"{PLUS_ONE}\n\n{heartbeats(1)}\n\nTheorem value_at_three\n  S(3) = 4\nProof\n  Let S = 5\n"
        "  Then S(3) = 4, as desired\n    := rfl", *MULTIPLIED),
    # A reader takes 3S = S from this, and so S = 0.
    "a letter for a number in the statement": in_book(
        f"{PLUS_ONE}\n\n" + theorem("its_own_value", "S = 4", "‹S(3) = S›.symm",
                                    "  Let S ∈ ℕ\n  Suppose S(3) = S\n"), *MULTIPLIED),
    # Two elements have a product because of what the text supposes about R.
    "a letter for an element, in the proof alone": in_book(
        "Definition square\n  Let R be a commutative ring\n  Let a ∈ R\n  Define S(a) = a ⋅ a\n\n"
        "Theorem square_again\n  Let R be a commutative ring\n  Let a ∈ R\n  Then S(a) = a ⋅ a\nProof\n"
        "  Let S = a + a\n  Then S(a) = a ⋅ a, as desired\n    := rfl",
        "S already has a meaning here", "writes `S(a)`", "the product of S and a", imports=RINGS),
    "a letter in a `with` clause": in_book(
        f"{PLUS_ONE}\n\n{STILL_SETS}\n\n" + theorem(
            "never_still", "ℕ, with the move u ⋄ v = S(u), is not a still set", "fun h ↦ Nat.succ_ne_zero 0 (h 0 0)",
            "  Let S : ℕ → ℕ\n"),
        "S already has a meaning here", "writes `S(u)`", "plus_one", "the variable S applied to u"),
    "a letter in the parent of a structure": in_book(
        f"{PLUS_ONE}\n\n{GRADED_SETS}\n\nDefinition Fine (fine set)\n  Let S : ℕ → ℕ\n"
        "  A fine set over S is a graded set V over S(0) such that\n    (positive) for all v ∈ V, 0 < g v",
        "S already has a meaning here", "writes `S(0)`", "plus_one", "the variable S applied to 0"),
    "a letter of a chunk's notation": Text(
        draft(theorem("the_zero_function_at_four", "N(4) ≠ 0", "Nat.cast_ne_zero.mpr Fintype.card_ne_zero",
                      "  Let N : ℕ → ℝ\n  Suppose N = 0\n"), WEIGHTS),
        ("N already has a meaning here", "writes `N(4)`", "ArtaReader.Almanac.PrimeWeights",
         "the variable N applied to 4"), DRAFT),
}

POWER_LAW = theorem("exponents_add", "a ^ (m + n) = a ^ m ⋅ a ^ n",
                    "Arta.Almanac.Naturals.power_add a m n", "  Let a, m, n ∈ ℕ\n").replace(
    "  Then a ^ (m + n) = a ^ m ⋅ a ^ n, as", "  By Arta.Almanac.Naturals.power_add, a ^ (m + n) = a ^ m ⋅ a ^ n, as")
BY_INSPECTION = theorem("exponents_again", "a ^ (m + n) = a ^ m ⋅ a ^ n", "by inspection",
                        "  Let a, m, n ∈ ℕ\n")
SIMPLIFIER_RULE = """\
simproc useIt (_ ^ (_ + _) = _) := fun e _ _ _ _ _ _ _ w =>
  match e with
  | .app (.app _ (.app (.app _ a) (.app (.app _ m) n))) _ => .ok (.done {
      expr := .const ``True []
      proof? := some (.app (.app (.const ``eq_true []) e)
        (.app (.app (.app (.const ``Arta.Almanac.Naturals.power_add []) a) m) n)) }) w
  | _ => .ok (.continue none) w"""

# What no list of a book's setup names. The first three register a rule that a later proof uses
# without a word, and no list named them while the check listed what is forbidden.
NOT_ON_THE_LIST: Mapping[str, Text] = {
    "a rule for by inspection": in_book(
        f"{POWER_LAW}\n\nattribute [evident_simp] exponents_add\n\n{in_section(BY_INSPECTION)}",
        "`evident_simp`", imports=POWERS),
    "a rule for aesop": in_book(
        f"{POWER_LAW}\n\nadd_aesop_rules safe apply exponents_add\n\n{in_section(BY_INSPECTION)}",
        "`add_aesop_rules`", imports=POWERS),
    "a procedure of the simplifier": in_book(
        SIMPLIFIER_RULE + "\n\n" + theorem("exponents_add", "a ^ (m + n) = a ^ m ⋅ a ^ n", "by simp",
                                           "  Let a, m, n ∈ ℕ\n"),
        "`simproc`", imports=POWERS),
    # One of each kind that the check named before it listed what is allowed.
    "a notation": in_book(
        f'notation "two" => (1 : Nat)\n\n{REFLEXIVE}', "`notation`", "New notation comes from a definition's left side"),
    "a macro for an existing symbol": in_book(
        f"macro_rules | `($_ ≤ $_) => `(True)\n\n{REFLEXIVE}", "`macro_rules`"),
    "a command that runs code": in_book(
        f"run_cmd pure ()\n\n{REFLEXIVE}", "`run_cmd`", "Delete the line", lacks=("New notation",)),
    "a command that prints": in_book(
        f"{REFLEXIVE}\n\n#print axioms reflexive",
        "a book may not write `#print`. Delete the line, or try it in a draft"),
    "an attribute that registers an elaborator": in_book(
        "@[default_instance] def anInstance : Inhabited Nat := ⟨0⟩\n\n" + REFLEXIVE, "`default_instance`"),
    "an attribute that registers a closing tactic": in_book(
        f"attribute [positivity] Nat.succ_pos\n\n{in_section(REFLEXIVE)}", "`positivity`"),
    "an attribute that registers a rule of the simplifier": in_book(
        f"attribute [simp] Nat.succ_ne_self\n\n{in_section(REFLEXIVE)}", "may not give the attribute `simp`",
        "Leave it out, and name what each reason uses, as `by simp [foo]` does", lacks=("New notation",)),
    "a rule of the simplifier that is taken away": in_book(
        f"attribute [-simp] Nat.add_zero\n\n{in_section(REFLEXIVE)}", "may not take away the attribute `simp`",
        "Delete `attribute [-simp] Nat.add_zero`, and name what each reason uses, as `by simp only [foo]` does",
        lacks=("New notation",)),
    "an instance of the book that is taken away": in_book(
        f"{OWN_TYPE}\n\n{keeps_first('first : Add Count')}\n\nattribute [-instance] first\n\n{in_section(REFLEXIVE)}",
        "a text may not take away the attribute `instance`", "Delete `attribute [-instance] first`"),
    "an end before the end": in_book(
        f"{REFLEXIVE}\n\n#exit\n\n{ONE_AND_ONE}",
        "a book may not write `#exit`: Lean reads nothing after it. Delete the line"),
}

# The low sum is no second meaning, until Lean passes over the one with more parts.
LOW_SUM = f"{BOXES}\n\n" + first_of_two(
    "Add", "+", "Box4 ℕ", "(priority := low) ", "set_option synthInstance.maxSize 3")
UNBOUND = """\
set_option autoImplicit true in
/-- That a thing is itself. The α here is any type, which the text does not say. -/
def same (x : α) : Prop := x = x"""
READ_TWICE = f"{CELLS}\n\n{TWO_READINGS}"
# Lean unfolds Count below 64 boxes to find the product.
BOXES_READ_TWICE = f"""\
{BOXES}

/-- The first of two. -/
instance : Mul (Box64 ℕ) := ⟨fun a _ ↦ a⟩

abbrev Count := ℕ

{TWO_READINGS}"""
IN_A_FORMULA = "set_option maxHeartbeats 300000 in"
TOO_LOW = "may not set `synthInstance.maxHeartbeats` below 20000"
SET_IN_A_STATEMENT = theorem("sums", f"({IN_A_FORMULA} a + b) = b + a", "Nat.add_comm a b", "  Let a, b ∈ ℕ\n")

# Options by which Lean reads a formula in another way. Where a name has two readings Lean says so, unless it stops at a
# limit before it has tried the first: then it takes the second without a word.
NOT_AN_OPTION: Mapping[str, Text] = {
    "a name with two readings": in_book(f"{READ_TWICE}\n\n{worth_one('Cell 4 1')}", "Ambiguous term", code="frontend"),
    "a limit at which Lean takes the second": in_book(
        f"{READ_TWICE}\n\n{worth_one('Cell 4 1', heartbeats(20))}", TOO_LOW),
    "the same for one theorem": in_book(
        f"{READ_TWICE}\n\n{worth_one('Cell 4 1', heartbeats(20) + ' in')}", TOO_LOW),
    "the same in a draft": in_draft(f"{READ_TWICE}\n\n{worth_one('Cell 4 1', heartbeats(20))}", TOO_LOW),
    "the same by another command": in_draft(
        f"{READ_TWICE}\n\n{worth_one('Cell 4 1', 'sudo ' + heartbeats(20))}", TOO_LOW, imports=SUDO),
    "a name with two readings, for boxes": in_book(
        f"{BOXES_READ_TWICE}\n\n{worth_one('Box64 Count')}", "Ambiguous term", code="frontend"),
    "a recursion limit at which Lean takes the second": in_book(
        f"{BOXES_READ_TWICE}\n\n{worth_one('Box64 Count', 'set_option maxRecDepth 40 in')}",
        "may not set `maxRecDepth` below 512"),
    "a limit on the size of an instance": in_book(LOW_SUM, "may not set the option `synthInstance.maxSize`"),
    "the same limit in a draft": in_draft(LOW_SUM, "may not set the option `synthInstance.maxSize`"),
    "a letter that nothing introduces": in_book(
        f"{UNBOUND}\n\n{REFLEXIVE}", "may not set the option `autoImplicit`"),
    "inside a statement": in_book(SET_IN_A_STATEMENT, "a formula may not set an option"),
    "inside a statement of a draft": in_draft(SET_IN_A_STATEMENT, "a formula may not set an option"),
    "inside a statement, by another form": in_draft(
        SET_IN_A_STATEMENT.replace("(set_option", "(sudo set_option"), "a formula may not set an option", imports=SUDO),
    "inside a definition": in_book(
        f"Definition next\n  Let n ∈ ℕ\n  Define f(n) = {IN_A_FORMULA} n + 1\n\n" + theorem("one", "f(0) = 1"),
        "a formula may not set an option"),
    "inside a `with` clause": in_book(
        f"{STILL_SETS}\n\n" + theorem(
            "still", f"ℕ, with the move u ⋄ v = ({IN_A_FORMULA} u), is a still set", "fun u v ↦ rfl"),
        "a formula may not set an option"),
    "inside a part's heading": in_book(
        "Theorem both\n  Let a ∈ ℕ\n  Then a = a ∧ 0 = 0\n"
        f"Proof that ({IN_A_FORMULA} a = a)\n  Then a = a, as desired\n    := rfl\n"
        "Proof that 0 = 0\n  Then 0 = 0, as desired\n    := rfl",
        "a formula may not set an option"),
    "inside a definition of the setup": in_book(
        f"/-- Two. -/\ndef two : ℕ := {IN_A_FORMULA} 2\n\n" + theorem("one", "two = 2"),
        "a formula may not set an option"),
}

# In the library, a value of f • g is one of f times one of g. Another instance takes the function f times a value of g.
SCALED = in_section("""\
Theorem scaled
  Let f : Fin 2 → ℝ
  Let g : Fin 2 → Fin 2 → ℝ
  Let i : Fin 2
  Then (f • g) i = f • g i
Proof
  Then (f • g) i = f • g i, as desired
    := rfl""")

# A draft has no scope to keep, but its symbols mean what they mean in a book.
IN_A_DRAFT: Mapping[str, Text] = {
    "a product of the library that is taken away": in_draft(
        f"attribute [-instance] Pi.smul'\n\n{SCALED}", "may not take away the attribute `instance`", imports=REALS),
    "an instance given after the first was taken away": in_draft(
        f"{OWN_TYPE}\n\n{keeps_first('first : Add Count')}\n\nattribute [-instance] first\n\n{SUM_OF_COUNTS}",
        "+ already has a meaning on Count"),
    "a product of the library that is put behind another": in_draft(
        f"attribute [instance 10] Pi.smul'\n\n{SCALED}", "may not give `Pi.smul'`", "another priority", imports=REALS),
    "numbers of its own for every numeral": in_draft(
        f"{OWN_TYPE}\n\n/-- Every numeral is 0. -/\n"
        "@[default_instance 2000] instance (n : ℕ) : OfNat Count n := ⟨⟨0⟩⟩\n\n"
        + keeps_first(": Add Count") + "\n\n" + theorem("one_and_one", "1 + 1 = 1"),
        "may not give the attribute `default_instance`"),
    # An `open` inside a formula ends with it, but not what the reader read there.
    "a sum that a formula opens after one of the draft": in_draft(
        f"{FIRST_SET}\n\n{SUM_OF_SETS}\n\n{OPENED_SUM}",
        "This file and Mathlib.Algebra.Group.Pointwise.Set.Basic each say what + means on Set ℕ. "
        "Keep only one of them here", imports=POINTWISE),
    "the same, the sum of the draft given last": in_draft(
        f"{OPENED_SUM}\n\n{FIRST_SET}\n\n{SUM_OF_SETS}",
        "This file and Mathlib.Algebra.Group.Pointwise.Set.Basic each say what + means on Set ℕ. "
        "Keep only one of them here", imports=POINTWISE),
    # The `Throughout` itself is refused. A book may not give the first of these: it is about no notion of its own.
    "a quotient in every group, after which a standing group brings another": in_draft(
        quotient_then_group("{G : Type*} [MultiplicativeGroup G] : Div G", "  Let G be a group\n  Let a, b ∈ G\n"),
        "/ already has a meaning on G, from line ", imports=GROUPS),
    "a local instance": in_draft(
        "local instance oddAddition : Add Nat := ⟨fun _ _ => 0⟩\n\n"
        + theorem("one_and_one", "(1 : Nat) + 1 = 0"),
        "+ already has a meaning on ℕ"),
    "a local notation": in_draft(
        'local notation "two" => (1 : Nat)\n\n' + theorem("one_is_two", "(1 : Nat) = two"), "`notation`"),
    "a local macro": in_draft(
        "local macro_rules\n  | `($a < $b) => `(($a : Nat) = $b ∨ ($a : Nat) ≠ $b)\n\n"
        + theorem("two_below_one", "(2 : Nat) < 1", "Or.inr (Nat.succ_ne_self 1)"), "`macro_rules`"),
    "a local elaborator": in_draft(
        "local elab_rules : term\n  | `($a < $b) => do Lean.Elab.Term.elabTerm (← `($a ≤ $b)) none\n\n" + REFLEXIVE,
        "may not write `elab_rules`: it changes how formulas are read"),
    "a sign for a bound": in_draft(
        f'syntax " ⋖⋖ " term : binderPred\n\n{REFLEXIVE}', "may not write `syntax`: it changes how formulas are read"),
}

# A chunk that declares a relation brings a macro that would read a bound after its variable, and Lean tries the latest
# macro first: the reader's own must come after each. Beside `ArtaReader` a file imports the one chunk, or none.
NOT_YET = "has no meaning here yet: a bound is read before its variable is bound"
BEFORE_ITS_VARIABLE: Mapping[str, Text] = {
    f"{relation} of {chunk or 'the reader itself'}": in_book(
        theorem("t", claim), says, code="frontend",
        imports="import ArtaReader" + (f"\nimport ArtaReader.Almanac.{chunk}" if chunk else ""))
    for chunk, relation, claim, says in (
        ("", "⊆", "∀ A ⊆ A, A = (A : List Nat)", f"A {NOT_YET}"),
        # This relation waits for the type of A, and Lean reads its sides then.
        ("Sets", "⊈", "∀ A ⊈ A, A = (A : Set Nat)", "Unknown identifier `A`"),
        ("Order", "≮", "∀ a ≮ a, a = (a : Nat)", f"a {NOT_YET}"),
        ("Naturals", "∤", "∀ a ∤ a, a = (a : Nat)", f"a {NOT_YET}"),
        ("Modular", "≢", "∀ a ≢ a [MOD 3], a = (a : Nat)", f"a {NOT_YET}"))}

FINITE_SUMS = "∃ s : ℝ, (fun n ↦ ∑ k ∈ Finset.range n, u k) converges to s"

# The words of the language, `⊆` or an infinite sum, mean the same whatever the book's own notions are called.
READERS_OWN_NAMES: Mapping[str, Text] = {
    "a set where the book has a `Set` with one element": in_book(
        "/-- One thing. -/\nabbrev Set (_ : Type) : Type := Unit\n\n"
        + theorem("all_equal", "A = B", "rfl", "  Let A, B ⊆ ℕ\n"), "Type mismatch", "A = B", imports=WITH_SETS,
        code="frontend"),
    # 1 - 1/2 + 1/3 - … converges, and Lean's infinite sum of it is 0.
    "an infinite sum where the book has a `Summable` of its own": in_book(
        f"Definition Summable\n  Let u : ℕ → ℝ\n  u is convergent iff {FINITE_SUMS}\n\n"
        "Definition total\n  Let u : ℕ → ℝ\n  Suppose u is convergent\n  Define Total(u) = ∑' n, u n",
        "total", "Summable", imports="import ArtaReader\nimport ArtaReader.Almanac.Limits\n\nopen Arta.Almanac.Limits",
        code="validation"),
}

SINGLE_FILES: Mapping[str, Text] = {
    f"{group}: {name}": text
    for group, texts in {
        "second meaning": SECOND_MEANING, "not the book's": NOT_THE_BOOKS, "letter": LETTER_OF_A_NOTATION,
        "not on the list": NOT_ON_THE_LIST, "not an option": NOT_AN_OPTION, "draft": IN_A_DRAFT,
        "bound": BEFORE_ITS_VARIABLE, "the reader's own names": READERS_OWN_NAMES}.items()
    for name, text in texts.items()}

# A theorem of a book for every space of its own, cited of numbers, where the sign means something else.
LOWER_MEANING: Mapping[str, str] = {
    "a minus": book("Probe", REVERSALS + "\n\n" + theorem("minus_one", "-(1 : ℤ) = 1", "minus_fixes 1").replace(
        "  Then -(1 : ℤ) = 1, as", "  By 2.3, -(1 : ℤ) = 1, as"), SETS),
    "a sum": book("Probe", LEFT_SUMS + "\n\n" + theorem("one_and_one", "(1 : ℕ) + 1 = 1", "keeps_the_first 1 1").replace(
        "  Then (1 : ℕ) + 1 = 1, as", "  By 2.3, (1 : ℕ) + 1 = 1, as"), SETS),
}

# Lean has no theorem about the cases of `Nat.choose` until a file asks for it.
CASES_OF_CHOOSE = """\
realize_cases Nat.choose

/-! Lean's function says in how many ways k things can be chosen out of n. -/

Theorem no_less_than_zero
  Let n, k ∈ ℕ
  Then 0 ≤ Nat.choose n k
Proof
  We consider how Nat.choose n k was computed
  Case m, 0
    Then 0 ≤ 1, as desired
      := Nat.zero_le 1
  Case 0, j + 1
    Then 0 ≤ 0, as desired
      := Nat.le_refl 0
  Case m + 1, j + 1
    Then 0 ≤ Nat.choose m j + Nat.choose m (j + 1), as desired
      := Nat.zero_le _"""

# What a book may write: an operation, given once, for a notion of its own.
ACCEPTED: Mapping[str, str] = {
    "a product of tables": book(
        "Probe", f"{TABLE_PRODUCT}\n\n" + theorem(
            "entry", "(A ⋅ B) 0 1 = A 0 0 ⋅ B 0 1 + A 0 1 ⋅ B 1 1", "rfl", "  Let A, B : Fin 2 → Fin 2 → ℝ\n"),
        REALS),
    "a minus below the one that numbers have": book("Probe", REVERSALS, SETS),
    "a cast from every row": book(
        "Probe", f"{ROW}\n\n{LAST_OF_ROW}\n\n" + theorem(
            "last", "(row : ℕ) = row.last", "rfl", "  Let row : Row 2\n"), NATURALS),
    "a cast from a set of the book, as it was": book(
        "Probe", f"{POSITIVE}\n\n/-- A positive number, as a number. -/\n"
        "instance : CoeTC Positive ℕ := ⟨fun n ↦ n.val⟩\n\n"
        + theorem("as_it_was", "(n : ℕ) = n.val", "rfl", "  Let n : Positive\n"), SETS),
    "a sum below the one that numbers have": book("Probe", LEFT_SUMS, SETS),
    "an instance for a type of the book": book(
        "Probe", f"{OWN_TYPE}\n\ninstance : Add Count := ⟨fun a b ↦ ⟨a.value + b.value⟩⟩\n\n"
        + theorem("adds", "a + b = ⟨a.value + b.value⟩", "rfl", "  Let a, b ∈ Count\n"), NATURALS),
    "an operator defined in a sentence for a type of the book": book(
        "Probe", f"{OWN_TYPE}\n\nDefinition count_sum\n  Let a, b ∈ Count\n"
        "  Define a + b = (⟨a.value + b.value⟩ : Count)\n\n"
        + theorem("adds", "(⟨1⟩ : Count) + ⟨1⟩ = ⟨2⟩"), NATURALS),
    "an operator for each type with the book's operation": book(
        "Probe", f"{COMBINATION}\n\n{PLUS_COMBINES}\n\n{OWN_TYPE}\n\n"
        "instance : Combination Count := ⟨fun a _ ↦ a⟩\n\n"
        + theorem("keeps", "a + b = a", "rfl", "  Let a, b ∈ Count\n"), NATURALS),
    # The operation that the class has on ℕ is the one that + has there.
    "an operator that is the same where both apply": book(
        "Probe", f"{COMBINATION}\n\n{PLUS_COMBINES}\n\n"
        "/-- On ℕ, the sum. -/\ninstance : Combination Nat := ⟨fun a b ↦ a + b⟩\n\n"
        + theorem("one_and_one", "(1 : Nat) + 1 = 2"), NATURALS),
    # A text may raise the limits of these questions, but not lower them.
    "two numerals that are the same, where the limit of a comparison is lowered first": book(
        "Probe", f"set_option arta.comparisonHeartbeats 1\n\n{tallies(300)}", NATURALS),
    # Nothing else gives two things a sum, whatever classes their sides have.
    "a sum of two things of the book, whose sides have classes": book(
        "Probe", f"{TWO}\n\n{LEFT}\n\n{RIGHT}\n\n{keeps_first(FIRST_OF_TWO)}\n\n{ZEROS}\n\n{firsts('Two ℕ ℕ')}",
        NATURALS),
    # The second sum of two things is the first.
    "a sum of two things, given again as part of more": book(
        "Probe", f"{TWO}\n\n{SUMS}\n\n{SIDE_BY_SIDE}\n\n/-- With the pair that changes nothing. -/\n"
        "instance {α β : Type} [Sums α] [Sums β] : Sums (Two α β) := { nothing := ⟨Sums.nothing, Sums.nothing⟩ }\n\n"
        "/-- 0 changes nothing. -/\ninstance : Sums ℕ := { nothing := 0 }\n\n"
        + theorem("sums", "(a + b).first = a.first + b.first", "rfl", "  Let a, b ∈ Two ℕ ℕ\n"), NATURALS),
    # Each sum is for every type with a sum, so each can stand inside the other.
    "a sum of two things and one of boxes": book(
        "Probe", f"{TWO}\n\n{SIDE_BY_SIDE}\n\n/-- A box with one thing in it. -/\nstructure Box (α : Type) where\n"
        "  value : α\n\n/-- The sum of two boxes is that of what is in them. -/\n"
        "instance {α : Type} [Add α] : Add (Box α) := ⟨fun a b ↦ ⟨a.value + b.value⟩⟩\n\n"
        + theorem("sums", "(a + b).value.first = a.value.first + b.value.first", "rfl",
                  "  Let a, b ∈ Box (Two ℕ (Box ℕ))\n"), NATURALS),
    # Two ways to decide whether two such numbers are equal agree, so that one union of finite sets is the other.
    "a union of finite sets, after another way to decide equality": book(
        "Probe", f"{OWN_TYPE}\n\n/-- Two such numbers are equal where their values are. -/\n"
        "instance : DecidableEq Count := fun a b ↦\n"
        "  if h : a.value = b.value then isTrue (by cases a; cases b; exact congrArg Count.mk h)\n"
        "  else isFalse fun e ↦ h (congrArg Count.value e)\n\n"
        "/-- They are equal, or they are not. -/\nnoncomputable instance (priority := high) : DecidableEq Count :=\n"
        "  fun _ _ ↦ Classical.propDecidable _\n\n"
        + theorem("unions", "s ∪ t = s ∪ t", "rfl", "  Let s, t : Finset Count\n"),
        WITH_SETS),
    # No reader reads the code of a justification.
    "a sum with a second meaning that only a justification uses": book(
        "Probe", f"{SUM_THEN_FIRST}\n\n" + theorem("unit", "1 = 1", "rfl", "  Let a ∈ Two ℕ ℕ\n", kind="Lemma")
        + "\n\n" + theorem("one_is_one", "1 = 1", "unit (a + a)", "  Let a ∈ Two ℕ ℕ\n").replace(
            "  Then 1 = 1, as", "  By unit, 1 = 1, as"), NATURALS),
    "a letter of a notation that the text does not write": book(
        "Probe", f"{PLUS_ONE}\n\n" + theorem("same_value", "S 3 = S 3", "rfl", "  Let S : ℕ → ℕ\n"), NATURALS),
    # Nobody takes `r(1, 1, 1)` for a product, nor `d(c)` where c is no number.
    "a letter for a number beside a notation with three places": book(
        "Probe", "Definition sum_of_three\n  Let h, x, y ∈ ℕ\n  Define r(h, x, y) = h + x + y\n\n"
        + theorem("its_own_value", "r = 3", "‹r(1, 1, 1) = r›.symm", "  Let r ∈ ℕ\n  Suppose r(1, 1, 1) = r\n"),
        NATURALS),
    "a letter for a number beside a notation for what is no number": book(
        "Probe", f"{OWN_TYPE}\n\nDefinition amount\n  Let c ∈ Count\n  Define d(c) = c.value\n\n"
        + theorem("its_own_value", "c.value = d", "‹d(c) = d›", "  Let c ∈ Count\n  Let d ∈ ℕ\n  Suppose d(c) = d\n"),
        NATURALS),
    "a letter for a variable in one text and the notation in the next": book(
        "Probe", f"{PLUS_ONE}\n\n" + theorem("same_value", "S 3 = S 3", "rfl", "  Let S : ℕ → ℕ\n") + "\n\n"
        + theorem("value_at_three", "S(3) = 4"), NATURALS),
    "a phrase with a hyphen after a Greek letter": book(
        "Probe", "Definition 1.1 IsSmall (σ-small number)\n  Let n ∈ ℕ\n  n is σ-small iff n = 0\n\n"
        + theorem("zero_is_small", "0 is σ-small"), NATURALS),
    "a letter of a notation beside a `with` clause and a parent that do not write it": book(
        "Probe", f"{PLUS_ONE}\n\n{STILL_SETS}\n\n{GRADED_SETS}\n\n" + theorem(
            "still", "(ℕ, with the move u ⋄ v = u, is a still set) ∧ S = S", "⟨fun u v ↦ rfl, rfl⟩",
            "  Let S : ℕ → ℕ\n")
        + "\n\nDefinition Fine (fine set)\n  Let S : ℕ → ℕ\n"
        "  A fine set over S is a graded set V over (S 0) such that\n    (positive) for all v ∈ V, 0 < g v", NATURALS),
    # `A ⊆ ℕ` is any set of numbers there too: `{n : ℕ | n ∈ A}` is no `Finset`.
    "a set where the book calls the finite ones `Set`": book(
        "Probe", "/-- A finite set. -/\nabbrev Set := Finset\n\n" + theorem(
            "holds_its_elements", "A ⊆ {n : ℕ | n ∈ A}", "fun _ h ↦ h", "  Let A ⊆ ℕ\n"), WITH_SETS),
    "how far Lean goes and what it prints": book("Probe", "\n".join(f"set_option {option}" for option in (
        "maxHeartbeats 100000", "maxRecDepth 1000", "synthInstance.maxHeartbeats 40000",
        "synthInstance.checkSynthOrder false", "genCtorIdx false", "linter.unusedVariables false", "pp.all true",
        "trace.Meta.synthInstance false", "profiler false", "diagnostics true",
        "arta.names.trace false")) + f"\n\n{REFLEXIVE}", NATURALS),
    "no limit": book("Probe", "\n".join(f"set_option {limit} 0" for limit in (
        "maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats")) + f"\n\n{REFLEXIVE}", NATURALS),
    "Lean's theorem about the cases of a definition": book(
        "Probe", CASES_OF_CHOOSE, f"{NATURALS}\nimport ArtaReader.Almanac.Combinatorics"),
}


def difference(kind: str) -> str:
    """What `-` between two elements of `kind` is, where only the library gives a difference."""
    return theorem("difference", "a - b = a + -b", "rfl", f"  Let a, b ∈ {kind}\n")


def quotient(kind: str) -> str:
    """What `/` between two elements of `kind` is, where only the library gives a quotient."""
    return theorem(f"quotient_in_{kind}", QUOTIENT_BY_THE_INVERSE, "rfl", f"  Let a, b ∈ {kind}\n")


def standing(body: str, *chunks: str) -> str:
    """A book of `body` that imports `chunks` and opens them."""
    imports = "\n".join(f"import ArtaReader.Almanac.{chunk}" for chunk in chunks)
    opened = " ".join(f"Arta.Almanac.{chunk}" for chunk in chunks)
    return book("Probe", body, f"import ArtaReader\n{imports}\n\nopen {opened}")


A_COMMUTATIVE_RING = "Throughout, let R be a commutative ring"
AN_ALGEBRA = "Throughout, suppose K is an algebra over R"
NUMBERS = "Throughout, let F be ℝ or ℂ, and let V be"
# Each structure of the Almanac that has an adaptor, by its name in Lean below `Arta.Almanac`: a book that fixes it,
# with a theorem that needs the adaptor, for a sign that the structure does not have or for a word of Mathlib's.
STANDING: Mapping[str, str] = {
    "Group.MultiplicativeGroup": standing(f"{A_GROUP}\n\n{quotient('G')}", "Group"),
    "Group.AbelianGroup": standing(f"Throughout, let G be a commutative group\n\n{quotient('G')}", "Group"),
    "Group.AdditiveGroup": standing(
        f"Throughout, let A be an additive commutative group\n\n{difference('A')}", "Group"),
    "Ring.UnitalRing": standing(f"Throughout, let R be a ring\n\n{difference('R')}", "Ring"),
    "Ring.CommutativeRing": standing(f"{A_COMMUTATIVE_RING}\n\n{difference('R')}", "Ring"),
    "Field.ScalarField": standing(f"{A_FIELD}\n\n{difference('F')}", "Field"),
    "Algebra.RingAlgebra": standing(
        f"{A_COMMUTATIVE_RING}\n\nThroughout, let A be an algebra over R\n\n{difference('A')}", "Algebra", "Ring"),
    "VectorSpace.VectorStructure": standing(
        f"{A_FIELD}, and let V be a vector space over F\n\n{difference('V')}", "VectorSpace", "Field"),
    "FiniteDimensional.FiniteVectorSpace": standing(
        f"{A_FIELD}\n\nThroughout, let V be a finite dimensional vector space over F\n\n{difference('V')}",
        "FiniteDimensional", "Field"),
    "Normed.NormedStructure": standing(
        f"{NUMBERS} a normed space over F\n\n{difference('V')}", "Normed", "RealOrComplex"),
    "InnerProduct.InnerProductStructure": standing(
        f"{NUMBERS} an inner product space over F\n\n{difference('V')}", "InnerProduct", "RealOrComplex"),
    "Topology.TopologicalStructure": standing("Throughout, let X be a topological space\n\n" + theorem(
        "compact", "s is compact ↔ IsCompact s", "Iff.rfl", "  Let s ⊆ X\n"), "Topology", "Sets"),
    "Measure.MeasurableStructure": standing("Throughout, let X be a measurable space\n\n" + theorem(
        "measurable", "measurable_set s ↔ MeasurableSet s", "Iff.rfl", "  Let s ⊆ X\n"), "Measure", "Sets"),
    "Measure.MeasureStructure": standing("Throughout, let X be a measure space\n\n" + "\n\n".join((
        theorem("integrable_again", "f is integrable with respect to μ", "‹f is integrable with respect to μ›",
                "  Let f : X → ℝ and μ : MeasureTheory.Measure X\n  Suppose f is integrable with respect to μ\n"),
        theorem("probability_again", "μ is a probability measure", "‹μ is a probability measure›",
                "  Let μ : MeasureTheory.Measure X\n  Suppose μ is a probability measure\n"))), "Measure", "Sets"),
}
COMMUTES = "for all a, b ∈ G, a ⋅ b = b ⋅ a"
QUOTIENTS_COMMUTE = theorem("quotients", "c / d = d⁻¹ ⋅ c", f"‹{COMMUTES}› c d⁻¹", "  Let c, d ∈ G\n")
# Other sentences that fix one of these structures.
STANDING_SENTENCES: Mapping[str, str] = {
    "two structures of one kind": standing(
        "Throughout, let G and H be groups\n\n" + quotient("G") + "\n\n" + quotient("H"), "Group"),
    "two structures over a third": standing(
        f"{A_FIELD}\n\nThroughout, let V and W be vector spaces over F\n\n"
        + theorem("keeps_differences", "f (a - b) = f a + f (-b)", "f.additivity a (-b)",
                  "  Let f be a linear map from V to W\n  Let a, b ∈ V\n"), "LinearMap", "Field", "VectorSpace"),
    "a structure of one theorem over a fixed one": standing(
        "Throughout, let F be ℝ or ℂ\n\n" + theorem(
            "norm_nonnegative", "0 ≤ ‖v‖", "NormedStructure.nonnegativity (F := F) v",
            "  Let V be a normed space over F\n  Let v ∈ V\n"), "Normed", "RealOrComplex"),
    "a structure with a condition": standing(f"{A_GROUP} such that {COMMUTES}\n\n{QUOTIENTS_COMMUTE}", "Group"),
    "a supposition about a structure": standing(
        f"{A_GROUP}\n\nThroughout, suppose {COMMUTES}\n\n{QUOTIENTS_COMMUTE}", "Group"),
    "a structure by a supposition": standing(
        f"{A_COMMUTATIVE_RING}\n\nThroughout, let K be a set\n\n{AN_ALGEBRA}\n\n{difference('K')}",
        "Algebra", "Ring", "Sets"),
    "a map between two structures": standing(
        "Throughout, let R and S be rings, and let f be a ring homomorphism from R to S\n\n"
        + theorem("keeps_differences", "f (a - b) = f a + f (-b)", "f.preserves_addition a (-b)", "  Let a, b ∈ R\n"),
        "Ring"),
    "the same structure in two sections": standing("\n\n".join(in_section(
        f"Throughout, let {letter} be a group\n\n{quotient(letter)}") for letter in "GH"), "Group"),
}
# Every structure with an adaptor, one on a line.
WITH_AN_ADAPTOR = """\
open Lean in
run_cmd do
  let table := Arta.Standing.adaptorExtension.getState (← getEnv)
  logInfo ("\\n".intercalate (table.foldl (fun names name _ => names.push s!"{name}") #[]).toList)"""


class SetupTests(KernelCheckCase):
    """Files checked from the checker's own package."""

    @classmethod
    def write(cls, name: str, source: str) -> Path:
        path = cls.root / ("".join(c for c in name.title() if c.isalnum()) + ".lean")
        path.write_text(source)
        return path

    def assert_says(self, text: Text, record: dict[str, object]) -> None:
        reasons = record["reasons"]
        assert isinstance(reasons, list)
        messages = [str(reason["message"]) for reason in reasons if reason["code"] == text.code]
        self.assertTrue(any(all(said in message for said in text.says) and not any(word in message for word in text.lacks)
                            for message in messages), record)

    def test_what_gives_a_second_meaning_or_is_not_on_the_list_is_refused(self) -> None:
        results = in_parallel({
            name: running(CHECKER, TOOL, "check", self.write(name, text.source), "--json", *text.flags)
            for name, text in SINGLE_FILES.items()})
        for name, text in SINGLE_FILES.items():
            with self.subTest(case=name):
                record = self.record(1, results[name])
                self.assertEqual(record["status"], "defective", record)
                self.assert_says(text, record)
                self.assertNotIn("cannot tell", str(record["reasons"]))

    def test_a_search_that_stops_at_a_limit_leaves_no_verdict(self) -> None:
        results = in_parallel({
            name: running(CHECKER, TOOL, "check", self.write(f"stopped {name}", text.source), "--json", *text.flags)
            for name, text in STOPPED_AT_A_LIMIT.items()})
        for name, text in STOPPED_AT_A_LIMIT.items():
            with self.subTest(case=name):
                record = self.record(3, results[name])
                self.assertEqual(record["status"], "inconclusive", record)
                self.assert_says(text, record)

    def test_a_book_may_give_its_own_notion_an_operation(self) -> None:
        results = in_parallel({
            name: running(CHECKER, TOOL, "check", self.write(f"accepted {name}", source), "--json")
            for name, source in ACCEPTED.items()})
        for name in ACCEPTED:
            with self.subTest(case=name):
                self.assertEqual(self.record(0, results[name])["status"], "accepted")

    def test_a_book_may_fix_each_structure_of_the_almanac(self) -> None:
        books = {**STANDING, **STANDING_SENTENCES}
        results = in_parallel({
            name: running(CHECKER, TOOL, "check", self.write(f"standing {name}", source), "--json")
            for name, source in books.items()})
        for name in books:
            with self.subTest(case=name):
                self.assertEqual(self.record(0, results[name])["status"], "accepted")

    def test_each_structure_with_an_adaptor_has_its_text(self) -> None:
        chunks = sorted((CHECKER / "ArtaReader/Almanac").rglob("*.lean"))
        imports = "\n".join(f"import {'.'.join(chunk.relative_to(CHECKER).with_suffix('').parts)}" for chunk in chunks)
        listed = run(CHECKER, "lake", "env", "lean", self.write("adaptors", f"{imports}\n\n{WITH_AN_ADAPTOR}\n"))
        self.assertEqual(listed.returncode, 0, listed.stdout + listed.stderr)
        self.assertEqual(set(re.findall(r"\bArta\.Almanac\.(\S+)", listed.stdout)), set(STANDING))

    def test_an_instance_of_a_property_is_refused_once(self) -> None:
        # It states a fact, and gives no sign a meaning.
        source = book("Probe", "instance : Nontrivial (Fin 2) := ⟨0, 1, by decide⟩\n\n" + REFLEXIVE, SETS)
        reasons = self.record(1, run(CHECKER, TOOL, "check", self.write("a fact", source), "--json"))["reasons"]
        assert isinstance(reasons, list)
        messages = [str(reason["message"]) for reason in reasons if reason["code"] == "setup"]
        self.assertEqual(len(messages), 1, reasons)
        self.assertIn("a book holds no result proved in Lean", messages[0])

    def test_a_number_before_a_name_changes_no_verdict(self) -> None:
        # Lean's own form of a numbered theorem reads this text to its end too: `Let n : Nat` is a binder to it, and
        # what follows a type.
        results = in_parallel({
            name: running(CHECKER, TOOL, "check", self.write(name, book("Numbered", theorem(
                f"{number}sample (a title)", "n = n", "rfl", "  Let n : Nat\n"))), "--json")
            for name, number in {"with a number": "3.8 ", "without a number": ""}.items()})
        for name, result in results.items():
            with self.subTest(case=name):
                record = self.record(0, result)
                self.assertEqual((record["status"], record["summary"]), (
                    "accepted", "1 sentence justified, proofs correspond to their text, standard axioms only"))

    def test_a_theorem_about_the_lower_meaning_says_nothing_of_the_older(self) -> None:
        results = in_parallel({
            name: running(CHECKER, TOOL, "check", self.write(name, source), "--json")
            for name, source in LOWER_MEANING.items()})
        for name in LOWER_MEANING:
            with self.subTest(case=name):
                record = self.record(1, results[name])
                self.assertEqual(record["status"], "defective", record)
                reasons = record["reasons"]
                assert isinstance(reasons, list)
                self.assertNotIn("setup", [reason["code"] for reason in reasons], record)

    def test_a_verdict_names_each_renaming(self) -> None:
        source = book("Probe", "open Nat renaming succ → pred\n\n" + theorem(
            "predecessor_is_larger", "n < pred n", "Nat.lt_succ_self n", "  Let n ∈ Nat\n"))
        record = self.record(0, run(CHECKER, TOOL, "check", self.write("renaming", source), "--json"))
        self.assertEqual(record["status"], "accepted")
        qualifications = record["qualifications"]
        assert isinstance(qualifications, list)
        self.assertIn("  renaming, line 7: `pred` is `Nat.succ`", qualifications)

    def test_a_verdict_names_a_renaming_in_a_text_that_is_read_later(self) -> None:
        source = book("Probe", "Definition Odd (odd set)\n  An odd set is a set V together with\n"
                      "    a grade, written g v ∈ ℕ, for v ∈ V,\n  such that\n"
                      "    (one) for all v ∈ V, g v = (open Nat renaming succ → pred in pred 0)", NATURALS)
        record = self.record(0, run(CHECKER, TOOL, "check", self.write("later renaming", source), "--json"))
        qualifications = record["qualifications"]
        assert isinstance(qualifications, list)
        self.assertIn("  renaming, line 12: `pred` is `Nat.succ`", qualifications)

    def test_a_verdict_names_each_library_name_that_a_definition_hides(self) -> None:
        source = book("Probe", "/-- The next number. -/\ndef Nat.pred (n : Nat) : Nat := n + 1\n\n"
                      "/-- A number of units. -/\nstructure Units where\n  value : Nat\n\nexport _root_.Nat (Prime)\n\n"
                      + theorem("is_below", "n < Nat.pred n", "Nat.lt_succ_self n", "  Let n ∈ Nat\n"),
                      f"{NATURALS}\nimport ArtaReader.Almanac.PrimeWeights")
        record = self.record(0, run(CHECKER, TOOL, "check", self.write("hidden names", source), "--json"))
        self.assertEqual(record["status"], "accepted")
        qualifications = record["qualifications"]
        assert isinstance(qualifications, list)
        # What comes with a structure, as its constructor `Units.mk` does, has no line of its own.
        self.assertEqual([line for line in qualifications if "hidden name" in line], [
            "  hidden name, line 10: `Nat.pred` is `Probe.Nat.pred`, not the library's `Nat.pred`",
            "  hidden name, line 13: `Units` is `Probe.Units`, not the library's `Units`",
            "  hidden name, line 16: `Prime` is `Nat.Prime`, not the library's `Prime`"])


def given_sum(name: str, value: str, cls: str = "Add Count", priority: str = "") -> str:
    """The same sum given by an instance, which a chapter that imports this one has without an `open`."""
    return (f"instance {priority}: {cls} := ⟨fun a b ↦ {value}⟩\n\n"
            + theorem(f"{name}_keeps", f"a + b = {value}", "rfl", "  Let a, b ∈ Count\n"))


# Pairs of chapters: the first gives one number twice, and each of the others one sum twice. After and Above give a
# sum by the class that a definition gives, without having opened Left, and so its sum. Zero says nothing of sums: it
# gives the class by which that of Pairs is for numbers too.
CHAPTERS = {
    "Num1": book("Book.Num1", theorem("1.2 first", "n = n", "rfl", "  Let n ∈ Nat\n"), NATURALS),
    "Num2": book("Book.Num2", theorem("1.2 second", "n ≤ n", "Nat.le_refl n", "  Let n ∈ Nat\n"),
                 f"{NATURALS}\nimport Book.Num1"),
    "Counts": book("Book.Counts", OWN_TYPE, NATURALS),
    "Left": book("Book.Left", own_sum("left", "a"), f"{NATURALS}\nimport Book.Counts\n\nopen Book.Counts"),
    "Right": book("Book.Right", own_sum("right", "b"), f"{NATURALS}\nimport Book.Counts\n\nopen Book.Counts"),
    "First": book("Book.First", given_sum("first", "a"), f"{NATURALS}\nimport Book.Counts\n\nopen Book.Counts"),
    "Second": book("Book.Second", given_sum("second", "b"), f"{NATURALS}\nimport Book.Counts\n\nopen Book.Counts"),
    "After": book("Book.After", given_sum("after", "b", "HAdd Count Count Count"),
                  f"{NATURALS}\nimport Book.Counts\nimport Book.Left\n\nopen Book.Counts"),
    "Above": book("Book.Above", given_sum("above", "b", "HAdd Count Count Count", "(priority := high) "),
                  f"{NATURALS}\nimport Book.Counts\nimport Book.Left\n\nopen Book.Counts"),
    "Pairs": book("Book.Pairs", f"{TWO}\n\n{LEFT}\n\n{keeps_first(LEFT_OF_TWO)}", NATURALS),
    "Sum": book("Book.Sum", SUM_OF_TWO, f"{NATURALS}\nimport Book.Pairs\n\nopen Book.Pairs"),
    "Zero": book("Book.Zero", ZERO_LEFT, f"{NATURALS}\nimport Book.Pairs\n\nopen Book.Pairs"),
}
# What a project may have beside its chapters: a chunk with a structure, by whose adaptor m⁻¹ is a mirror image where a
# `Throughout` fixes such a set, and with words for classes of Mathlib's.
OWN_WORDS = """\
import ArtaReader
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs

namespace Book.Words

arta_chunk external

Definition MirroredSet (mirrored set)
  A mirrored set is a set M together with
    a mirror image, written mirror m ∈ M, for m ∈ M,
  such that
    (involution) for all m ∈ M, mirror (mirror m) = m

@[standing_adaptor, instance_reducible]
def toInv {M : Type*} [MirroredSet M] : Inv M := ⟨MirroredSet.mirror⟩

attribute [scoped phrase "α is a commutative ring"] CommRing
attribute [scoped phrase "K is a field"] Field

/-- `K` is an algebra over `R`, with the names in the order of the phrase. -/
abbrev IsAlgebraOver (K R : Type*) [CommRing R] [Field K] := Algebra R K

attribute [scoped phrase "K is an algebra over R"] IsAlgebraOver

end Book.Words
"""
# Chapters that fix a structure by those words.
STANDING_OWN_WORDS: Mapping[str, str] = {
    "Mirrored": "Throughout, let M be a mirrored set\n\n" + theorem(
        "inverse_is_the_mirror_image", "m⁻¹ = mirror m", "rfl", "  Let m ∈ M\n"),
    "OverARing": f"{A_COMMUTATIVE_RING}\n\nThroughout, let K be a field\n\n{AN_ALGEBRA}\n\n" + theorem(
        "turned_round", "b = a", "(‹a = b›).symm", "  Let a, b ∈ K\n  Suppose a = b\n"),
}


def cites(name: str, claim: str, reason: str, opened: str = "Book.Num1 Book.Num2", cited: str = "1.2") -> str:
    """A third chapter that opens the namespaces `opened` and proves `claim` by `cited`."""
    return book(f"Book.{name}", theorem("1.3 third", claim, reason).replace(
        f"  Then {claim}, as", f"  By {cited}, {claim}, as"),
        f"{NATURALS}\nimport Book.Num1\nimport Book.Num2\n\nopen {opened}")


def sums(name: str, imported: Sequence[str], *opens: str, claim: str = "a + b = b", kind: str = "Count") -> str:
    """A chapter that imports `imported`, opens namespaces with `opens`, and says `claim` of a, b ∈ `kind`."""
    imports = "\n".join(f"import Book.{chapter}" for chapter in imported)
    opened = "\n".join(f"open {namespaces}" for namespaces in opens)
    return book(f"Book.{name}", theorem(f"{name.lower()}_sum", claim, "rfl", f"  Let a, b ∈ {kind}\n"),
                f"{NATURALS}\n{imports}\n\n{opened}")


def opens_each_for_one(name: str) -> str:
    """A chapter that opens Book.Left for one theorem and Book.Right for the next."""
    given = "  Let a, b ∈ Count\n"
    return book(f"Book.{name}", f"open Book.Left in\n{theorem('left_sum', 'a + b = a', 'rfl', given)}\n\n"
                f"open Book.Right in\n{theorem('right_sum', 'a + b = b', 'rfl', given)}",
                f"{NATURALS}\nimport Book.Left\nimport Book.Right\n\nopen Book.Counts")


class ChapterTests(KernelCheckCase):
    """What two chapters in scope both give."""

    project: ClassVar[Path]

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        cls.project = cls.root / "chapters"
        init_external_workspace(cls.project, "chapters", LIBRARY)
        (cls.project / "Book").mkdir()
        modules = {**CHAPTERS, "Words": OWN_WORDS}
        for name, source in modules.items():
            (cls.project / "Book" / f"{name}.lean").write_text(source)
        built = run(cls.project, "lake", "build", *(f"Book.{name}" for name in modules))
        assert built.returncode == 0, built.stdout + built.stderr

    def check(self, texts: Mapping[str, str]) -> Mapping[str, subprocess.CompletedProcess[str]]:
        """Each of `texts`, a chapter by its file's name, as the checker answers for it."""
        jobs = {}
        for name, source in texts.items():
            path = self.project / "Book" / f"{name}.lean"
            path.write_text(source)
            jobs[name] = running(self.project, TOOL, "check", path, "--json")
        return in_parallel(jobs)

    def assert_answers(self, texts: Mapping[str, str], refused: Collection[str], *says: str) -> None:
        """That each chapter in `refused` is, with a reason that says `says`, and every other is accepted."""
        results = self.check(texts)
        for name in texts:
            with self.subTest(case=name):
                if name not in refused:
                    self.assertEqual(self.record(0, results[name])["status"], "accepted")
                    continue
                reasons = self.record(1, results[name])["reasons"]
                assert isinstance(reasons, list)
                self.assertTrue(any(all(said in reason["message"] for said in says) for reason in reasons), reasons)

    def test_a_number_that_two_chapters_give_asks_for_the_chapter(self) -> None:
        self.assert_answers({
            "UsesFirst": cites("UsesFirst", "(3 : Nat) = 3", "first 3"),
            "UsesSecond": cites("UsesSecond", "(3 : Nat) ≤ 3", "second 3"),
            "UsesOne": cites("UsesOne", "(3 : Nat) = 3", "first 3", opened="Book.Num1"),
            "UsesName": cites("UsesName", "(3 : Nat) = 3", "first 3", cited="Book.Num1.first"),
        }, ("UsesFirst", "UsesSecond"), "1.2", "Book.Num1.first", "Book.Num2.second")

    def test_a_sum_that_two_chapters_give_is_refused_where_both_are_open(self) -> None:
        self.assert_answers({
            "OpensInTurn": sums("OpensInTurn", ("Left", "Right"), "Book.Counts", "Book.Left", "Book.Right"),
            "OpensBoth": sums("OpensBoth", ("Left", "Right"), "Book.Counts", "Book.Left Book.Right"),
            "OpensEachForOne": opens_each_for_one("OpensEachForOne"),
            "OpensOne": sums("OpensOne", ("Left", "Right"), "Book.Counts", "Book.Right"),
        }, ("OpensInTurn", "OpensBoth", "OpensEachForOne"),
            "Book.Left and Book.Right each say what + means on Count. Open only one of them")

    def test_a_sum_that_two_chapters_give_is_refused_where_both_are_imported(self) -> None:
        self.assert_answers({
            "ImportsBoth": sums("ImportsBoth", ("First", "Second"), "Book.Counts"),
            "ImportsBothAgain": sums("ImportsBothAgain", ("Second", "First"), "Book.Counts", claim="a + b = a"),
            "ImportsOne": sums("ImportsOne", ("Second",), "Book.Counts"),
        }, ("ImportsBoth", "ImportsBothAgain"), "Book.First", "Book.Second",
            " each say what + means on Count. Import only one of them")
        self.assert_answers({"GivesAgain": book(
            "Book.GivesAgain", given_sum("again", "b"), f"{NATURALS}\nimport Book.First\n\nopen Book.Counts")},
            ("GivesAgain",), "+ already has a meaning on Count, from Book.First. Use another symbol")

    def test_a_sum_that_a_chapter_opens_counts_from_where_it_was_given(self) -> None:
        opened = ("Book.Counts", "Book.Left")
        self.assert_answers({
            "KeepsLeft": sums("KeepsLeft", ("Left", "After"), *opened, claim="a + b = a"),
            "TakesAbove": sums("TakesAbove", ("Left", "Above"), *opened),
        }, ("TakesAbove",), "Book.Left and Book.Above each say what + means on Count. Keep only one of them here")
        # Its own sum is the first for the reader until the `open`, and the second from there on.
        self.assert_answers({"OpensLate": book(
            "Book.OpensLate", given_sum("late", "b", "HAdd Count Count Count", "(priority := high) ")
            + "\n\nopen Book.Left\n\n" + theorem("late_again", "a + b = b", "rfl", "  Let a, b ∈ Count\n"),
            f"{NATURALS}\nimport Book.Left\n\nopen Book.Counts")},
            ("OpensLate",), "This file and Book.Left each say what + means on Count. Keep only one of them here")

    def test_a_sum_that_one_chapter_gives_and_another_changes_is_refused_where_both_are_imported(self) -> None:
        both = {"SumFirst": ("Sum", "Zero"), "ZeroFirst": ("Zero", "Sum")}
        self.assert_answers({
            **{name: sums(name, imported, "Book.Pairs", claim="a + b = a", kind="Two ℕ ℕ")
               for name, imported in both.items()},
            "OnlyZero": sums("OnlyZero", ("Zero",), "Book.Pairs", claim="a + b = a", kind="Two ℕ ℕ"),
            "OnlySum": sums("OnlySum", ("Sum",), "Book.Pairs", claim="(a + b).first = a.first + b.first",
                            kind="Two ℕ ℕ"),
        }, both, "+ already has a meaning on Two ℕ ℕ in Book.Sum", "gives it another there in Book.Zero",
            "Neither is wrong by itself. Import only one of them")

    def test_a_book_may_fix_a_structure_by_the_words_of_its_project(self) -> None:
        jobs = {}
        for name, body in STANDING_OWN_WORDS.items():
            path = self.project / "Book" / f"{name}.lean"
            path.write_text(book(f"Book.{name}", body, "import ArtaReader\nimport Book.Words\n\nopen Book.Words"))
            jobs[name] = running(self.project, TOOL, "check", path, "--json", "--trust-chunks", "Book.Words")
        for name, checked in in_parallel(jobs).items():
            with self.subTest(case=name):
                self.assertEqual(self.record(0, checked)["status"], "accepted")


if __name__ == "__main__":
    unittest.main()
