import ArtaReader.Almanac.IdentificationLaws
import ArtaReader.Almanac.Logic
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Defined identification relations supplied by the Almanac

The clauses of each definition determine what an inclusion must preserve. Injectivity
identifies the source with its image, where the target's operations restrict to the source's
operations. No assertion is made about elements outside that image. A book proves an instance
of a definition before adopting it; importing this chunk alone adopts nothing.
-/

namespace Arta.Almanac.Identifications

open Arta.Almanac.Sets

arta_chunk

Definition subfield
  Let K be a set.
  Let L be a set.
  Suppose _root_.Field K.
  Suppose _root_.Field L.
  Let f : K → L.
  K is a subfield of L via f iff Function.Injective f ∧
    f 0 = 0 ∧ f 1 = 1 ∧
    (∀ a b, f (a + b) = f a + f b) ∧
    (∀ a b, f (a ⋅ b) = f a ⋅ f b).

arta_identification subfield

Definition orderedSubmonoid
  Let M be a set.
  Let N be a set.
  Suppose _root_.AddCommMonoid M.
  Suppose _root_.AddCommMonoid N.
  Suppose _root_.PartialOrder M.
  Suppose _root_.PartialOrder N.
  Suppose _root_.IsOrderedAddMonoid M.
  Suppose _root_.IsOrderedAddMonoid N.
  Let f : M → N.
  M is an ordered submonoid of N via f iff Function.Injective f ∧
    f 0 = 0 ∧ (∀ a b, f (a + b) = f a + f b) ∧
    (∀ a b, f a ≤ f b ↔ a ≤ b).

arta_identification orderedSubmonoid

arta_plumbing "complex conjugation as a ring homomorphism"
  starRingEnd

arta_plumbing "adjoining a bottom preserves the ordered additive monoid structure"
  WithBot.instIsOrderedAddMonoid

end Arta.Almanac.Identifications
