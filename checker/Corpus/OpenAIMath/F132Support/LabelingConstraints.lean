-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader
import ArtaReader.Almanac.FiniteSets
import ArtaReader.Almanac.ElementaryFunctions

import Corpus.OpenAIMath.F132Support.TournamentCounts

open scoped Arta.Almanac.Functions

namespace OAI

open Arta.Almanac.Sets

arta_book


noncomputable section
open scoped Classical

namespace Paper320.Tournament
variable {k : ℕ} (T : Tournament k)

Lemma mem_internalEdges
  Let I : Finset (Fin k).
  Let p : Fin k × Fin k.
  Then p ∈ T.internalEdges I ↔ (p.1 ∈ I ∧ p.2 ∈ I) ∧ T.Adj p.1 p.2.
Proof
  By Arta.Almanac.FiniteSets.member_filter and Arta.Almanac.FiniteSums.member_product, p ∈ T.internalEdges I ↔ (p.1 ∈ I ∧ p.2 ∈ I) ∧ T.Adj p.1 p.2, as desired
    := by simp only [Tournament.internalEdges, Arta.Almanac.FiniteSets.member_filter, Arta.Almanac.FiniteSums.member_product]

Lemma labelingConstraint_iff
  Let α be a set.
  Let β be a set.
  Suppose Nonempty α.
  Let s : Finset α.
  Let v : α → Fin k.
  Let m : α → β.
  Suppose v is injective.
  Let A : (Fin k × Fin k) → β.
  Then (∀ i ∈ s, ∀ j ∈ s, T.Adj (v i) (v j) → A (v i,v j) = m j) ↔
        ∀ p ∈ T.internalEdges (s.image v), A p = m (Function.invFun v p.2).
Proof
  First suppose ∀ i ∈ s, ∀ j ∈ s, T.Adj (v i) (v j) → A (v i,v j) = m j
    Let p ∈ T.internalEdges (s.image v)
    By mem_internalEdges, (p.1 ∈ s.image v ∧ p.2 ∈ s.image v) ∧ T.Adj p.1 p.2
      := (T.mem_internalEdges (s.image v) p).mp ‹p ∈ T.internalEdges (s.image v)›
    Choose i ∈ s such that v i = p.1, and call this firstPreimage
      := (Arta.Almanac.FiniteSets.member_image s v p.1).mp this.1.1
    Choose j ∈ s such that v j = p.2, and call this secondPreimage
      := (Arta.Almanac.FiniteSets.member_image s v p.2).mp ‹(p.1 ∈ s.image v ∧ p.2 ∈ s.image v) ∧ T.Adj p.1 p.2›.1.2
    Note T.Adj p.1 p.2
      := ‹(p.1 ∈ s.image v ∧ p.2 ∈ s.image v) ∧ T.Adj p.1 p.2›.2
    By firstPreimage and secondPreimage, p = (v i,v j)
      := Prod.ext firstPreimage.2.symm secondPreimage.2.symm
    Substituting (v i,v j) for p
    Because ∀ i ∈ s, ∀ j ∈ s, T.Adj (v i) (v j) → A (v i,v j) = m j, A (v i,v j) = m (Function.invFun v (v j)), as desired using firstPreimage and secondPreimage
      := by
        rw [Arta.Almanac.Functions.invFun_left (f := v) (x := j) ‹Function.Injective v›]
        exact ‹∀ i ∈ s, ∀ j ∈ s, T.Adj (v i) (v j) → A (v i,v j) = m j› i firstPreimage.1 j secondPreimage.1 ‹T.Adj (v i) (v j)›
  Conversely, suppose ∀ p ∈ T.internalEdges (s.image v), A p = m (Function.invFun v p.2)
    Let i ∈ s
    Let j ∈ s
    Suppose T.Adj (v i) (v j)
    By Arta.Almanac.FiniteSets.member_image, v i ∈ s.image v
      := (Arta.Almanac.FiniteSets.member_image s v (v i)).mpr ⟨i,‹i ∈ s›,rfl⟩
    By Arta.Almanac.FiniteSets.member_image, v j ∈ s.image v
      := (Arta.Almanac.FiniteSets.member_image s v (v j)).mpr ⟨j,‹j ∈ s›,rfl⟩
    By mem_internalEdges, (v i,v j) ∈ T.internalEdges (s.image v)
      := (T.mem_internalEdges (s.image v) (v i,v j)).mpr
        ⟨⟨‹v i ∈ s.image v›,‹v j ∈ s.image v›⟩,‹T.Adj (v i) (v j)›⟩
    Because ∀ p ∈ T.internalEdges (s.image v), A p = m (Function.invFun v p.2), A (v i,v j) = m (Function.invFun v (v j))
      := ‹∀ p ∈ T.internalEdges (s.image v), A p = m (Function.invFun v p.2)› (v i,v j) this
    Hence A (v i,v j) = m j, as desired
      := by rw [Arta.Almanac.Functions.invFun_left (f := v) (x := j) ‹Function.Injective v›] at this; exact this

end Paper320.Tournament

end

end OAI
