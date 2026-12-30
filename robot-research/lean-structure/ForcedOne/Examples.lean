import ForcedOne.Main
import Exchange.Examples

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive

namespace ForcedOne

/-- **Forced ones exist**, so the bound is about something: on the 31 rays of Conway and Kochen every ray is forced to
one, because there is no colouring.  Hence `OneNeeds N` is false from `N = 32` on. -/
theorem not_oneNeeds_32 : ¬OneNeeds 32 := by
  intro h
  have hk := Exchange.Examples.ck_isKS
  have := h (Fin 31) _ 0 ⟨hk.ne_zero, hk.not_parallel⟩ fun c hc => by
    exfalso
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, a, b, d⟩ := hk.uncolourable c hc.not_orth
    obtain ⟨i, hi⟩ := hc.meets ![u, v, w] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      exacts [o1, o2, symm0 o1, o3, symm0 o2, symm0 o3]) (fun _ => Set.mem_univ _)
    fin_cases i
    exacts [a hi, b hi, d hi]
  simp at this

/-- **The graph statement needs "no four-cycle"**: it fails for the complete graph on eleven points. -/
theorem fivePairs_needs_noSquare : ¬∃ S : Finset (Fin 11), (∀ a ∈ S, ∀ b ∈ S, ¬(⊤ : SimpleGraph (Fin 11)).Adj a b) ∧
    ∀ a b c, (⊤ : SimpleGraph (Fin 11)).Adj a b → (⊤ : SimpleGraph (Fin 11)).Adj b c →
      (⊤ : SimpleGraph (Fin 11)).Adj a c → a ∈ S ∨ b ∈ S ∨ c ∈ S := by
  rintro ⟨S, h1, h2⟩
  have h1 : ∀ a ∈ S, ∀ b ∈ S, a = b := fun a ha b hb => by simpa using h1 a ha b hb
  have := h2 0 1 2 (by decide) (by decide) (by decide)
  have := h2 3 4 5 (by decide) (by decide) (by decide)
  rcases ‹0 ∈ S ∨ _› with h | h | h <;> rcases this with h' | h' | h' <;> exact absurd (h1 _ h _ h') (by decide)

end ForcedOne
