import QuarticPencil.Four

/-!
# The local test for full rank (P34, section 4)

`fullRank_of_centre`: a ray in three listed bases with four neighbours that each lie in three listed bases.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics (IsFrame Bases)
open QuarticMaximum

namespace QuarticPencil

variable {V : Type*} [DecidableEq V] {x : V → E} {T : Set (Finset V)} {Q : E → E → E → E → ℝ}

/-- A ray in three different listed bases is special for every quartic that sums to zero on the listed
bases; and it is not the zero vector. -/
theorem InThree.special (hB : Bases x T) {v : V} (h : InThree x T v) (hQ : IsQuartic Q) (hv : Vanishes Q x T) :
    Special Q (x v) ∧ x v ≠ 0 := by
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, h₁, h₂, h₃, d₁₂, d₁₃, d₂₃⟩ := h
  exact ⟨special_of_three_bases hB hQ hv h₁ h₂ h₃ d₁₂ d₁₃ d₂₃, (hB _ h₁).2.1 v (by simp)⟩

/-- **The local test** (P34, section 4).  If a ray `v` lies in three different listed bases, and four
different rays at right angles to `v` each lie in three different listed bases, then the family has
full rank in degree four. -/
theorem fullRank_of_centre (hB : Bases x T) {v : V} (h : InThree x T v) (u : Fin 4 → V)
    (hu : ∀ i, ⟪x v, x (u i)⟫_ℝ = 0) (hd : ∀ i j, i ≠ j → ∀ r : ℝ, x (u i) ≠ r • x (u j))
    (h' : ∀ i, InThree x T (u i)) : FullRank x T := by
  intro Q hQ hv
  obtain ⟨sv, v0⟩ := h.special hB hQ hv
  exact sumsToZero_of_four hQ v0 sv (fun i => x (u i)) (fun i => ((h' i).special hB hQ hv).2) hu hd
    (fun i => ((h' i).special hB hQ hv).1)

end QuarticPencil
