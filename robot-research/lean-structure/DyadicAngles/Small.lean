import DyadicAngles.Statement
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

/-! # Colourings over the fields with two and four elements -/

namespace DyadicAngles

theorem dot3 {κ : Type*} [CommRing κ] (r s : Fin 3 → κ) : r ⬝ᵥ s = r 0 * s 0 + r 1 * s 1 + r 2 * s 2 := by
  simp [dotProduct, Fin.sum_univ_three]

/-! ### Four elements: the forms `α a² + a b + γ b²` with `α γ ∈ {ω, ω + 1}` -/

namespace F4

/-- The form at the point `a = r₀ + 1`, `b = r₁ + 1`. -/
def form (α γ r0 r1 : F4) : F4 := α * (r0 + 1) * (r0 + 1) + (r0 + 1) * (r1 + 1) + γ * (r1 + 1) * (r1 + 1)

/-- The allowed coefficients. -/
def ok (α γ : F4) : Bool := decide (α * γ = w ∨ α * γ = v)

theorem last : ∀ a b c : F4, a * a + b * b + c * c = 1 → c = 1 + a + b := by decide +kernel

theorem pair_table : ∀ a b c d : F4, a * c + b * d + (1 + a + b) * (1 + c + d) = 0 → ∀ α γ : F4, ok α γ = true →
    form α γ a b = 1 → form α γ c d ≠ 1 := by decide +kernel

theorem base_table : ∀ a b c d : F4, a * c + b * d + (1 + a + b) * (1 + c + d) = 0 →
    ∀ e f : F4, a * e + b * f + (1 + a + b) * (1 + e + f) = 0 → c * e + d * f + (1 + c + d) * (1 + e + f) = 0 →
    ∀ α γ : F4, ok α γ = true → form α γ a b = 1 ∨ form α γ c d = 1 ∨ form α γ e f = 1 := by decide +kernel

theorem avoid_table : ∀ a b c d : F4, ∃ α γ : F4, ok α γ = true ∧ form α γ a b ≠ 1 ∧ form α γ c d ≠ 1 := by
  decide +kernel

theorem colouring {α γ : F4} (h : ok α γ = true) : SphereColouring F4 {r | form α γ (r 0) (r 1) = 1} where
  pair r s hr hs hrs := by
    rw [dot3] at hr hs hrs
    rw [last _ _ _ hr, last _ _ _ hs] at hrs
    exact pair_table _ _ _ _ hrs _ _ h
  base r s t hr hs ht hrs hrt hst := by
    rw [dot3] at hr hs ht hrs hrt hst
    rw [last _ _ _ hr, last _ _ _ hs] at hrs
    rw [last _ _ _ hr, last _ _ _ ht] at hrt
    rw [last _ _ _ hs, last _ _ _ ht] at hst
    exact base_table _ _ _ _ hrs _ _ hrt hst _ _ h

/-- **Any two vectors can be 0 at the same time** in a colouring over four elements. -/
theorem avoids : Avoids F4 2 := by
  intro P hP
  obtain ⟨r, s, h⟩ : ∃ r s, P ⊆ {r, s} := by
    rcases P.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · exact ⟨0, 0, by simp⟩
    · have : (P.erase r).card ≤ 1 := by rw [Finset.card_erase_of_mem hr]; omega
      obtain ⟨s, hs⟩ := Finset.card_le_one_iff_subset_singleton.1 this
      refine ⟨r, s, fun t ht => ?_⟩
      by_cases e : t = r
      · simp [e]
      · have := hs (Finset.mem_erase.2 ⟨e, ht⟩)
        simp at this; simp [this]
  obtain ⟨α, γ, h0, h1, h2⟩ := avoid_table (r 0) (r 1) (s 0) (s 1)
  refine ⟨_, colouring h0, fun t ht => ?_⟩
  have := h ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  · exact h1
  · exact h2

end F4

/-! ### Two elements: the three axes -/

namespace F2

/-- The axes. -/
def ax (i : Fin 3) : Fin 3 → ZMod 2 := Pi.single i 1

theorem ax_inj : Function.Injective ax := by decide

theorem is_ax : ∀ r s : Fin 3 → ZMod 2, r ⬝ᵥ r = 1 → s ⬝ᵥ s = 1 → r ⬝ᵥ s = 0 → ∃ i, r = ax i := by decide +kernel

theorem ax_dot : ∀ i j, i ≠ j → ax i ⬝ᵥ ax j = 0 := by decide

theorem third : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide

theorem ax_ne : ∀ i j, ax i ⬝ᵥ ax j = 0 → i ≠ j := by decide

/-- "The ray reduces to the axis `i`" is a colouring. -/
theorem colouring (i : Fin 3) : SphereColouring (ZMod 2) {r | r = ax i} where
  pair r s _ hs hrs hr h := by
    rw [Set.mem_ofPred_eq] at hr h
    rw [hr, ← h, hs] at hrs; exact absurd hrs (by decide)
  base r s t hr hs ht hrs hrt hst := by
    obtain ⟨a, rfl⟩ := is_ax r s hr hs hrs
    obtain ⟨b, rfl⟩ := is_ax s t hs ht hst
    obtain ⟨c, rfl⟩ := is_ax t (ax b) ht hs (by rw [dotProduct_comm]; exact hst)
    rcases third a b c i (ax_ne _ _ hrs) (ax_ne _ _ hrt) (ax_ne _ _ hst) with h | h | h
    · exact Or.inl (h ▸ rfl)
    · exact Or.inr (Or.inl (h ▸ rfl))
    · exact Or.inr (Or.inr (h ▸ rfl))

end F2

end DyadicAngles
