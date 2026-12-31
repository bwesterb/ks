import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-!
# Three lemmas on real numbers

* `three_points` : a line that meets the unit circle in three different points does not exist.
* `cubic_zero` : a cubic form in two variables with four different zeros on the projective line is 0
  (the cofactors are written by gen_cubic.py).
* `sorted_enough` : a property of four indices that does not change under the three neighbour swaps holds
  everywhere if it holds for `i ≤ j ≤ k ≤ l`.
-/

namespace QuarticPencil

/-- If `k + ρ p + j r = 0` at three different points `(p, r)` of the unit circle, then `k = ρ = j = 0`. -/
theorem three_points {k ρ j p₁ r₁ p₂ r₂ p₃ r₃ : ℝ} (h₁ : p₁ ^ 2 + r₁ ^ 2 = 1) (h₂ : p₂ ^ 2 + r₂ ^ 2 = 1)
    (h₃ : p₃ ^ 2 + r₃ ^ 2 = 1) (e₁ : k + ρ * p₁ + j * r₁ = 0) (e₂ : k + ρ * p₂ + j * r₂ = 0)
    (e₃ : k + ρ * p₃ + j * r₃ = 0) (d₁₂ : ¬(p₁ = p₂ ∧ r₁ = r₂)) (d₁₃ : ¬(p₁ = p₃ ∧ r₁ = r₃))
    (d₂₃ : ¬(p₂ = p₃ ∧ r₂ = r₃)) : k = 0 ∧ ρ = 0 ∧ j = 0 := by
  by_cases h0 : ρ = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h0
    exact ⟨by linarith, rfl, rfl⟩
  exfalso
  have N : ρ ^ 2 + j ^ 2 ≠ 0 := by
    intro h
    have a : ρ = 0 := by nlinarith [sq_nonneg ρ, sq_nonneg j]
    have b : j = 0 := by nlinarith [sq_nonneg ρ, sq_nonneg j]
    exact h0 ⟨a, b⟩
  -- for two different points on the line, the normal is parallel to their sum
  have key : ∀ {p r p' r' : ℝ}, p ^ 2 + r ^ 2 = 1 → p' ^ 2 + r' ^ 2 = 1 → k + ρ * p + j * r = 0 →
      k + ρ * p' + j * r' = 0 → ¬(p = p' ∧ r = r') → ρ * (r + r') - j * (p + p') = 0 := by
    intro p r p' r' h h' e e' d
    have a : (ρ * (r + r') - j * (p + p')) * (p - p') = 0 := by
      linear_combination (r + r') * (e - e') - j * (h - h')
    have b : (ρ * (r + r') - j * (p + p')) * (r - r') = 0 := by
      linear_combination (-(p + p')) * (e - e') + ρ * (h - h')
    by_contra g
    exact d ⟨by linarith [(mul_eq_zero.1 a).resolve_left g], by linarith [(mul_eq_zero.1 b).resolve_left g]⟩
  have g₁₂ := key h₁ h₂ e₁ e₂ d₁₂
  have g₁₃ := key h₁ h₃ e₁ e₃ d₁₃
  have a : (ρ ^ 2 + j ^ 2) * (p₂ - p₃) = 0 := by linear_combination ρ * (e₂ - e₃) - j * (g₁₂ - g₁₃)
  have b : (ρ ^ 2 + j ^ 2) * (r₂ - r₃) = 0 := by linear_combination j * (e₂ - e₃) + ρ * (g₁₂ - g₁₃)
  exact d₂₃ ⟨by linarith [(mul_eq_zero.1 a).resolve_left N], by linarith [(mul_eq_zero.1 b).resolve_left N]⟩

/-- A cubic form in two variables with four different zeros on the projective line is 0. -/
theorem cubic_zero {p q r t : ℝ} {c s : Fin 4 → ℝ}
    (h : ∀ i, p * c i ^ 3 + q * (c i ^ 2 * s i) + r * (c i * s i ^ 2) + t * s i ^ 3 = 0)
    (hd : ∀ i j, i ≠ j → c i * s j - c j * s i ≠ 0) : p = 0 ∧ q = 0 ∧ r = 0 ∧ t = 0 := by
  have D := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hd 0 1 (by decide)) (hd 0 2 (by decide)))
    (hd 0 3 (by decide))) (hd 1 2 (by decide))) (hd 1 3 (by decide))) (hd 2 3 (by decide))
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  refine ⟨(mul_eq_zero.1 ?_).resolve_right D, (mul_eq_zero.1 ?_).resolve_right D, (mul_eq_zero.1 ?_).resolve_right D,
    (mul_eq_zero.1 ?_).resolve_right D⟩
  · linear_combination ((c 1 ^ 2 * s 1) * (c 2 * s 2 ^ 2) * (s 3 ^ 3) - (c 1 ^ 2 * s 1) * (s 2 ^ 3) * (c 3 * s 3 ^ 2) - (c 1 * s 1 ^ 2) * (c 2 ^ 2 * s 2) * (s 3 ^ 3) + (c 1 * s 1 ^ 2) * (s 2 ^ 3) * (c 3 ^ 2 * s 3) + (s 1 ^ 3) * (c 2 ^ 2 * s 2) * (c 3 * s 3 ^ 2) - (s 1 ^ 3) * (c 2 * s 2 ^ 2) * (c 3 ^ 2 * s 3)) * h0 + -((c 0 ^ 2 * s 0) * (c 2 * s 2 ^ 2) * (s 3 ^ 3) - (c 0 ^ 2 * s 0) * (s 2 ^ 3) * (c 3 * s 3 ^ 2) - (c 0 * s 0 ^ 2) * (c 2 ^ 2 * s 2) * (s 3 ^ 3) + (c 0 * s 0 ^ 2) * (s 2 ^ 3) * (c 3 ^ 2 * s 3) + (s 0 ^ 3) * (c 2 ^ 2 * s 2) * (c 3 * s 3 ^ 2) - (s 0 ^ 3) * (c 2 * s 2 ^ 2) * (c 3 ^ 2 * s 3)) * h1 + ((c 0 ^ 2 * s 0) * (c 1 * s 1 ^ 2) * (s 3 ^ 3) - (c 0 ^ 2 * s 0) * (s 1 ^ 3) * (c 3 * s 3 ^ 2) - (c 0 * s 0 ^ 2) * (c 1 ^ 2 * s 1) * (s 3 ^ 3) + (c 0 * s 0 ^ 2) * (s 1 ^ 3) * (c 3 ^ 2 * s 3) + (s 0 ^ 3) * (c 1 ^ 2 * s 1) * (c 3 * s 3 ^ 2) - (s 0 ^ 3) * (c 1 * s 1 ^ 2) * (c 3 ^ 2 * s 3)) * h2 + -((c 0 ^ 2 * s 0) * (c 1 * s 1 ^ 2) * (s 2 ^ 3) - (c 0 ^ 2 * s 0) * (s 1 ^ 3) * (c 2 * s 2 ^ 2) - (c 0 * s 0 ^ 2) * (c 1 ^ 2 * s 1) * (s 2 ^ 3) + (c 0 * s 0 ^ 2) * (s 1 ^ 3) * (c 2 ^ 2 * s 2) + (s 0 ^ 3) * (c 1 ^ 2 * s 1) * (c 2 * s 2 ^ 2) - (s 0 ^ 3) * (c 1 * s 1 ^ 2) * (c 2 ^ 2 * s 2)) * h3

  · linear_combination -((c 1 ^ 3) * (c 2 * s 2 ^ 2) * (s 3 ^ 3) - (c 1 ^ 3) * (s 2 ^ 3) * (c 3 * s 3 ^ 2) - (c 1 * s 1 ^ 2) * (c 2 ^ 3) * (s 3 ^ 3) + (c 1 * s 1 ^ 2) * (s 2 ^ 3) * (c 3 ^ 3) + (s 1 ^ 3) * (c 2 ^ 3) * (c 3 * s 3 ^ 2) - (s 1 ^ 3) * (c 2 * s 2 ^ 2) * (c 3 ^ 3)) * h0 + ((c 0 ^ 3) * (c 2 * s 2 ^ 2) * (s 3 ^ 3) - (c 0 ^ 3) * (s 2 ^ 3) * (c 3 * s 3 ^ 2) - (c 0 * s 0 ^ 2) * (c 2 ^ 3) * (s 3 ^ 3) + (c 0 * s 0 ^ 2) * (s 2 ^ 3) * (c 3 ^ 3) + (s 0 ^ 3) * (c 2 ^ 3) * (c 3 * s 3 ^ 2) - (s 0 ^ 3) * (c 2 * s 2 ^ 2) * (c 3 ^ 3)) * h1 + -((c 0 ^ 3) * (c 1 * s 1 ^ 2) * (s 3 ^ 3) - (c 0 ^ 3) * (s 1 ^ 3) * (c 3 * s 3 ^ 2) - (c 0 * s 0 ^ 2) * (c 1 ^ 3) * (s 3 ^ 3) + (c 0 * s 0 ^ 2) * (s 1 ^ 3) * (c 3 ^ 3) + (s 0 ^ 3) * (c 1 ^ 3) * (c 3 * s 3 ^ 2) - (s 0 ^ 3) * (c 1 * s 1 ^ 2) * (c 3 ^ 3)) * h2 + ((c 0 ^ 3) * (c 1 * s 1 ^ 2) * (s 2 ^ 3) - (c 0 ^ 3) * (s 1 ^ 3) * (c 2 * s 2 ^ 2) - (c 0 * s 0 ^ 2) * (c 1 ^ 3) * (s 2 ^ 3) + (c 0 * s 0 ^ 2) * (s 1 ^ 3) * (c 2 ^ 3) + (s 0 ^ 3) * (c 1 ^ 3) * (c 2 * s 2 ^ 2) - (s 0 ^ 3) * (c 1 * s 1 ^ 2) * (c 2 ^ 3)) * h3

  · linear_combination ((c 1 ^ 3) * (c 2 ^ 2 * s 2) * (s 3 ^ 3) - (c 1 ^ 3) * (s 2 ^ 3) * (c 3 ^ 2 * s 3) - (c 1 ^ 2 * s 1) * (c 2 ^ 3) * (s 3 ^ 3) + (c 1 ^ 2 * s 1) * (s 2 ^ 3) * (c 3 ^ 3) + (s 1 ^ 3) * (c 2 ^ 3) * (c 3 ^ 2 * s 3) - (s 1 ^ 3) * (c 2 ^ 2 * s 2) * (c 3 ^ 3)) * h0 + -((c 0 ^ 3) * (c 2 ^ 2 * s 2) * (s 3 ^ 3) - (c 0 ^ 3) * (s 2 ^ 3) * (c 3 ^ 2 * s 3) - (c 0 ^ 2 * s 0) * (c 2 ^ 3) * (s 3 ^ 3) + (c 0 ^ 2 * s 0) * (s 2 ^ 3) * (c 3 ^ 3) + (s 0 ^ 3) * (c 2 ^ 3) * (c 3 ^ 2 * s 3) - (s 0 ^ 3) * (c 2 ^ 2 * s 2) * (c 3 ^ 3)) * h1 + ((c 0 ^ 3) * (c 1 ^ 2 * s 1) * (s 3 ^ 3) - (c 0 ^ 3) * (s 1 ^ 3) * (c 3 ^ 2 * s 3) - (c 0 ^ 2 * s 0) * (c 1 ^ 3) * (s 3 ^ 3) + (c 0 ^ 2 * s 0) * (s 1 ^ 3) * (c 3 ^ 3) + (s 0 ^ 3) * (c 1 ^ 3) * (c 3 ^ 2 * s 3) - (s 0 ^ 3) * (c 1 ^ 2 * s 1) * (c 3 ^ 3)) * h2 + -((c 0 ^ 3) * (c 1 ^ 2 * s 1) * (s 2 ^ 3) - (c 0 ^ 3) * (s 1 ^ 3) * (c 2 ^ 2 * s 2) - (c 0 ^ 2 * s 0) * (c 1 ^ 3) * (s 2 ^ 3) + (c 0 ^ 2 * s 0) * (s 1 ^ 3) * (c 2 ^ 3) + (s 0 ^ 3) * (c 1 ^ 3) * (c 2 ^ 2 * s 2) - (s 0 ^ 3) * (c 1 ^ 2 * s 1) * (c 2 ^ 3)) * h3

  · linear_combination -((c 1 ^ 3) * (c 2 ^ 2 * s 2) * (c 3 * s 3 ^ 2) - (c 1 ^ 3) * (c 2 * s 2 ^ 2) * (c 3 ^ 2 * s 3) - (c 1 ^ 2 * s 1) * (c 2 ^ 3) * (c 3 * s 3 ^ 2) + (c 1 ^ 2 * s 1) * (c 2 * s 2 ^ 2) * (c 3 ^ 3) + (c 1 * s 1 ^ 2) * (c 2 ^ 3) * (c 3 ^ 2 * s 3) - (c 1 * s 1 ^ 2) * (c 2 ^ 2 * s 2) * (c 3 ^ 3)) * h0 + ((c 0 ^ 3) * (c 2 ^ 2 * s 2) * (c 3 * s 3 ^ 2) - (c 0 ^ 3) * (c 2 * s 2 ^ 2) * (c 3 ^ 2 * s 3) - (c 0 ^ 2 * s 0) * (c 2 ^ 3) * (c 3 * s 3 ^ 2) + (c 0 ^ 2 * s 0) * (c 2 * s 2 ^ 2) * (c 3 ^ 3) + (c 0 * s 0 ^ 2) * (c 2 ^ 3) * (c 3 ^ 2 * s 3) - (c 0 * s 0 ^ 2) * (c 2 ^ 2 * s 2) * (c 3 ^ 3)) * h1 + -((c 0 ^ 3) * (c 1 ^ 2 * s 1) * (c 3 * s 3 ^ 2) - (c 0 ^ 3) * (c 1 * s 1 ^ 2) * (c 3 ^ 2 * s 3) - (c 0 ^ 2 * s 0) * (c 1 ^ 3) * (c 3 * s 3 ^ 2) + (c 0 ^ 2 * s 0) * (c 1 * s 1 ^ 2) * (c 3 ^ 3) + (c 0 * s 0 ^ 2) * (c 1 ^ 3) * (c 3 ^ 2 * s 3) - (c 0 * s 0 ^ 2) * (c 1 ^ 2 * s 1) * (c 3 ^ 3)) * h2 + ((c 0 ^ 3) * (c 1 ^ 2 * s 1) * (c 2 * s 2 ^ 2) - (c 0 ^ 3) * (c 1 * s 1 ^ 2) * (c 2 ^ 2 * s 2) - (c 0 ^ 2 * s 0) * (c 1 ^ 3) * (c 2 * s 2 ^ 2) + (c 0 ^ 2 * s 0) * (c 1 * s 1 ^ 2) * (c 2 ^ 3) + (c 0 * s 0 ^ 2) * (c 1 ^ 3) * (c 2 ^ 2 * s 2) - (c 0 * s 0 ^ 2) * (c 1 ^ 2 * s 1) * (c 2 ^ 3)) * h3

/-- A property of four indices that is kept by the three swaps of neighbours holds for all indices if it
holds for the sorted ones. -/
theorem sorted_enough {α : Type*} [LinearOrder α] (P : α → α → α → α → Prop)
    (s12 : ∀ i j k l, P i j k l → P j i k l) (s23 : ∀ i j k l, P i j k l → P i k j l)
    (s34 : ∀ i j k l, P i j k l → P i j l k) (h : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → P i j k l) :
    ∀ i j k l, P i j k l := by
  have h3 : ∀ i j k l, j ≤ k → k ≤ l → P i j k l := by
    intro i j k l jk kl
    rcases le_total i j with ij | ji
    · exact h i j k l ij jk kl
    · refine s12 _ _ _ _ ?_
      rcases le_total i k with ik | ki
      · exact h j i k l ji ik kl
      · refine s23 _ _ _ _ ?_
        rcases le_total i l with il | li
        · exact h j k i l jk ki il
        · exact s34 _ _ _ _ (h j k l i jk kl li)
  have h2 : ∀ i j k l, k ≤ l → P i j k l := by
    intro i j k l kl
    rcases le_total j k with jk | kj
    · exact h3 i j k l jk kl
    · refine s23 _ _ _ _ ?_
      rcases le_total j l with jl | lj
      · exact h3 i k j l kj jl
      · exact s34 _ _ _ _ (h3 i k l j kl lj)
  intro i j k l
  rcases le_total k l with kl | lk
  · exact h2 i j k l kl
  · exact s34 _ _ _ _ (h2 i j l k lk)

end QuarticPencil
