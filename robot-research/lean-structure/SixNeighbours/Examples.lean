import SixNeighbours.Main
import FifthNeighbour.Examples

/-! Controls. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour
open QuadrantSwitches.Examples hiding L6 T6 ok6
open FifthNeighbour.Examples

namespace SixNeighbours.Examples

set_option maxRecDepth 100000 in
/-- **The hypotheses can be met, and six is the exact number**: 32 rays (so at most 35), `(0,0,1)` cannot be zero, five untouched bases on
thirteen rays, the repeated rays `(1,1,1)`, `(0,-1,1)` lie together in one of them; exactly six neighbours. -/
theorem six_sharp : IsRays (sys L6 : Fin 32 → E) ∧ Fintype.card (Fin 32) ≤ 35 ∧ CannotBeZero (sys L6 : Fin 32 → E) 0 ∧
    (untouched (sys L6 : Fin 32 → E) (allBases (sys L6)) (sys L6 (0 : Fin 32))).card = 5 ∧
    (usedRays (sys L6 : Fin 32 → E) (allBases (sys L6)) (sys L6 (0 : Fin 32))).card = 13 ∧
    RepeatedTogether (sys L6 : Fin 32 → E) 0 ∧ (neighbours (sys L6 : Fin 32 → E) 0).card = 6 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := six_occur
  obtain ⟨g, f, -, -⟩ := ok6
  refine ⟨h1, by simp, h2, h3, h4, ⟨7, 13, by decide, ?_, ?_, {7, 13, 15}, ?_, by simp, by simp⟩, h5⟩
  · rw [mult_eq L6 T6 g f]; decide +kernel
  · rw [mult_eq L6 T6 g f]; decide +kernel
  · rw [free_eq L6 T6 g f]; decide +kernel

/-- **"`v` cannot be zero" is needed**: 18 rays with all other hypotheses and only four neighbours. -/
theorem zero_needed : IsRays (sys LT : Fin 18 → E) ∧ ¬CannotBeZero (sys LT : Fin 18 → E) 0 ∧
    (untouched (sys LT : Fin 18 → E) (allBases (sys LT)) (sys LT (0 : Fin 18))).card = 5 ∧
    (usedRays (sys LT : Fin 18 → E) (allBases (sys LT)) (sys LT (0 : Fin 18))).card = 13 ∧
    RepeatedTogether (sys LT : Fin 18 → E) 0 ∧ (neighbours (sys LT : Fin 18 → E) 0).card = 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := first_shape
  exact ⟨h1, h5, h2, h3, ⟨5, 11, by decide, h6, h7, _, h8, by simp, by simp⟩, h4⟩

/-- **Where the method stops.**  There are heights in the strict order `K < B < H` for which the two choices of section 4 fail (with one factor
`L = 1/N` each) and the choice of section 2 fails with exactly seven pairs: the three choices alone do not exclude 36 rays.
(`W = (r²+r)/N`, `N = r²+r+1`, `K² = 1 + 1/r`, `H² = r²+r`; the products are those of `curves` and `second_family`.) -/
theorem method_stops : ∃ r B q W N : ℝ, 1 < r ∧ N = r ^ 2 + r + 1 ∧ W = (r ^ 2 + r) / N ∧ 0 < B ∧ 1 + 1 / r < B ^ 2 ∧ B ^ 2 < r ^ 2 + r ∧ 0 < q ∧
    ((r ^ 2 + r) / B + N / (B * r * q)) * (1 / N) ^ 1 = 1 ∧ (r + 1 + q) * (1 / N) ^ 1 = 1 ∧ W ^ 3 * (B * (r + W * q)) = 1 := by
  let w : ℝ → ℝ := fun r => (r ^ 2 + r) / (r ^ 2 + r + 1)
  let f : ℝ → ℝ := fun r => w r ^ 3 * ((w r + 1 / r ^ 3) * (r + w r * r ^ 2))
  have cw : ContinuousOn w (Set.Icc 1.12 1.14) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => ?_
    have : (0 : ℝ) < r := by linarith [hr.1]
    positivity
  have cf : ContinuousOn f (Set.Icc 1.12 1.14) := by
    have ci : ContinuousOn (fun r : ℝ => 1 / r ^ 3) (Set.Icc 1.12 1.14) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => ?_
      have : (0 : ℝ) < r := by linarith [hr.1]
      positivity
    exact (cw.pow 3).mul ((cw.add ci).mul (continuousOn_id.add (cw.mul (by fun_prop))))
  obtain ⟨r, ⟨r1, r2⟩, hr⟩ := intermediate_value_Icc (by norm_num : (1.12 : ℝ) ≤ 1.14) cf
    (show (1 : ℝ) ∈ Set.Icc (f 1.12) (f 1.14) by constructor <;> norm_num [f, w])
  have r0 : 0 < r := by linarith
  have w1 : 0.7036 ≤ w r := W_ge (r := r) (W := w r) rfl (by norm_num) r1 (by norm_num) (by norm_num)
  have w2 := W_lt r0 (show w r = _ from rfl)
  have i1 : 1 / r ^ 3 ≤ 0.7312 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num) r1 3; norm_num at this; linarith
  have i2 : 0.6749 ≤ 1 / r ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ r0.le r2 3; norm_num at this; linarith
  have w3 : w r ≤ 0.7122 := by
    show (r ^ 2 + r) / (r ^ 2 + r + 1) ≤ 0.7122
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have i3 : 1 / r ≤ 0.893 := by rw [div_le_iff₀ r0]; linarith
  have N0 : 0 < r ^ 2 + r + 1 := by positivity
  have B0 : 0 < w r + 1 / r ^ 3 := by positivity
  refine ⟨r, w r + 1 / r ^ 3, r ^ 2, w r, r ^ 2 + r + 1, by linarith, rfl, rfl, B0, ?_, ?_, by positivity, ?_, ?_, hr⟩
  · nlinarith
  · nlinarith
  · have e : w r * (r ^ 2 + r + 1) = r ^ 2 + r := by simp only [w]; field_simp
    have e2 : (r ^ 2 + r + 1) / ((w r + 1 / r ^ 3) * r * r ^ 2) = (r ^ 2 + r + 1) * (1 / r ^ 3) / (w r + 1 / r ^ 3) := by
      rw [div_eq_div_iff (by positivity) B0.ne']
      have : 1 / r ^ 3 * r ^ 3 = 1 := by field_simp
      linear_combination (-(r ^ 2 + r + 1) * (w r + 1 / r ^ 3)) * this
    rw [e2, ← add_div, pow_one, mul_one_div, div_eq_one_iff_eq N0.ne', div_eq_iff B0.ne']
    linear_combination -e
  · field_simp; ring

end SixNeighbours.Examples
