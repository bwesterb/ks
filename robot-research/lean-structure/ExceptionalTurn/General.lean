import ExceptionalTurn.Count

/-!
# Beyond the text

* `other_ge_psi`, `other_sharp`: for `1/3 < y < 1` the bound `F(y)` is not the best one; the best one is `ψ(y)`.
* `rule_mod`: every function of the modulus gives a rule for (4), as `(1 - 2s)₊` in the text.
* `JK_four`: `J = (35 ∑ R⁴ - 63)/8` and `D = 21/4` for the degree 4.
-/

open scoped ENNReal
open Matrix Classical

namespace ExceptionalTurn

open Turns

variable {R : Mat}

/-- The bound of part 2 read from the other side: `Y' ≥ ψ(Y)` for two active entries. -/
theorem other_ge_psi (hR : Orth R) {i j k l : Fin 3} (hA : Active R i j) (hB : Active R k l) (hne : (k, l) ≠ (i, j)) :
    max (F (Y R i j).toReal) (psi (Y R i j).toReal) ≤ (Y R k l).toReal := by
  refine max_le (active_pair hR hA hB hne) ?_
  have h := active_pair hR hB hA hne.symm
  have := psi_anti (F_nonneg hB.y_pos.le) h hA.y_lt.le
  rwa [psi_F hB.y_pos.le hB.y_lt.le] at this

/-- For `1/3 < y < 1`: `ψ(y) > F(y)`. -/
theorem F_lt_psi {y : ℝ} (h0 : 1 / 3 < y) (h1 : y < 1) : F y < psi y := by
  have y0 : 0 ≤ y := by linarith
  have e := F_psi y0 h1.le
  -- `F(F(y)) > y`
  have k : y < F (F y) := by
    have h2 : 0 < 1 + y := by linarith
    have h3 : 0 < 2 - y + y ^ 2 := by nlinarith
    have q : F (F y) = y ^ 2 * (3 - y) ^ 2 / ((1 + y) * (2 - y + y ^ 2)) := by
      have w1 : 1 - F y = y * (3 - y) / (1 + y) := by unfold F; field_simp; ring
      have w2 : 1 + F y = (2 - y + y ^ 2) / (1 + y) := by unfold F; field_simp; ring
      rw [F, w1, w2]; field_simp
    rw [q, lt_div_iff₀ (mul_pos h2 h3)]
    have : 0 < y * (2 * ((3 * y - 1) * (1 - y))) := by
      have := mul_pos (by linarith : 0 < 3 * y - 1) (by linarith : 0 < 1 - y); positivity
    linarith
  by_contra h
  rcases (not_lt.1 h).eq_or_lt with h | h
  · rw [← h, e] at k; exact lt_irrefl _ k
  · have := F_lt (psi_mem y0 h1.le).1 h (F_le_one y0 h1.le)
    rw [e] at this; linarith

/-- … and `ψ(y)` is attained. -/
theorem other_sharp {y : ℝ} (h0 : 1 / 3 ≤ y) (h1 : y < 1) : ∃ R : Mat, Orth R ∧ (∀ i j, R i j ≠ 0) ∧
    Y R 1 1 = ENNReal.ofReal y ∧ Y R 0 0 = ENNReal.ofReal (psi y) := by
  obtain ⟨a, b⟩ := psi_mem (by linarith) h1.le
  have e := F_psi (by linarith : 0 ≤ y) h1.le
  have p : 0 < psi y := by
    rcases a.eq_or_lt with h | h
    · rw [← h] at e; unfold F at e; norm_num at e; linarith
    · exact h
  have q : psi y ≤ 1 / 3 := by have := psi_anti (by norm_num) h0 h1.le; rwa [psi_third] at this
  obtain ⟨R, hR, ne, e0, e1, -⟩ := partTwoSharp (psi y) p q
  exact ⟨R, hR, ne, by rw [e1, e], e0⟩

/-- The weight `f(s)` on the active entries. -/
noncomputable def modW (f : ℝ → ℝ) (R : Mat) (i j : Fin 3) : ℝ := if Active R i j then f |R i j| else 0

theorem rule_mod {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ f s) : Rule (modW f) where
  nonneg _ _ i j := by unfold modW; split_ifs; exacts [hf _, le_rfl]
  supp _ _ i j h := by by_contra h'; exact h (ite_eq_right h')
  sign R _ α β hα hβ i j := by
    have h : ∀ k l, |sgn α β R k l| = |R k l| := abs_sgn hα hβ
    change modW f (sgn α β R) i j = _
    unfold modW; simp only [active_congr h, h]
  perm R _ e f i j := by unfold modW; simp only [active_perm]; rfl
  transpose R _ i j := by unfold modW; simp only [active_transpose]; rfl

/-- The example of the text after (4). -/
theorem rule_example : Rule (modW fun s => max 0 (1 - 2 * s)) := rule_mod fun _ => le_max_left _ _

/-- The degree 4. -/
theorem JK_four (hR : Orth R) : JK (ker {2} fun _ => 1) R = TurnsHarmonic.JJ R := by
  have r0 := row_sq hR 0 0
  have r1 := row_sq hR 1 0
  have r2 := row_sq hR 2 0
  simp only [zero_add] at r0 r1 r2
  unfold JK ker TurnsHarmonic.JJ TurnsHarmonic.quart
  simp only [Finset.sum_singleton, one_mul, leg_two, Fin.sum_univ_three]
  linear_combination (-(30 : ℝ) / 8) * (r0 + r1 + r2)

theorem D_four : JK (ker {2} fun _ => 1) 1 = 21 / 4 := by
  unfold JK ker
  simp [leg_two, Fin.sum_univ_three]
  norm_num

end ExceptionalTurn
