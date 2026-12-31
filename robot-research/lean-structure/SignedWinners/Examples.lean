import SignedWinners.Main
import ThreeForced.Examples

/-!
# Controls

* `three_ok`: the hypotheses of `ThreeWinners` and `SignRule` can be met, and the event is not empty: three rays at pairwise `cos = 1/2`, each winning a base at `(1, 1, 1)`.
* `sign_needed`: without the condition on the sign two rays at a right angle can both win at a direction where the product of the projections is negative: the event of (1)
  is really smaller than "both win".
* `third_sharp`: the sign rule is false if one of the three `|cos|` is exactly 1/3: a direction with all three projections `≥ 1/√3` and a projection 0 on an axis.
* `rows`: the two rows of the table; 7 instead of 8 missing contacts (or 4 instead of 6) would not suffice.
* No Kochen-Specker system with exactly eleven bases is known, so no example can show that the hypotheses of `NoCubicBase` can be met.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open Polygon (Frame)
open ThreeForced (vec inner_vec norm_vec norm_sq_vec frame_vec)

namespace SignedWinners

/-- The hypotheses of `ThreeWinners` hold for three rays with one base each that all win at `(1, 1, 1)`. -/
theorem three_ok : ∃ (x : Fin 3 → E) (B : Fin 3 → Unit → E × E) (p : E), (∀ i, ‖x i‖ = 1) ∧ (∀ i, ⟪x i, (![vec 1 0 0, vec 0 1 0, vec 0 0 1] : Fin 3 → E) i⟫_ℝ = 0) ∧
    (∀ i j, i ≠ j → 1 / 3 < |⟪x i, x j⟫_ℝ|) ∧ (∀ i, Bases (x i) (B i)) ∧ ∀ i, p ∈ Wins (x i) (B i) := by
  have h : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  set r := √(1 / 2 : ℝ)
  refine ⟨![vec 0 r r, vec r 0 r, vec r r 0], ![fun _ => (vec r (1 / 2) (-1 / 2), vec (-r) (1 / 2) (-1 / 2)), fun _ => (vec (1 / 2) r (-1 / 2), vec (1 / 2) (-r) (-1 / 2)),
    fun _ => (vec (1 / 2) (-1 / 2) r, vec (1 / 2) (-1 / 2) (-r))], vec 1 1 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> exact norm_vec (by linarith)
  · intro i; fin_cases i <;> simp [inner_vec]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (refine lt_of_lt_of_le ?_ (le_abs_self _); simp [inner_vec]; nlinarith)
  · have F0 : Frame (vec 0 r r) (vec r (1 / 2) (-1 / 2)) (vec (-r) (1 / 2) (-1 / 2)) := by
      refine ⟨norm_vec ?_, norm_vec ?_, norm_vec ?_, ?_, ?_, ?_⟩ <;> try rw [inner_vec]
      all_goals nlinarith
    have F1 : Frame (vec r 0 r) (vec (1 / 2) r (-1 / 2)) (vec (1 / 2) (-r) (-1 / 2)) := by
      refine ⟨norm_vec ?_, norm_vec ?_, norm_vec ?_, ?_, ?_, ?_⟩ <;> try rw [inner_vec]
      all_goals nlinarith
    have F2 : Frame (vec r r 0) (vec (1 / 2) (-1 / 2) r) (vec (1 / 2) (-1 / 2) (-r)) := by
      refine ⟨norm_vec ?_, norm_vec ?_, norm_vec ?_, ?_, ?_, ?_⟩ <;> try rw [inner_vec]
      all_goals nlinarith
    intro i k
    fin_cases i
    exacts [F0, F1, F2]
  · intro i
    fin_cases i <;> refine ⟨(), ?_, ?_⟩ <;> simp [inner_vec] <;> nlinarith

/-- Two rays at a right angle that both win a base at a direction where their projections have different signs. -/
theorem sign_needed : ∃ x e b c m n p : E, Frame e b c ∧ Frame x m n ∧ ⟪x, e⟫_ℝ = 0 ∧ p ∈ Wins x (fun _ : Unit => (m, n)) ∧ p ∈ Wins e (fun _ : Unit => (b, c)) ∧
    ⟪p, x⟫_ℝ * ⟪p, e⟫_ℝ < 0 := by
  have h : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  set r := √(1 / 2 : ℝ)
  refine ⟨vec 1 0 0, vec 0 1 0, vec r 0 r, vec r 0 (-r), vec 0 r r, vec 0 r (-r), vec 1 (-1) 0, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨(), ?_, ?_⟩,
    ⟨(), ?_, ?_⟩, ?_⟩
  all_goals first
    | exact norm_vec (by linarith)
    | (simp only [inner_vec]; nlinarith)

/-- **1/3 is sharp**: three unit vectors, each at a right angle to one axis, two of the `|cos|` more than 1/3 and the third exactly 1/3, all with projection at least `1/√3` at a
direction that is at a right angle to an axis, so no sign `σ 0` works there. -/
theorem third_sharp : ∃ (x : Fin 3 → E) (p : E), p ≠ 0 ∧ (∀ i, ‖x i‖ = 1) ∧ (∀ i, ⟪x i, (![vec 1 0 0, vec 0 1 0, vec 0 0 1] : Fin 3 → E) i⟫_ℝ = 0) ∧
    1 / 3 < |⟪x 0, x 1⟫_ℝ| ∧ 1 / 3 < |⟪x 0, x 2⟫_ℝ| ∧ |⟪x 1, x 2⟫_ℝ| = 1 / 3 ∧ (∀ i, ‖p‖ ^ 2 ≤ 3 * ⟪p, x i⟫_ℝ ^ 2) ∧ ⟪p, vec 1 0 0⟫_ℝ = 0 := by
  have h : √(1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √(1 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have k : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have k0 : 0 < √(2 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have l : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have q0 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  set r := √(1 / 3 : ℝ)
  set s := √(2 / 3 : ℝ)
  set q := √(1 / 2 : ℝ)
  refine ⟨![vec 0 q q, vec r 0 s, vec r s 0], vec 0 1 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h'
    have := norm_sq_vec 0 1 1
    rw [h', norm_zero] at this; norm_num at this
  · intro i; fin_cases i <;> exact norm_vec (by linarith)
  · intro i; fin_cases i <;> simp [inner_vec]
  · refine lt_of_lt_of_le ?_ (le_abs_self _); simp only [Matrix.cons_val_one, Matrix.cons_val_zero, inner_vec]; nlinarith [mul_pos q0 k0]
  · refine lt_of_lt_of_le ?_ (le_abs_self _); simp only [Matrix.cons_val, Matrix.cons_val_zero, inner_vec]; nlinarith [mul_pos q0 k0]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, inner_vec]
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · intro i; fin_cases i <;> simp [inner_vec, norm_sq_vec] <;> nlinarith
  · simp [inner_vec]

/-- The rows `h = 0` and `h = 1` of section 3: with 8, 6 missing contacts a contradiction; with 7, 4 none.  The old bound 540000 of 055d would not do at `h = 0`. -/
theorem rows : (466572 : ℝ) < 73990 * 8 - 98150 ∧ (466572 + 39710 : ℝ) < 73990 * 6 + 204690 ∧ (73990 * 7 - 98150 : ℝ) < 466572 ∧ (73990 * 4 + 204690 : ℝ) < 466572 + 39710 ∧
    (73990 * 8 - 98150 : ℝ) < 540000 := by norm_num

end SignedWinners
