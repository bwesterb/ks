import TwentyFiveExtra.Main

/-!
# Controls

* `ring_met`: a ring of five different rays for which the event of section 4 has positive probability.
* `closing_needed`: without the last right angle (from the fifth ray to the first) the bound is false: `a, b, a, b, a` has probability above `0.089`.
* `five_needed`: with four rays in the ring in place of five the bound is false.
* `check_can_fail`: at `E = 24` the check does not exclude the row `(4, 0)` of line 1.
* That `System` and all hypotheses of `twenty_five` can be met together is not shown: no uncolourable list of twelve bases on 29 rays is known (056t would be about nothing
  if there is none); see `BlockedCandidates.Examples.uncolourable_needed` for the need of `GraphUncolourable`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace TwentyFiveExtra.Examples

open TriangleRules (E)
open PatternRule (dir)
open BlockedCandidates (ax)
open BlockedCandidates.Examples (dir_pos)

/-- The five rays. -/
noncomputable def ring : Fin 5 → E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[1, 0, 1], !₂[1, 1, -1], !₂[0, 1, 1]]

lemma ip (a b c a' b' c' : ℝ) : ⟪(!₂[a, b, c] : E), !₂[a', b', c']⟫_ℝ = a * a' + b * b' + c * c' := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma ns (a b c : ℝ) : ‖(!₂[a, b, c] : E)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

lemma nz {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0) : (!₂[a, b, c] : E) ≠ 0 := by
  intro h0; rw [← ns, h0] at h; simp at h

theorem ring_met : (∀ i, ring i ≠ 0) ∧ (∀ i, ⟪ring i, ring (i + 1)⟫_ℝ = 0) ∧ 0 < dir.real {p | ∀ i, ‖p‖ ^ 2 * ‖ring i‖ ^ 2 < 3 * ⟪p, ring i⟫_ℝ ^ 2} := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · fin_cases i <;> exact nz (by norm_num)
  · fin_cases i <;> refine (ip _ _ _ _ _ _).trans ?_ <;> norm_num
  · refine dir_pos (U := {p | ∀ i, ‖p‖ ^ 2 * ‖ring i‖ ^ 2 < 3 * ⟪p, ring i⟫_ℝ ^ 2}) ?_ (le_refl _) (p := !₂[0.1, 0.1, 0.03]) ?_ ?_
    · rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop)
    · intro i
      fin_cases i <;> simp only [ring, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> rw [ns, ns, ip] <;> norm_num
    · refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
      rw [ns]; norm_num

/-- Two orthogonal rays, again and again. -/
lemma two_rays (S : Set E) (h : {p : E | TwoAverages.Cand p (ax 0) ∧ TwoAverages.Cand p (ax 1)} ⊆ S) : 0.00805 < dir.real S := by
  have a := TwoAverages.pair_h0 BlockedCandidates.frame_ax 0
  rw [show Mates.at' (ax 1) (ax 2) 0 = ax 1 by simp [Mates.at']] at a
  have b := abs_le.1 TwoAverages.h0_num
  have c := measureReal_mono (μ := dir) h
  rw [a] at c
  norm_num at b ⊢; linarith [b.1]

lemma unit_ax (i : Fin 3) : ‖ax i‖ = 1 := by simp [ax]
lemma orth_ax : ⟪ax 0, ax 1⟫_ℝ = 0 := BlockedCandidates.frame_ax.ab

theorem closing_needed : ∃ x : Fin 5 → E, (∀ i, x i ≠ 0) ∧ (∀ i, i ≠ 4 → ⟪x i, x (i + 1)⟫_ℝ = 0) ∧ 0.00805 < dir.real {p | ∀ i, ‖p‖ ^ 2 * ‖x i‖ ^ 2 < 3 * ⟪p, x i⟫_ℝ ^ 2} := by
  have n : ∀ i, ax i ≠ 0 := fun i h => by have := unit_ax i; rw [h] at this; simp at this
  have o := orth_ax
  have o' : ⟪ax 1, ax 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
  refine ⟨![ax 0, ax 1, ax 0, ax 1, ax 0], fun i => ?_, fun i hi => ?_, two_rays _ fun p hp i => ?_⟩
  · fin_cases i <;> exact n _
  · fin_cases i <;> first | exact o | exact o' | exact absurd rfl hi
  · obtain ⟨h0, h1⟩ := hp
    have h0 : ‖p‖ ^ 2 * ‖ax 0‖ ^ 2 < 3 * ⟪p, ax 0⟫_ℝ ^ 2 := by rw [unit_ax, one_pow, mul_one]; exact h0
    have h1 : ‖p‖ ^ 2 * ‖ax 1‖ ^ 2 < 3 * ⟪p, ax 1⟫_ℝ ^ 2 := by rw [unit_ax, one_pow, mul_one]; exact h1
    fin_cases i <;> first | exact h0 | exact h1

theorem five_needed : ∃ x : Fin 4 → E, (∀ i, x i ≠ 0) ∧ (∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) ∧ 0.00805 < dir.real {p | ∀ i, ‖p‖ ^ 2 * ‖x i‖ ^ 2 < 3 * ⟪p, x i⟫_ℝ ^ 2} := by
  have n : ∀ i, ax i ≠ 0 := fun i h => by have := unit_ax i; rw [h] at this; simp at this
  have o := orth_ax
  have o' : ⟪ax 1, ax 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
  refine ⟨![ax 0, ax 1, ax 0, ax 1], fun i => ?_, fun i => ?_, two_rays _ fun p hp i => ?_⟩
  · fin_cases i <;> exact n _
  · fin_cases i <;> first | exact o | exact o'
  · obtain ⟨h0, h1⟩ := hp
    have h0 : ‖p‖ ^ 2 * ‖ax 0‖ ^ 2 < 3 * ⟪p, ax 0⟫_ℝ ^ 2 := by rw [unit_ax, one_pow, mul_one]; exact h0
    have h1 : ‖p‖ ^ 2 * ‖ax 1‖ ^ 2 < 3 * ⟪p, ax 1⟫_ℝ ^ 2 := by rw [unit_ax, one_pow, mul_one]; exact h1
    fin_cases i <;> first | exact h0 | exact h1

open ElevenThrough28 in
theorem check_can_fail : BlockedCandidates.chkS (fun M H => (rows1.erase (4, 0)).contains (M, H)) BlockedCandidates.full 29 24 (dec 7 (gr lv7 0)) = false := by decide +kernel

end TwentyFiveExtra.Examples
