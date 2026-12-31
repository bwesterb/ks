import BlockedCandidates.SixRing
import Exchange.Examples

/-!
# Controls

* `three_weak`, `paired_weak`: the hypotheses with weaker numbers are theorems, so their form can be met.
* `three_not_trivial`, `paired_not_trivial`, `mark_not_trivial`: with smaller numbers they are false.
* `uncolourable_needed`: 12 bases of 29 different rays, every ray in at most two of them, that have a colouring, and no extra pair.
No list of 12 bases on 29 or 30 rays without a colouring is known, so it cannot be shown here that all hypotheses of the theorem can be met at the same time; with other numbers of rays and bases
they can (`HighMultiplicity.Examples.critical_met`, 31 rays; there one ray lies in three bases).
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates.Examples

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget (Flat numExtra)
open PatternRule (dir)
open TakeOver (share)
open TwoAverages (Cand)
open Mates (at')

/-! ### The numerical hypotheses -/

lemma dir_le (S : Set E) : dir.real S ≤ 1 := measureReal_le_one

theorem three_weak : ThreeWinners fun _ => 10 ^ 7 := fun φ ψ ψ' S => by
  have := dir_le {p | ∀ i, p ∈ Win i (φ i) (ψ i) ∨ (i ∈ S ∧ p ∈ Win i (φ i) (ψ' i))}
  linarith

lemma mark_le (s : ℝ) : dir.real (Mark s) ≤ 0.0245926 := by
  have f := frame_rot frame_ax
  have t := f.turn s
  have i0 : ⟪at' (ax 0) (ax 2) s, ax 0⟫_ℝ = Real.cos s := by
    unfold at'; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, f.nb, real_inner_comm, f.bc]; ring
  have i1 : ⟪at' (ax 0) (ax 2) (s + Real.pi / 2), ax 0⟫_ℝ = -Real.sin s := by
    unfold at'; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, f.nb, real_inner_comm, f.bc, Real.cos_add_pi_div_two]; ring
  by_cases h0 : Real.cos s = 0
  · -- the second ray of the other base is `± ax 0`
    have e : at' (ax 0) (ax 2) (s + Real.pi / 2) = (-Real.sin s) • ax 0 := by
      unfold at'; rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, h0]; module
    have : Mark s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun p hp => hp.2 (Or.inr (by
      have q : Real.sin s ^ 2 = 1 := by have := Real.sin_sq_add_cos_sq s; rw [h0] at this; linarith
      have := hp.1.1
      rw [e]; unfold Cand at this ⊢; rw [inner_smul_right, mul_pow, neg_sq, q, one_mul]; exact this))
    rw [this]; simp; norm_num
  by_cases h1 : Real.sin s = 0
  · have e : at' (ax 0) (ax 2) s = (Real.cos s) • ax 0 := by unfold at'; rw [h1]; module
    have : Mark s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun p hp => hp.2 (Or.inl (by
      have q : Real.cos s ^ 2 = 1 := by have := Real.sin_sq_add_cos_sq s; rw [h1] at this; linarith
      have := hp.1.1
      rw [e]; unfold Cand at this ⊢; rw [inner_smul_right, mul_pow, q, one_mul]; exact this))
    rw [this]; simp; norm_num
  have := SharedOnce.alone_le t f.nb f.ab (by rw [i0]; exact h0) (by rw [i1]; exact neg_ne_zero.2 h1)
  refine (le_of_eq ?_).trans this
  congr 1; ext p; simp only [Mark, Set.mem_ofPred_eq]; tauto

theorem paired_weak : PairedMarks 245926 := fun β _ s s' => by
  have a := mark_le s
  have b := mark_le s'
  unfold KK
  have : 0 ≤ dir.real (Mark s ∩ {p | Cand p (at' (ax 1) (ax 2) β)}) := measureReal_nonneg
  have : 0 ≤ dir.real (Mark s' ∩ {p | Cand p (at' (ax 1) (ax 2) (Real.pi / 2 - β))}) := measureReal_nonneg
  norm_num at a b ⊢
  linarith

lemma dir_pos {S U : Set E} (hU : IsOpen U) (hS : U ⊆ S) {p : E} (hp : p ∈ U) (h1 : ‖p‖ < 1) : 0 < dir.real S := by
  have v : 0 < volume (U ∩ Metric.ball (0 : E) 1) := (hU.inter Metric.isOpen_ball).measure_pos _ ⟨p, hp, by simpa using h1⟩
  have u : dir U ≠ 0 := by
    unfold dir TenBases.ballMeasure
    rw [Measure.smul_apply, Measure.restrict_apply hU.measurableSet, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) v.ne'
  exact lt_of_lt_of_le (ENNReal.toReal_pos u (measure_ne_top _ _)) (measureReal_mono hS)

lemma pt (a b c : ℝ) : ⟪(!₂[a, b, c] : E), ax 0⟫_ℝ = a ∧ ⟪(!₂[a, b, c] : E), ax 1⟫_ℝ = b ∧ ⟪(!₂[a, b, c] : E), ax 2⟫_ℝ = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ax, EuclideanSpace.inner_single_right]

lemma norm_pt (a b c : ℝ) : ‖(!₂[a, b, c] : E)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

/-- The mark is not empty at 45 degrees. -/
lemma mark_pos : 0 < dir.real (Mark (Real.pi / 4)) := by
  have r2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have c1 : Real.cos (Real.pi / 4 + Real.pi / 2) = -(√2 / 2) := by rw [Real.cos_add_pi_div_two, Real.sin_pi_div_four]
  have s1 : Real.sin (Real.pi / 4 + Real.pi / 2) = √2 / 2 := by rw [Real.sin_add_pi_div_two, Real.cos_pi_div_four]
  have n := norm_pt (1 / 2) (1 / 2) 0
  obtain ⟨i0, i1, i2⟩ := pt (1 / 2) (1 / 2) 0
  refine dir_pos (U := {p | (‖p‖ ^ 2 < 3 * ⟪p, ax 0⟫_ℝ ^ 2 ∧ ‖p‖ ^ 2 < 3 * ⟪p, ax 1⟫_ℝ ^ 2) ∧ (3 * ⟪p, at' (ax 0) (ax 2) (Real.pi / 4)⟫_ℝ ^ 2 < ‖p‖ ^ 2 ∧
    3 * ⟪p, at' (ax 0) (ax 2) (Real.pi / 4 + Real.pi / 2)⟫_ℝ ^ 2 < ‖p‖ ^ 2)}) ?_ ?_ (p := !₂[1 / 2, 1 / 2, 0]) ?_ ?_
  · refine IsOpen.and (IsOpen.and (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_)) (IsOpen.and (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_)) <;> fun_prop
  · rintro p ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by unfold Cand; exact h1, by unfold Cand; exact h2⟩, by rintro (h | h) <;> unfold Cand at h <;> linarith⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [n, i0]; norm_num
    · rw [n, i1]; norm_num
    · unfold at'; rw [n, inner_add_right, inner_smul_right, inner_smul_right, i0, i2, Real.cos_pi_div_four, mul_zero, add_zero, mul_pow, r2]; norm_num
    · unfold at'; rw [n, inner_add_right, inner_smul_right, inner_smul_right, i0, i2, c1, mul_zero, add_zero, mul_pow, neg_sq, r2]; norm_num
  · nlinarith [norm_nonneg (!₂[1 / 2, 1 / 2, 0] : E)]

/-- **`MarkTurn` is not trivially true**: the bound `122963` cannot be replaced by `0`. -/
theorem mark_not_trivial : ¬∀ s : ℝ, 10 ^ 7 / 2 * dir.real (Mark s) ≤ 0 - 40000 * (Real.cos (2 * s) ^ 2 + (Real.cos (2 * s) ^ 2) ^ 2 / 3) := fun h => by
  have := h (Real.pi / 4)
  rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at this
  norm_num at this
  linarith [mark_pos]

/-- **`PairedMarks` is not trivially true.** -/
theorem paired_not_trivial : ¬PairedMarks 0 := fun h => by
  have pi0 := Real.pi_pos
  have := h (Real.pi / 2) ⟨by positivity, le_rfl⟩ (Real.pi / 4) 0
  have e0 : Mark 0 = ∅ := Set.eq_empty_iff_forall_notMem.2 fun p hp => hp.2 (Or.inl (by
    have : at' (ax 0) (ax 2) 0 = ax 0 := by unfold at'; simp
    rw [this]; exact hp.1.1))
  have e1 : Mark (Real.pi / 4) ∩ {p | Cand p (at' (ax 1) (ax 2) (Real.pi / 2))} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun p hp => by
    have a : at' (ax 1) (ax 2) (Real.pi / 2) = ax 2 := by unfold at'; simp
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hp
    simp only [Set.mem_ofPred_eq] at h3
    rw [a] at h3
    have s := SharedWinner.norm_sq' frame_ax p
    unfold Cand at h1 h2 h3
    linarith
  unfold KK at this
  rw [e0, e1] at this
  simp at this
  linarith [mark_pos]

/-- **`ThreeWinners` is not trivially true**: at 45 degrees the three targets win together near the diagonal. -/
theorem three_not_trivial : ¬ThreeWinners fun _ => 0 := fun h => by
  have := h (fun _ => Real.pi / 4) (fun _ => 0) (fun _ => 0) ∅
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have ns : ∀ (p v : E), ‖v‖ = 1 → share p v = ⟪p, v⟫_ℝ ^ 2 := fun p v hv => by unfold share; rw [hv]; simp
  let U : Set E := {p | ∀ i : Fin 3, ⟪p, ax i⟫_ℝ ^ 2 < (⟪p, ax (i + 1)⟫_ℝ * (√2 / 2) + ⟪p, ax (i + 2)⟫_ℝ * (√2 / 2)) ^ 2 ∧
    (⟪p, ax (i + 1)⟫_ℝ * (√2 / 2) - ⟪p, ax (i + 2)⟫_ℝ * (√2 / 2)) ^ 2 < (⟪p, ax (i + 1)⟫_ℝ * (√2 / 2) + ⟪p, ax (i + 2)⟫_ℝ * (√2 / 2)) ^ 2}
  have pos : 0 < dir.real {p | ∀ i, p ∈ Win i (Real.pi / 4) 0 ∨ (i ∈ (∅ : Finset (Fin 3)) ∧ p ∈ Win i (Real.pi / 4) 0)} := by
    refine dir_pos (U := U) ?_ ?_ (p := !₂[1 / 2, 1 / 2, 1 / 2]) ?_ ?_
    · have : U = ⋂ i : Fin 3, {p | ⟪p, ax i⟫_ℝ ^ 2 < (⟪p, ax (i + 1)⟫_ℝ * (√2 / 2) + ⟪p, ax (i + 2)⟫_ℝ * (√2 / 2)) ^ 2} ∩
          {p | (⟪p, ax (i + 1)⟫_ℝ * (√2 / 2) - ⟪p, ax (i + 2)⟫_ℝ * (√2 / 2)) ^ 2 < (⟪p, ax (i + 1)⟫_ℝ * (√2 / 2) + ⟪p, ax (i + 2)⟫_ℝ * (√2 / 2)) ^ 2} := by
        ext p; simp [U]
      rw [this]
      exact isOpen_iInter_of_finite fun i => (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
    · intro p hp i
      left
      obtain ⟨h1, h2⟩ := hp i
      have fr : Polygon.Frame (ax i) (ax (i + 1)) (ax (i + 2)) := by
        fin_cases i
        · exact frame_ax
        · exact frame_swap (frame_rot frame_ax)
        · exact frame_rot (frame_swap frame_ax)
      have t := fr.turn (Real.pi / 4)
      have z0 : at' (ax i) (target i (Real.pi / 4 + Real.pi / 2)) 0 = ax i := by unfold at'; simp
      have z1 : at' (ax i) (target i (Real.pi / 4 + Real.pi / 2)) (0 + Real.pi / 2) = target i (Real.pi / 4 + Real.pi / 2) := by unfold at'; simp
      have y0 : ⟪p, target i (Real.pi / 4)⟫_ℝ = ⟪p, ax (i + 1)⟫_ℝ * (√2 / 2) + ⟪p, ax (i + 2)⟫_ℝ * (√2 / 2) := by
        unfold target at'; rw [inner_add_right, inner_smul_right, inner_smul_right, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
      have y1 : ⟪p, target i (Real.pi / 4 + Real.pi / 2)⟫_ℝ = -(⟪p, ax (i + 1)⟫_ℝ * (√2 / 2) - ⟪p, ax (i + 2)⟫_ℝ * (√2 / 2)) := by
        unfold target at'; rw [inner_add_right, inner_smul_right, inner_smul_right, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
      refine ⟨?_, ?_⟩
      · rw [z0, ns _ _ fr.na, ns _ (target i (Real.pi / 4)) t.nb, y0]; exact h1
      · rw [z1, ns _ (target i (Real.pi / 4 + Real.pi / 2)) t.nc, ns _ (target i (Real.pi / 4)) t.nb, y0, y1, neg_sq]; exact h2
    · have i := pt (1 / 2) (1 / 2) (1 / 2)
      have all : ∀ i, ⟪(!₂[1 / 2, 1 / 2, 1 / 2] : E), ax i⟫_ℝ = 1 / 2 := fun j => by fin_cases j; exacts [i.1, i.2.1, i.2.2]
      intro i
      rw [all, all, all]
      constructor <;> nlinarith
    · have n := norm_pt (1 / 2) (1 / 2) (1 / 2)
      nlinarith [norm_nonneg (!₂[1 / 2, 1 / 2, 1 / 2] : E)]
  simp only at this
  linarith

/-! ### A list with a colouring -/

open Exchange.Examples (vec dot inner_vec)

def rays : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 1), (0, 1, 0), (1, 0, 0), (3, -4, 0), (4, 3, 0), (3, 0, -4), (4, 0, 3), (0, 3, -4), (0, 4, 3), (15, -16, -12), (20, 12, 9), (15, -12, 16), (20, 9, -12), (12, 9, -20),
   (16, 12, 15), (12, -20, 9), (16, 15, 12), (1, -2, -2), (2, -1, 2), (2, 2, -1), (1, -2, 2), (2, -1, -2), (2, 2, 1), (1, 2, -2), (2, -2, -1), (2, 1, 2), (1, 2, 2), (2, -2, 1), (2, 1, -2)]
def r (i : Fin 29) : ℤ × ℤ × ℤ := rays.getD i.1 (0, 0, 0)

def tris : List (Fin 29 × Fin 29 × Fin 29) :=
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (7, 8, 2), (7, 9, 10), (8, 11, 12), (3, 13, 14), (5, 15, 16), (17, 18, 19), (20, 21, 22), (23, 24, 25), (26, 27, 28)]
def st (t : Fin 29 × Fin 29 × Fin 29) : Finset (Fin 29) := {t.1, t.2.1, t.2.2}
def bs : Finset (Finset (Fin 29)) := (tris.map st).toFinset

/-- Joined: in a common base. -/
def gb : SimpleGraph (Fin 29) where
  Adj i j := i ≠ j ∧ ∃ t ∈ bs, i ∈ t ∧ j ∈ t
  symm := ⟨fun _ _ h => ⟨h.1.symm, by obtain ⟨t, h1, h2, h3⟩ := h.2; exact ⟨t, h1, h3, h2⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma mem_bs {t : Finset (Fin 29)} : t ∈ bs ↔ ∃ q ∈ tris, st q = t := by simp [bs]
lemma tris_orth : ∀ q ∈ tris, dot (r q.1) (r q.2.1) = 0 ∧ dot (r q.1) (r q.2.2) = 0 ∧ dot (r q.2.1) (r q.2.2) = 0 ∧ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 := by
  have h : (tris.all fun q => dot (r q.1) (r q.2.1) == 0 && dot (r q.1) (r q.2.2) == 0 && dot (r q.2.1) (r q.2.2) == 0 && q.1 != q.2.1 && q.1 != q.2.2 && q.2.1 != q.2.2) = true := by
    decide +kernel
  intro q hq
  have := List.all_eq_true.1 h q hq
  simpa only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] using this
lemma dot_comm (a b : ℤ × ℤ × ℤ) : dot a b = dot b a := by unfold dot; ring
lemma bs_orth : ∀ t ∈ bs, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → dot (r i) (r j) = 0 := by
  intro t ht i hi j hj n
  obtain ⟨q, hq, rfl⟩ := mem_bs.1 ht
  obtain ⟨h1, h2, h3, -⟩ := tris_orth q hq
  simp only [st, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> first | exact absurd rfl n | assumption | rwa [dot_comm]
lemma bs_three : ∀ t ∈ bs, t.card = 3 := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := mem_bs.1 ht
  obtain ⟨-, -, -, h1, h2, h3⟩ := tris_orth q hq
  exact Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩
set_option maxRecDepth 100000 in
lemma r_ne : ∀ i j : Fin 29, (i = j → dot (r i) (r i) ≠ 0) ∧ (i ≠ j → dot (r i) (r i) * dot (r j) (r j) ≠ dot (r i) (r j) * dot (r i) (r j)) := by decide +kernel
lemma st_nodup : (tris.map st).Nodup := by decide +kernel
lemma tris_two : ∀ i : Fin 29, (tris.filter fun q => decide (i = q.1 ∨ i = q.2.1 ∨ i = q.2.2)).length ≤ 2 := by decide +kernel
lemma bs_two (i : Fin 29) : (through bs i).card ≤ 2 := by
  have sub : through bs i ⊆ ((tris.filter fun q => decide (i = q.1 ∨ i = q.2.1 ∨ i = q.2.2)).map st).toFinset := fun t ht => by
    obtain ⟨h1, h2⟩ := FlatBudget.mem_through.1 ht
    obtain ⟨q, hq, rfl⟩ := mem_bs.1 h1
    simp only [st, Finset.mem_insert, Finset.mem_singleton] at h2
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, by simpa using h2⟩, rfl⟩)
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (by rw [List.length_map]; exact tris_two i))
lemma tris_all : ∀ i : Fin 29, ∃ q ∈ tris, i = q.1 ∨ i = q.2.1 ∨ i = q.2.2 := by decide +kernel
lemma bs_card : bs.card = 12 ∧ bs.biUnion id = Finset.univ := by
  refine ⟨(List.toFinset_card_of_nodup st_nodup).trans rfl, Finset.eq_univ_of_forall fun i => ?_⟩
  obtain ⟨q, hq, h⟩ := tris_all i
  exact Finset.mem_biUnion.2 ⟨st q, mem_bs.2 ⟨q, hq, rfl⟩, by simpa [st] using h⟩

/-- A colouring. -/
def col : List (Fin 29) := [0, 7, 11, 13, 5, 17, 20, 23, 26]
lemma col_ok : ∀ q ∈ tris, (q.1 ∈ col ∧ q.2.1 ∉ col ∧ q.2.2 ∉ col) ∨ (q.1 ∉ col ∧ q.2.1 ∈ col ∧ q.2.2 ∉ col) ∨ (q.1 ∉ col ∧ q.2.1 ∉ col ∧ q.2.2 ∈ col) := by
  have h : (tris.all fun q => (col.contains q.1 && !col.contains q.2.1 && !col.contains q.2.2) || (!col.contains q.1 && col.contains q.2.1 && !col.contains q.2.2) ||
    (!col.contains q.1 && !col.contains q.2.1 && col.contains q.2.2)) = true := by decide +kernel
  intro q hq
  have := List.all_eq_true.1 h q hq
  simpa only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not, and_assoc, or_assoc] using this

/-- **Without "no colouring" the count is false**: 12 bases of 29 different rays, every ray in at most two of them, and no extra pair. -/
theorem uncolourable_needed : ∃ (x : Fin 29 → E) (G : SimpleGraph (Fin 29)) (T : Finset (Finset (Fin 29))), IsEmbedding G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ Flat T ∧
    T.card = 12 ∧ (T.biUnion id).card = 29 ∧ ¬GraphUncolourable G T ∧ ¬(25 ≤ numExtra G T ∨ (numExtra G T = 24 ∧ FiveRing T)) := by
  have cl : ∀ t ∈ bs, gb.IsNClique 3 t := fun t ht => ⟨fun i hi j hj n => ⟨n, t, ht, hi, hj⟩, bs_three t ht⟩
  refine ⟨fun i => vec (r i), gb, bs, ⟨fun i h => ?_, fun i j hij c h => ?_, fun i j h => ?_⟩, cl, fun i => ?_, bs_card.1, by rw [bs_card.2]; rfl, fun unc => ?_, ?_⟩
  · have e := inner_vec (r i) (r i)
    rw [h, inner_zero_left] at e
    exact (r_ne i i).1 rfl (by exact_mod_cast e.symm)
  · have e : ⟪vec (r i), vec (r i)⟫_ℝ * ⟪vec (r j), vec (r j)⟫_ℝ = ⟪vec (r i), vec (r j)⟫_ℝ * ⟪vec (r i), vec (r j)⟫_ℝ := by
      rw [h]; simp only [real_inner_smul_left, real_inner_smul_right]; ring
    rw [inner_vec, inner_vec, inner_vec] at e
    exact (r_ne i j).2 hij (by exact_mod_cast e)
  · obtain ⟨n, t, ht, hi, hj⟩ := h
    rw [inner_vec, bs_orth t ht i hi j hj n]; simp
  · exact bs_two i
  · obtain ⟨t, ht, h⟩ := unc {i | i ∈ col} fun i hi j hj h => by
      obtain ⟨n, t, ht, ti, tj⟩ := h
      obtain ⟨q, hq, rfl⟩ := mem_bs.1 ht
      have c := col_ok q hq
      simp only [st, Finset.mem_insert, Finset.mem_singleton] at ti tj
      change i ∈ col at hi
      change j ∈ col at hj
      rcases ti with rfl | rfl | rfl <;> rcases tj with rfl | rfl | rfl <;> first | exact n rfl | tauto
    obtain ⟨q, hq, rfl⟩ := mem_bs.1 ht
    rcases col_ok q hq with c | c | c
    exacts [h _ (by simp [st]) c.1, h _ (by simp [st]) c.2.1, h _ (by simp [st]) c.2.2]
  · have e : numExtra gb bs = 0 := by
      unfold numExtra
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro q hq
      induction q with | _ i j =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hq
      obtain ⟨⟨-, t, ht, hi, hj⟩, no⟩ := hq.1
      exact no t ht hi hj
    rw [e]; norm_num

end BlockedCandidates.Examples
