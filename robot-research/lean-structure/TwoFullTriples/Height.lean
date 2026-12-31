import OneFullTriple.Turns
import OneFullTriple.Numbers

/-!
# Section 5: the height bound, for paths of any length

`P` is any real inner product space; slopes, `Conflict`, `Step`, `overlap`, `p` and `bound` are those of `OneFullTriple` (math-model 056ah).
-/

open scoped InnerProductSpace
open Real InnerProductGeometry OneFullTriple

namespace TwoFullTriples

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {r u w a b : P}

/-- **`n` projection steps from `r` to `u`**: each slope is the orthogonal projection of the one before onto its own line, and not zero. -/
inductive Projects (r : P) : ℕ → P → Prop
  | nil : Projects r 0 r
  | snoc {n : ℕ} {u w : P} : Projects r n u → Step u w → w ≠ 0 → Projects r (n + 1) w

theorem Projects.ne_zero {n : ℕ} (r0 : r ≠ 0) (h : Projects r n u) : u ≠ 0 := by
  cases h with
  | nil => exact r0
  | snoc _ _ h => exact h

/-- The turns of a path: angles below a right angle, whose cosines have product `|u|/|r|`, and whose sum is at least the angle between the ends. -/
theorem Projects.turns {n : ℕ} (r0 : r ≠ 0) (h : Projects r n u) : ∃ l : List ℝ, l.length = n ∧ (∀ θ ∈ l, 0 ≤ θ ∧ θ < π / 2) ∧
    (l.map cos).prod = ‖u‖ / ‖r‖ ∧ angle r u ≤ l.sum := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, by simp [r0], by simp [angle_self r0]⟩
  | @snoc n u w h s w0 ih =>
    obtain ⟨l, h1, h2, h3, h4⟩ := ih
    have u0 := norm_pos_iff.2 (h.ne_zero r0)
    refine ⟨angle u w :: l, by simp [h1], fun θ hθ => ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hθ with rfl | hθ
      · exact ⟨angle_nonneg _ _, s.angle_lt w0⟩
      · exact h2 θ hθ
    · have := norm_pos_iff.2 r0
      rw [List.map_cons, List.prod_cons, h3, s.cos_angle w0]
      field_simp
    · rw [List.sum_cons]
      linarith [angle_le_angle_add_angle r u w]

/-- **The height bound.**  If `m` projection steps lead from `r` to `a`, and `n` steps from `r` to `b`, and the slopes `a`, `b` are in conflict, then
`m + n ≥ 2` and the squared overlap of `r` with the prescribed ray is at most `c_t`, `t = m + n`.  The two paths may have common steps (these are
counted twice), repeated slopes, or length zero. -/
theorem height_le {m n : ℕ} (r0 : r ≠ 0) (ha : Projects r m a) (hb : Projects r n b) (hc : Conflict a b) :
    2 ≤ m + n ∧ overlap r ≤ bound (m + n) := by
  obtain ⟨l, l1, l2, l3, l4⟩ := ha.turns r0
  obtain ⟨k, k1, k2, k3, k4⟩ := hb.turns r0
  have r1 := norm_pos_iff.2 r0
  have a1 := norm_pos_iff.2 (ha.ne_zero r0)
  have b1 := norm_pos_iff.2 (hb.ne_zero r0)
  -- the angle that is missing to `π`
  set θ := π - angle a b with hθ
  have cθ : cos θ = (‖a‖ * ‖b‖)⁻¹ := by
    rw [hθ, cos_pi_sub, cos_angle, show ⟪a, b⟫_ℝ = -1 from hc, neg_div, neg_neg, one_div]
  have θ0 : 0 ≤ θ := by linarith [angle_le_pi a b]
  have θ1 : θ < π / 2 := by
    by_contra hh
    have : 0 < cos θ := by rw [cθ]; positivity
    exact absurd this (not_lt.2 (cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hh) (by linarith [angle_nonneg a b, pi_pos])))
  let L := θ :: (l ++ k)
  have L1 : L.length = m + n + 1 := by simp [L, l1, k1]
  have L2 : ∀ φ ∈ L, 0 ≤ φ ∧ φ < π / 2 := by
    intro φ h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨θ0, θ1⟩
    · rcases List.mem_append.1 h with h | h
      exacts [l2 φ h, k2 φ h]
  have L3 : (L.map cos).prod = (‖r‖ ^ 2)⁻¹ := by
    simp only [L, List.map_cons, List.map_append, List.prod_cons, List.prod_append, l3, k3, cθ]
    field_simp
  have L4 : π ≤ L.sum := by
    simp only [L, List.sum_cons, List.sum_append]
    have := angle_le_angle_add_angle a r b
    rw [angle_comm a r] at this
    linarith
  have S : L.sum = ∑ i : Fin L.length, L.get i := by rw [← List.sum_ofFn, List.ofFn_get]
  have Q : (L.map cos).prod = ∏ i : Fin L.length, cos (L.get i) := by
    rw [← List.prod_ofFn, ← List.ofFn_get (L.map cos)]
    congr 1
    refine List.ext_get (by simp) fun i h1 h2 => by simp
  have t2 : 2 ≤ m + n := by
    by_contra hh
    have h1 : L.sum ≤ L.length • (π / 2) := List.sum_le_length_nsmul _ _ fun φ h => (L2 φ h).2.le
    have h2 : θ + (l ++ k).sum = L.sum := rfl
    have h3 : (l ++ k).sum ≤ (l ++ k).length • (π / 2) := List.sum_le_length_nsmul _ _ fun φ h => (L2 φ (List.mem_cons_of_mem _ h)).2.le
    have h4 : (l ++ k).length ≤ 1 := by simp [l1, k1]; omega
    have h5 : ((l ++ k).length : ℝ) ≤ 1 := by exact_mod_cast h4
    rw [nsmul_eq_mul] at h3
    nlinarith [pi_pos]
  refine ⟨t2, (overlap_le_iff (p_pos t2) r r0).2 ?_⟩
  rw [← L3, Q]
  have := prod_cos_le Finset.univ (fun i => L.get i) (n := m + n + 1) (σ := π) (by omega) (by simp [L1])
    (fun i _ => (L2 _ (L.get_mem i)).1) (fun i _ => (L2 _ (L.get_mem i)).2.le) pi_pos (by push_cast; exact_mod_cast angle_small t2) (S ▸ L4)
  push_cast at this ⊢
  rw [OneFullTriple.p]
  push_cast
  exact this

/-! ### The table -/

theorem bound_two : bound 2 = 1 / 9 := by
  have : OneFullTriple.p 2 = 1 / 8 := by
    rw [OneFullTriple.p, show π / ((2 : ℕ) + 1 : ℝ) = π / 3 by norm_num, cos_pi_div_three]; norm_num
  rw [bound, this]; norm_num
theorem bound_three : bound 3 < 0.201 := bound_lt_of (t := 3.14 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem bound_four : bound 4 < 0.258 := bound_lt_of (t := 3.14 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end TwoFullTriples
