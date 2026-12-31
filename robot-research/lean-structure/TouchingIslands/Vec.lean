import TouchingIslands.Count

/-! # Unit vectors, 45 degree caps and their borders -/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake

namespace TouchingIslands

section Vec
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Gram determinant of three unit vectors is at least 0. -/
lemma gram_nonneg {p s t : H} (hp : ‖p‖ = 1) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    ⟪p, s⟫_ℝ ^ 2 + ⟪p, t⟫_ℝ ^ 2 + ⟪s, t⟫_ℝ ^ 2 ≤ 1 + 2 * (⟪p, s⟫_ℝ * ⟪p, t⟫_ℝ * ⟪s, t⟫_ℝ) := by
  have h := real_inner_mul_inner_self_le (s - ⟪p, s⟫_ℝ • p) (t - ⟪p, t⟫_ℝ • p)
  have pp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have ss : ⟪s, s⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hs]; norm_num
  have tt : ⟪t, t⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ht]; norm_num
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, pp, ss, tt, real_inner_comm p s,
    real_inner_comm p t] at h
  nlinarith [h]

/-- Two vectors at most 45 degrees from `p`: towards `p` their scalar product is not negative. -/
lemma tri_pos {p s t : H} (hp : ‖p‖ = 1) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (h1 : 1 / 2 ≤ ⟪p, s⟫_ℝ ^ 2) (h2 : 1 / 2 ≤ ⟪p, t⟫_ℝ ^ 2)
    (h3 : ⟪s, t⟫_ℝ ≠ 0) : 0 < ⟪p, s⟫_ℝ * ⟪p, t⟫_ℝ * ⟪s, t⟫_ℝ := by
  have := gram_nonneg hp hs ht
  have := pow_pos (abs_pos.2 h3) 2
  rw [sq_abs] at this
  linarith

lemma orth_ties {p s t : H} (hp : ‖p‖ = 1) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (h1 : 1 / 2 ≤ ⟪p, s⟫_ℝ ^ 2) (h2 : 1 / 2 ≤ ⟪p, t⟫_ℝ ^ 2)
    (h3 : ⟪s, t⟫_ℝ = 0) : ⟪p, s⟫_ℝ ^ 2 = 1 / 2 ∧ ⟪p, t⟫_ℝ ^ 2 = 1 / 2 := by
  have := gram_nonneg hp hs ht
  rw [h3] at this
  constructor <;> linarith

/-- Two orthogonal ties span the plane of `p`. -/
lemma two_ties {p s t : H} (hp : ‖p‖ = 1) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (h1 : ⟪p, s⟫_ℝ ^ 2 = 1 / 2) (h2 : ⟪p, t⟫_ℝ ^ 2 = 1 / 2)
    (h3 : ⟪s, t⟫_ℝ = 0) : p = ⟪p, s⟫_ℝ • s + ⟪p, t⟫_ℝ • t := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have pp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have ss : ⟪s, s⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hs]; norm_num
  have tt : ⟪t, t⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ht]; norm_num
  have ts : ⟪t, s⟫_ℝ = 0 := by rw [real_inner_comm]; exact h3
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, pp, ss, tt,
    real_inner_comm p s, real_inner_comm p t, h3, ts]
  nlinarith

lemma sq_eq_one_iff_of_side {a : ℝ} (h : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  rcases mul_eq_zero.1 (show (a - 1) * (a + 1) = 0 by linear_combination h) with e | e
  · exact .inl (by linarith)
  · exact .inr (by linarith)

lemma eq_or_neg {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (h : 1 ≤ ⟪s, t⟫_ℝ ^ 2) : s = t ∨ s = -t := by
  have ss : ⟪s, s⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hs]; norm_num
  have tt : ⟪t, t⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ht]; norm_num
  have h1 : s = ⟪s, t⟫_ℝ • t := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    have : ⟪s - ⟪s, t⟫_ℝ • t, s - ⟪s, t⟫_ℝ • t⟫_ℝ = 1 - ⟪s, t⟫_ℝ ^ 2 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, ss, tt, real_inner_comm s t]; ring
    exact le_antisymm (by rw [this]; linarith) real_inner_self_nonneg
  have h2 : ⟪s, t⟫_ℝ ^ 2 = 1 := by
    have := congrArg (fun u => ⟪s, u⟫_ℝ) h1
    simp only [inner_smul_right, ss] at this
    nlinarith
  rcases sq_eq_one_iff_of_side h2 with e | e
  · exact .inl (by rw [h1, e, one_smul])
  · exact .inr (by rw [h1, e, neg_one_smul])
end Vec

section Space
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S S' : Set V} {F F' : Finset V}

lemma near_iff {p v : E} (hv : v ≠ 0) (hp : ‖p‖ = 1) : StarBases.Near p v ↔ 1 / 2 < ⟪p, StarBases.un v⟫_ℝ ^ 2 := by
  have := StarBases.near_smul p v (inv_ne_zero (norm_ne_zero_iff.mpr hv))
  rw [← this]
  change ‖p‖ ^ 2 * ‖StarBases.un v‖ ^ 2 < 2 * ⟪p, StarBases.un v⟫_ℝ ^ 2 ↔ _
  rw [hp, StarBases.norm_un hv]
  constructor <;> intro h <;> linarith

variable (hU : RaySystem x T)
include hU

lemma RaySystem.unit (v : V) : ‖ray x v‖ = 1 := StarBases.norm_un (hU.rays.ne_zero v)

lemma RaySystem.near {p : E} (hp : ‖p‖ = 1) (v : V) : StarBases.Near p (x v) ↔ 1 / 2 < ⟪p, ray x v⟫_ℝ ^ 2 :=
  near_iff (hU.rays.ne_zero v) hp

lemma RaySystem.inner_eq (v w : V) : ∃ r : ℝ, 0 < r ∧ ⟪ray x v, ray x w⟫_ℝ = r * ⟪x v, x w⟫_ℝ :=
  ⟨‖x v‖⁻¹ * ‖x w‖⁻¹, mul_pos (inv_pos.2 (norm_pos_iff.2 (hU.rays.ne_zero v))) (inv_pos.2 (norm_pos_iff.2 (hU.rays.ne_zero w))), by
    unfold ray StarBases.un; rw [real_inner_smul_left, real_inner_smul_right]; ring⟩

lemma RaySystem.orth (v w : V) : ⟪ray x v, ray x w⟫_ℝ = 0 ↔ ⟪x v, x w⟫_ℝ = 0 := by
  obtain ⟨r, hr, e⟩ := hU.inner_eq v w
  rw [e, mul_eq_zero, or_iff_right hr.ne']

lemma RaySystem.adj {v w : V} (h : (orthGraph x).Adj v w) : ⟪ray x v, ray x w⟫_ℝ = 0 := (hU.orth v w).2 h.2

lemma RaySystem.eq_of {v w : V} (h : 1 ≤ ⟪ray x v, ray x w⟫_ℝ ^ 2) : v = w := by
  by_contra hne
  have hv := hU.rays.ne_zero v
  have hw := hU.rays.ne_zero w
  have key : ∀ s : ℝ, ray x v = s • ray x w → False := by
    intro s e
    refine hU.rays.not_parallel w v (Ne.symm hne) (‖x v‖ * s * ‖x w‖⁻¹) ?_
    have : x v = ‖x v‖ • ray x v := by
      unfold ray StarBases.un; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
    conv_lhs => rw [this, e]
    unfold ray StarBases.un; simp only [smul_smul, mul_assoc]
  rcases eq_or_neg (hU.unit v) (hU.unit w) h with e | e
  · exact key 1 (by rw [one_smul, e])
  · exact key (-1) (by rw [neg_one_smul, e])

/-- Members of a set without right angles have nonzero scalar products. -/
lemma RaySystem.ne_zero {v w : V} (hi : Indep (orthGraph x) S) (hv : v ∈ S) (hw : w ∈ S) : ⟪ray x v, ray x w⟫_ℝ ≠ 0 := by
  intro h
  by_cases e : v = w
  · subst e
    rw [real_inner_self_eq_norm_sq, hU.unit] at h; norm_num at h
  · exact hi v hv w hw ⟨e, (hU.orth v w).1 h⟩

theorem RaySystem.sys : Sys (orthGraph x) T where
  tri := hU.uncol.triples
  noRing := fun a b c d ac bd h1 h2 h3 h4 => by
    exact BowTies.no_ring_of_four hU.rays ac bd h1.2 h2.2 h3.2 h4.2
  uncol := hU.uncol.uncol

end Space
end TouchingIslands
