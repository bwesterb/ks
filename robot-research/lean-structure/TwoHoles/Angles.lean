import TwoHoles.Select

/-! # The angles in a ring of five that meets every odd hole: (2), (3), (4), (5), (8) of 052d -/

open Classical TriangleRules OddHoles StarBases
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {x : V → E} {c : Fin 5 → V}

/-- The squared cosine of the angle between two of the rays. -/
noncomputable def sq (x : V → E) (u v : V) : ℝ := cosSq x (x u) v

lemma sq_comm (u v : V) : sq x u v = sq x v u := by unfold sq cosSq; rw [real_inner_comm, mul_comm]

lemma sq_nonneg' (u v : V) : 0 ≤ sq x u v := cosSq_nonneg _ _

lemma sq_zero {u v : V} (h : (orthGraph x).Adj u v) : sq x u v = 0 := cosSq_zero h.2

lemma cosSq_le (hx : BowTies.IsRays x) {p : E} (hp : p ≠ 0) (v : V) : cosSq x p v ≤ 1 := by
  simpa using (cosWeights hx hp).clique {v} (by simp)

/-- Two unit vectors `p ⟂ a`, `u ⟂ b` for a right angle `a`, `b`. -/
lemma cross_unit {a b p u : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) (pa : ⟪p, a⟫_ℝ = 0)
    (ub : ⟪u, b⟫_ℝ = 0) : ⟪p, u⟫_ℝ ^ 2 = (1 - ⟪p, b⟫_ℝ ^ 2) * (1 - ⟪a, u⟫_ℝ ^ 2) := by
  obtain ⟨a', b', n, hf, ⟨s, hs, e1⟩, ⟨s', hs', e2⟩⟩ := exists_frame (norm_ne_zero_iff.1 (by rw [ha]; norm_num)) (norm_ne_zero_iff.1 (by rw [hb]; norm_num)) ab
  obtain ⟨na, nb, nn, o1, o2, o3⟩ := hf
  have pa' : ⟪p, a'⟫_ℝ = 0 := by rw [e1, real_inner_smul_right, pa, mul_zero]
  have ub' : ⟪u, b'⟫_ℝ = 0 := by rw [e2, real_inner_smul_right, ub, mul_zero]
  have s1 : s ^ 2 = 1 := by
    have : ‖a'‖ ^ 2 = 1 := by rw [na, one_pow]
    rw [e1, norm_smul, mul_pow, ha, Real.norm_eq_abs, sq_abs] at this; linarith
  have s2 : s' ^ 2 = 1 := by
    have : ‖b'‖ ^ 2 = 1 := by rw [nb, one_pow]
    rw [e2, norm_smul, mul_pow, hb, Real.norm_eq_abs, sq_abs] at this; linarith
  have q1 : ⟪p, b'⟫_ℝ ^ 2 = ⟪p, b⟫_ℝ ^ 2 := by rw [e2, real_inner_smul_right, mul_pow, s2, one_mul]
  have q2 : ⟪u, a'⟫_ℝ ^ 2 = ⟪a, u⟫_ℝ ^ 2 := by rw [e1, real_inner_smul_right, mul_pow, s1, one_mul, real_inner_comm]
  have f1 := norm_sq_frame na nb nn o1 o2 o3 p p
  have f2 := norm_sq_frame na nb nn o1 o2 o3 u u
  have f3 := norm_sq_frame na nb nn o1 o2 o3 p u
  rw [real_inner_self_eq_norm_sq, hp] at f1
  rw [real_inner_self_eq_norm_sq, hu] at f2
  rw [pa', ub'] at f3
  rw [pa'] at f1
  rw [ub'] at f2
  rw [← q1, ← q2, f3]
  have g1 : ⟪p, n⟫_ℝ ^ 2 = 1 - ⟪p, b'⟫_ℝ ^ 2 := by linarith
  have g2 : ⟪u, n⟫_ℝ ^ 2 = 1 - ⟪u, a'⟫_ℝ ^ 2 := by linarith
  rw [← g1, ← g2]; ring

/-- `a ⟂ b`, `p ⟂ a`, `u ⟂ b`: `(p·u)² = (1 - (p·b)²) (1 - (a·u)²)`.  This is the weight formula before (2), and (4). -/
lemma cross (hx : BowTies.IsRays x) {a b u : V} (ab : (orthGraph x).Adj a b) (ub : (orthGraph x).Adj u b) {p : E} (hp : p ≠ 0)
    (pa : ⟪p, x a⟫_ℝ = 0) : cosSq x p u = (1 - cosSq x p b) * (1 - sq x a u) := by
  rw [sq, cosSq_un hx hp, cosSq_un hx hp, cosSq_un hx (hx.ne_zero a)]
  exact cross_unit (norm_un (hx.ne_zero a)) (norm_un (hx.ne_zero b)) (norm_un hp) (norm_un (hx.ne_zero u)) (inner_un ab.2) (inner_un pa)
    (inner_un ub.2)

/-- **(4)** for two rays: `u ⟂ a ⟂ b ⟂ v`. -/
lemma cross' (hx : BowTies.IsRays x) {a b u v : V} (ab : (orthGraph x).Adj a b) (ua : (orthGraph x).Adj u a) (vb : (orthGraph x).Adj v b) :
    sq x u v = (1 - sq x u b) * (1 - sq x a v) := cross hx ab vb (hx.ne_zero u) ua.2

lemma gram_low {α β γ δ : ℝ} (h1 : α ^ 2 + β ^ 2 = 1) (h2 : γ ^ 2 + δ ^ 2 = 1) : 1 - |α| ≤ γ ^ 2 + (α * γ + β * δ) ^ 2 := by
  set e := α * γ + β * δ with he
  have gram : γ ^ 2 + e ^ 2 = 1 - α ^ 2 + 2 * α * γ * e := by
    rw [he]; linear_combination δ ^ 2 * h1 + (1 - α ^ 2) * h2
  have low : 0 ≤ |α| * (γ ^ 2 + e ^ 2) + 2 * α * γ * e := by
    rcases abs_cases α with ⟨h, h0⟩ | ⟨h, h0⟩ <;> rw [h]
    · have := mul_nonneg h0 (sq_nonneg (γ + e)); linarith
    · have := mul_nonneg (neg_nonneg.2 h0.le) (sq_nonneg (γ - e)); linarith
  have p : 0 < 1 + |α| := by positivity
  have q : 0 ≤ (1 + |α|) * (γ ^ 2 + e ^ 2 - (1 - |α|)) := by
    have := sq_abs α
    linarith
  have := (mul_nonneg_iff_of_pos_left p).1 q
  linarith

/-- Three unit vectors in a plane. -/
lemma plane_two {n y z v : E} (hn : ‖n‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (yn : ⟪n, y⟫_ℝ = 0) (zn : ⟪z, n⟫_ℝ = 0)
    (vn : ⟪v, n⟫_ℝ = 0) : 1 - √(⟪y, z⟫_ℝ ^ 2) ≤ ⟪y, v⟫_ℝ ^ 2 + ⟪z, v⟫_ℝ ^ 2 := by
  obtain ⟨n', y', w, hf, ⟨s, hs, e1⟩, ⟨s', hs', e2⟩⟩ := exists_frame (norm_ne_zero_iff.1 (by rw [hn]; norm_num)) (norm_ne_zero_iff.1 (by rw [hy]; norm_num)) yn
  obtain ⟨na, nb, nn, o1, o2, o3⟩ := hf
  have s2 : s' ^ 2 = 1 := by
    have : ‖y'‖ ^ 2 = 1 := by rw [nb, one_pow]
    rw [e2, norm_smul, mul_pow, hy, Real.norm_eq_abs, sq_abs] at this; linarith
  have zn' : ⟪z, n'⟫_ℝ = 0 := by rw [e1, real_inner_smul_right, zn, mul_zero]
  have vn' : ⟪v, n'⟫_ℝ = 0 := by rw [e1, real_inner_smul_right, vn, mul_zero]
  have q1 : ⟪z, y'⟫_ℝ ^ 2 = ⟪y, z⟫_ℝ ^ 2 := by rw [e2, real_inner_smul_right, mul_pow, s2, one_mul, real_inner_comm]
  have q2 : ⟪v, y'⟫_ℝ ^ 2 = ⟪y, v⟫_ℝ ^ 2 := by rw [e2, real_inner_smul_right, mul_pow, s2, one_mul, real_inner_comm]
  have f1 := norm_sq_frame na nb nn o1 o2 o3 z z
  have f2 := norm_sq_frame na nb nn o1 o2 o3 v v
  have f3 := norm_sq_frame na nb nn o1 o2 o3 z v
  rw [real_inner_self_eq_norm_sq, hz, zn'] at f1
  rw [real_inner_self_eq_norm_sq, hv, vn'] at f2
  rw [zn', vn'] at f3
  rw [← q1, ← q2, Real.sqrt_sq_eq_abs, f3]
  set α := ⟪z, y'⟫_ℝ
  set β := ⟪z, w⟫_ℝ
  set γ := ⟪v, y'⟫_ℝ
  set δ := ⟪v, w⟫_ℝ
  have h1 : α ^ 2 + β ^ 2 = 1 := by linarith
  have h2 : γ ^ 2 + δ ^ 2 = 1 := by linarith
  have := gram_low h1 h2
  rwa [show 0 * 0 + α * γ + β * δ = α * γ + β * δ by ring]

lemma two_factors (hx : BowTies.IsRays x) {n y z v : V} (yn : (orthGraph x).Adj n y) (zn : (orthGraph x).Adj z n) (vn : (orthGraph x).Adj v n) :
    (1 - sq x y v) + (1 - sq x z v) ≤ 1 + √(sq x y z) := by
  have := plane_two (norm_un (hx.ne_zero n)) (norm_un (hx.ne_zero y)) (norm_un (hx.ne_zero z)) (norm_un (hx.ne_zero v)) (inner_un yn.2)
    (inner_un zn.2) (inner_un vn.2)
  simp only [sq, cosSq_un hx (hx.ne_zero _)]
  linarith

/-- The third member of a base `{n, z, u}` seen from another neighbour `y` of `n`. -/
lemma mate_factor (hx : BowTies.IsRays x) {n y z u : V} (yn : (orthGraph x).Adj y n) (hz : (orthGraph x).Adj n z) (h : u ∈ cn (orthGraph x) n z) :
    1 - sq x y u = sq x y z := by
  rw [mem_cn] at h
  have := cosSq_base hx (hx.ne_zero y) (SimpleGraph.is3Clique_triple_iff.2 ⟨hz, h.1.symm, h.2.symm⟩)
  rw [Finset.sum_insert (by simp [hz.ne, h.1.ne']), Finset.sum_insert (by simp [h.2.ne']), Finset.sum_singleton, cosSq_zero yn.2] at this
  unfold sq; linarith

end TwoHoles
