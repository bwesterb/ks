import EveryRay.Statement
import TriangleRules.Rules

/-! # Geometry: what a conflict within 45 degrees of a pole forces -/

open scoped InnerProductSpace
open Classical

namespace EveryRay

open TriangleRules

section Any
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any inner product space: if two orthogonal unit vectors are both within 45 degrees of the line of
the unit vector `p`, then both are at exactly 45 degrees and `p` lies in their plane. -/
theorem forty_five {p y z : H} (hp : ‖p‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (yz : ⟪y, z⟫_ℝ = 0)
    (py : 1 / 2 ≤ ⟪p, y⟫_ℝ ^ 2) (pz : 1 / 2 ≤ ⟪p, z⟫_ℝ ^ 2) :
    ⟪p, y⟫_ℝ ^ 2 = 1 / 2 ∧ ⟪p, z⟫_ℝ ^ 2 = 1 / 2 ∧ p = ⟪p, y⟫_ℝ • y + ⟪p, z⟫_ℝ • z := by
  have hp' : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hy' : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hz' : ⟪z, z⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have zy : ⟪z, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact yz
  have yp : ⟪y, p⟫_ℝ = ⟪p, y⟫_ℝ := real_inner_comm _ _
  have zp : ⟪z, p⟫_ℝ = ⟪p, z⟫_ℝ := real_inner_comm _ _
  have key : ‖p - (⟪p, y⟫_ℝ • y + ⟪p, z⟫_ℝ • z)‖ ^ 2 = 1 - ⟪p, y⟫_ℝ ^ 2 - ⟪p, z⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hp', hy', hz', yz, zy, yp, zp]
    ring
  have h0 := sq_nonneg ‖p - (⟪p, y⟫_ℝ • y + ⟪p, z⟫_ℝ • z)‖
  have h1 : ‖p - (⟪p, y⟫_ℝ • y + ⟪p, z⟫_ℝ • z)‖ ^ 2 = 0 := by linarith
  refine ⟨by linarith, by linarith, ?_⟩
  exact sub_eq_zero.1 (norm_eq_zero.1 (by simpa using h1))

/-- Any inner product space: such a conflict stays on the arm: what is orthogonal to `p` and `y` is
orthogonal to `z`. -/
theorem same_arm {p y z u : H} (hp : ‖p‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (yz : ⟪y, z⟫_ℝ = 0)
    (py : 1 / 2 ≤ ⟪p, y⟫_ℝ ^ 2) (pz : 1 / 2 ≤ ⟪p, z⟫_ℝ ^ 2) (pu : ⟪p, u⟫_ℝ = 0) (yu : ⟪y, u⟫_ℝ = 0) :
    ⟪z, u⟫_ℝ = 0 := by
  obtain ⟨-, h, e⟩ := forty_five hp hy hz yz py pz
  have : ⟪p, u⟫_ℝ = ⟪p, z⟫_ℝ * ⟪z, u⟫_ℝ := by
    conv_lhs => rw [e]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, yu]; ring
  rw [pu] at this
  rcases mul_eq_zero.1 this.symm with h' | h'
  · rw [h'] at h; norm_num at h
  · exact h'

/-- Any inner product space: the partner in such a conflict is determined as a line. -/
theorem one_partner {p y z w : H} (hp : ‖p‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (yz : ⟪y, z⟫_ℝ = 0) (yw : ⟪y, w⟫_ℝ = 0)
    (py : 1 / 2 ≤ ⟪p, y⟫_ℝ ^ 2) (pz : 1 / 2 ≤ ⟪p, z⟫_ℝ ^ 2) (pw : 1 / 2 ≤ ⟪p, w⟫_ℝ ^ 2) :
    ∃ r : ℝ, w = r • z := by
  obtain ⟨-, -, e⟩ := forty_five hp hy hz yz py pz
  obtain ⟨-, h, e'⟩ := forty_five hp hy hw yw py pw
  have h0 : ⟪p, w⟫_ℝ ≠ 0 := by rintro h'; rw [h'] at h; norm_num at h
  have : ⟪p, w⟫_ℝ • w = ⟪p, z⟫_ℝ • z := by
    have := e.symm.trans e'
    exact (add_left_cancel this).symm
  refine ⟨(⟪p, w⟫_ℝ)⁻¹ * ⟪p, z⟫_ℝ, ?_⟩
  rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ h0, one_smul]

end Any

variable {V : Type} [Fintype V] {x : V → E}

theorem IsRays.self (h : IsRays x) (v : V) : ⟪x v, x v⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.unit]; norm_num

/-- Different rays: the squared cosine is less than 1. -/
theorem IsRays.sq_lt (h : IsRays x) {v w : V} (n : v ≠ w) : ⟪x v, x w⟫_ℝ ^ 2 < 1 := by
  by_contra hc
  apply h.not_parallel v w n ⟪x v, x w⟫_ℝ
  have key : ‖x w - ⟪x v, x w⟫_ℝ • x v‖ ^ 2 = 1 - ⟪x v, x w⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h.self]
    rw [real_inner_comm (x v) (x w)]; ring
  have h0 := sq_nonneg ‖x w - ⟪x v, x w⟫_ℝ • x v‖
  have h1 : ‖x w - ⟪x v, x w⟫_ℝ • x v‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (by simpa using h1))

theorem IsRays.abs_lt (h : IsRays x) {v w : V} (n : v ≠ w) : |⟪x v, x w⟫_ℝ| < 1 := by
  have := h.sq_lt n
  rw [← sq_abs] at this
  nlinarith [abs_nonneg ⟪x v, x w⟫_ℝ]

/-- Three rays, pairwise perpendicular, are a frame. -/
theorem IsRays.frame (h : IsRays x) {a b c : V} (ab : (orthGraph x).Adj a b) (ac : (orthGraph x).Adj a c)
    (bc : (orthGraph x).Adj b c) : IsFrame (x a) (x b) (x c) :=
  ⟨h.unit _, h.unit _, h.unit _, ab.2, ac.2, bc.2⟩

/-- Two different rays have at most one common perpendicular. -/
theorem IsRays.one_perp (h : IsRays x) {a b u v : V} (n : a ≠ b) (ua : ⟪x u, x a⟫_ℝ = 0) (ub : ⟪x u, x b⟫_ℝ = 0)
    (va : ⟪x v, x a⟫_ℝ = 0) (vb : ⟪x v, x b⟫_ℝ = 0) : u = v := by
  by_contra huv
  obtain ⟨p, q, r, F, ⟨s, hs, hp⟩, t, ht, hq⟩ : ∃ p q r : E, IsFrame p q r ∧ (∃ s : ℝ, s ≠ 0 ∧ p = s • x a) ∧
      ∃ t : ℝ, t ≠ 0 ∧ q = t • (x b - ⟪x a, x b⟫_ℝ • x a) := by
    have hne : x b - ⟪x a, x b⟫_ℝ • x a ≠ 0 := fun h' => h.not_parallel a b n _ (sub_eq_zero.1 h')
    have h1 : x a ≠ 0 := by intro h'; have := h.unit a; rw [h'] at this; simp at this
    have o : ⟪x a, x b - ⟪x a, x b⟫_ℝ • x a⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, h.self]; ring
    exact exists_frame h1 hne o
  have hu : ⟪x u, p⟫_ℝ = 0 := by rw [hp, real_inner_smul_right, ua, mul_zero]
  have hu' : ⟪x u, q⟫_ℝ = 0 := by rw [hq, real_inner_smul_right, inner_sub_right, real_inner_smul_right, ua, ub]; ring
  have hv : ⟪x v, p⟫_ℝ = 0 := by rw [hp, real_inner_smul_right, va, mul_zero]
  have hv' : ⟪x v, q⟫_ℝ = 0 := by rw [hq, real_inner_smul_right, inner_sub_right, real_inner_smul_right, va, vb]; ring
  have e := F.inner (x u) (x v)
  have e1 := F.inner (x u) (x u)
  have e2 := F.inner (x v) (x v)
  rw [hu, hu', hv, hv'] at e
  rw [hu, hu', h.self] at e1
  rw [hv, hv', h.self] at e2
  have := h.sq_lt huv
  rw [e] at this
  nlinarith

/-- Two arms: a ray `y` in reach on the arm at `u` and a ray `z` in reach on the arm at `v` are not
perpendicular, if `u` and `v` are different. -/
theorem IsRays.reach_compat (h : IsRays x) {p u v y z : V} (ry : Reach x p u y) (rz : Reach x p v z) (uv : u ≠ v) :
    ⟪x y, x z⟫_ℝ ≠ 0 := by
  obtain ⟨pu, uy, yp, py0, hy⟩ := ry
  obtain ⟨pv, vz, zp, pz0, hz⟩ := rz
  have hy := hy v pv uv.symm
  have hz := hz u pu uv
  intro o
  -- the frame p, u, w
  obtain ⟨a, b, w, F, ⟨s, hs, ha⟩, t, ht, hb⟩ := exists_frame (p := x p) (q := x u)
    (by intro h'; have := h.unit p; rw [h'] at this; simp at this)
    (by intro h'; have := h.unit u; rw [h'] at this; simp at this) pu.2
  have hs2 : s ^ 2 = 1 := by
    have := F.1; rw [ha, norm_smul, h.unit, mul_one, Real.norm_eq_abs] at this
    rw [← sq_abs, this]; norm_num
  have ht2 : t ^ 2 = 1 := by
    have := F.2.1; rw [hb, norm_smul, h.unit, mul_one, Real.norm_eq_abs] at this
    rw [← sq_abs, this]; norm_num
  have i : ∀ r r' : E, ⟪r, r'⟫_ℝ = ⟪r, x p⟫_ℝ * ⟪r', x p⟫_ℝ + ⟪r, x u⟫_ℝ * ⟪r', x u⟫_ℝ + ⟪r, w⟫_ℝ * ⟪r', w⟫_ℝ := by
    intro r r'
    have := F.inner r r'
    rw [ha, hb] at this
    simp only [real_inner_smul_right] at this
    rw [this]; linear_combination (⟪r, x p⟫_ℝ * ⟪r', x p⟫_ℝ) * hs2 + (⟪r, x u⟫_ℝ * ⟪r', x u⟫_ℝ) * ht2
  have yy := i (x y) (x y)
  have zz := i (x z) (x z)
  have vv := i (x v) (x v)
  have yz := i (x y) (x z)
  have vz' := i (x v) (x z)
  have a1 : ⟪x y, x u⟫_ℝ = 0 := by rw [real_inner_comm]; exact uy.2
  have a2 : ⟪x v, x p⟫_ℝ = 0 := by rw [real_inner_comm]; exact pv.2
  rw [h.self] at yy zz vv
  rw [o, a1] at yz
  rw [vz.2, a2] at vz'
  rw [a1] at yy
  rw [a2] at vv
  rw [real_inner_comm (x y) (x p)] at hy py0
  rw [real_inner_comm (x z) (x p)] at hz pz0
  rw [real_inner_comm (x v) (x u)] at hy
  generalize ⟪x y, x p⟫_ℝ = α at *
  generalize ⟪x z, x p⟫_ℝ = γ at *
  generalize ⟪x v, x u⟫_ℝ = c at *
  generalize ⟪x y, w⟫_ℝ = β at *
  generalize ⟪x z, x u⟫_ℝ = δ at *
  generalize ⟪x z, w⟫_ℝ = ε at *
  generalize ⟪x v, w⟫_ℝ = k at *
  -- αγ + βε = 0, cδ + kε = 0, α²+β²=1, γ²+δ²+ε²=1, c²+k²=1
  have e1 : ε ^ 2 = c ^ 2 * (1 - γ ^ 2) := by
    have : c ^ 2 * δ ^ 2 = k ^ 2 * ε ^ 2 := by
      have : c * δ = -(k * ε) := by linarith
      calc c ^ 2 * δ ^ 2 = (c * δ) ^ 2 := by ring
        _ = _ := by rw [this]; ring
    have h1 : 1 - γ ^ 2 = δ ^ 2 + ε ^ 2 := by linarith
    have h2 : k ^ 2 = 1 - c ^ 2 := by linarith
    rw [h1, mul_add, this, h2]; ring
  have e2 : α ^ 2 * γ ^ 2 = (|c| * (1 - α ^ 2)) * (|c| * (1 - γ ^ 2)) := by
    have h1 : α * γ = -(β * ε) := by linarith
    have h2 : β ^ 2 = 1 - α ^ 2 := by linarith
    calc α ^ 2 * γ ^ 2 = (α * γ) ^ 2 := by ring
      _ = β ^ 2 * ε ^ 2 := by rw [h1]; ring
      _ = (1 - α ^ 2) * (|c| ^ 2 * (1 - γ ^ 2)) := by rw [h2, e1, sq_abs]
      _ = _ := by ring
  have n1 : 0 ≤ |c| * (1 - α ^ 2) := mul_nonneg (abs_nonneg _) (by nlinarith [sq_nonneg β])
  have n2 : 0 ≤ |c| * (1 - γ ^ 2) := mul_nonneg (abs_nonneg _) (by nlinarith [sq_nonneg δ, sq_nonneg ε])
  have := mul_lt_mul'' hy hz n1 n2
  linarith

/-- A ray within 45 degrees on an arm is in reach. -/
theorem IsRays.reach_of_close (h : IsRays x) {p u y : V} (pu : (orthGraph x).Adj p u) (uy : (orthGraph x).Adj u y)
    (yp : y ≠ p) (c : Close x p y) : Reach x p u y := by
  unfold Close at c
  refine ⟨pu, uy, yp, by rintro h'; rw [h'] at c; norm_num at c, fun v _ vu => ?_⟩
  have h1 := h.abs_lt (Ne.symm vu)
  have h2 := h.sq_lt (Ne.symm yp)
  nlinarith [abs_nonneg ⟪x u, x v⟫_ℝ]

end EveryRay
