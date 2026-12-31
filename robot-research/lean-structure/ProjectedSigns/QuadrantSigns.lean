import ProjectedSigns.Sweep

/-! The signs read from the quadrants and the angles modulo 90 degrees (057zd, section 3). -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches

namespace ProjectedSigns

theorem sign_div_sub {P R P' R' : ℝ} (h : 0 < P) (h' : 0 < P') :
    SignType.sign (R' / P' - R / P) = SignType.sign (P * R' - R * P') := by
  have : R' / P' - R / P = (P * R' - R * P') * (P * P')⁻¹ := by field_simp
  rw [this, sign_mul, sign_pos (inv_pos.2 (mul_pos h h')), mul_one]

/-- For vectors of the plane: determinant and inner product by quadrant and angle. -/
theorem plane_signs {X Y X' Y' : ℝ} (n : ¬(X = 0 ∧ Y = 0)) (n' : ¬(X' = 0 ∧ Y' = 0)) :
    (quad X' Y' = quad X Y → SignType.sign (X * Y' - Y * X') = SignType.sign (residue X' Y' - residue X Y) ∧ 0 < X * X' + Y * Y') ∧
    (quad X' Y' = quad X Y + 1 → 0 < X * Y' - Y * X' ∧ SignType.sign (X * X' + Y * Y') = SignType.sign (residue X Y - residue X' Y')) ∧
    (quad X' Y' = quad X Y + 2 → SignType.sign (X * Y' - Y * X') = SignType.sign (residue X Y - residue X' Y') ∧ X * X' + Y * Y' < 0) := by
  obtain ⟨P, R, hP, hR, r, c⟩ := quad_form n
  obtain ⟨P', R', hP', hR', r', c'⟩ := quad_form n'
  rw [r, r', sign_div_sub hP hP', sign_div_sub hP' hP]
  have t1 := mul_pos hP hP'
  have t2 := mul_nonneg hR hR'
  have t3 := mul_nonneg hP.le hR'
  have t4 := mul_nonneg hR hP'.le
  rcases c with ⟨q, e, f⟩ | ⟨q, e, f⟩ | ⟨q, e, f⟩ | ⟨q, e, f⟩ <;>
  rcases c' with ⟨q', e', f'⟩ | ⟨q', e', f'⟩ | ⟨q', e', f'⟩ | ⟨q', e', f'⟩ <;> rw [q, q', e, f, e', f'] <;>
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  first
  | exact absurd h (by decide)
  | exact ⟨congrArg _ (by ring), by nlinarith⟩
  | exact ⟨by nlinarith, congrArg _ (by ring)⟩

variable {p a b y z : E}

theorem br_axes (hp : p ≠ 0) (A : Axes p a b) (y z : E) :
    br p y z = (⟪y, a⟫_ℝ * ⟪z, b⟫_ℝ - ⟪y, b⟫_ℝ * ⟪z, a⟫_ℝ) * br p a b := by
  have F := A.frame hp
  conv_lhs => rw [F.repr y, F.repr z]
  simp only [br_add_left, br_add_right, br_smul_left, br_smul_right, br_self, br_pole_left, br_pole_right]
  rw [br_anti p a b]; ring

theorem pl_axes (hp : p ≠ 0) (A : Axes p a b) (y z : E) :
    pl p y z = ⟪p, p⟫_ℝ * (⟪y, a⟫_ℝ * ⟪z, a⟫_ℝ + ⟪y, b⟫_ℝ * ⟪z, b⟫_ℝ) := by
  have h : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  unfold pl
  rw [A.inner hp y z, real_inner_self_eq_norm_sq]
  field_simp; ring

/-- **The signs read from the order** (057zd, section 3).  `a, b, p` is positively oriented; `y`, `z` are turned towards the pole.
Quadrant increment 0: `[y, z]` has the sign of the difference of the angles, and the projections are less than 90 degrees apart.
Increment 1: `[y, z]` is positive.  Increment 2: `[y, z]` is negative if the angle of `z` is larger, positive if it is smaller. -/
theorem order_signs (A : Axes p a b) (o : 0 < br p a b) (hy : 0 < ⟪p, y⟫_ℝ) (hz : 0 < ⟪p, z⟫_ℝ) (ny : ∀ r : ℝ, y ≠ r • p)
    (nz : ∀ r : ℝ, z ≠ r • p) :
    (quadrant p a b z = quadrant p a b y → SignType.sign (br p y z) = SignType.sign (angle p a b z - angle p a b y) ∧ 0 < pl p y z) ∧
    (quadrant p a b z = quadrant p a b y + 1 → 0 < br p y z ∧ SignType.sign (pl p y z) = SignType.sign (angle p a b y - angle p a b z)) ∧
    (quadrant p a b z = quadrant p a b y + 2 → SignType.sign (br p y z) = SignType.sign (angle p a b y - angle p a b z) ∧ pl p y z < 0) := by
  have hp := pole_ne hy
  have P := inner_self_pos hp
  have sy : QuadrantSwitches.side p y = 1 := by unfold QuadrantSwitches.side; exact ite_eq_right (not_lt.2 hy.le)
  have sz : QuadrantSwitches.side p z = 1 := by unfold QuadrantSwitches.side; exact ite_eq_right (not_lt.2 hz.le)
  have k := plane_signs (A.plane' hp ny) (A.plane' hp nz)
  rw [br_axes hp A, pl_axes hp A]
  unfold quadrant angle
  simp only [sy, sz, one_mul] at k ⊢
  obtain ⟨k0, k1, k2⟩ := k
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := k0 h
    exact ⟨by rw [sign_mul, sign_pos o, mul_one, h1], mul_pos P h2⟩
  · obtain ⟨h1, h2⟩ := k1 h
    exact ⟨mul_pos h1 o, by rw [sign_mul, sign_pos P, one_mul, h2]⟩
  · obtain ⟨h1, h2⟩ := k2 h
    exact ⟨by rw [sign_mul, sign_pos o, mul_one, h1], mul_neg_of_pos_of_neg P h2⟩

/-- **Ties.**  If angles are equal, any order of them may be used: where the bracket is not zero (for two different neighbours of one active
ray), the weak order already gives the sign of `order_signs`. -/
theorem order_signs_tie (A : Axes p a b) (o : 0 < br p a b) (hy : 0 < ⟪p, y⟫_ℝ) (hz : 0 < ⟪p, z⟫_ℝ) (ny : ∀ r : ℝ, y ≠ r • p)
    (nz : ∀ r : ℝ, z ≠ r • p) (n : br p y z ≠ 0) (le : angle p a b y ≤ angle p a b z) :
    (quadrant p a b z = quadrant p a b y → 0 < br p y z) ∧ (quadrant p a b z = quadrant p a b y + 2 → br p y z < 0) := by
  obtain ⟨h0, -, h2⟩ := order_signs A o hy hz ny nz
  constructor
  · intro q
    have h := (h0 q).1
    rcases le.eq_or_lt with e | l
    · rw [e, sub_self, sign_zero, sign_eq_zero_iff] at h; exact absurd h n
    · rw [sign_pos (sub_pos.2 l), sign_eq_one_iff] at h; exact h
  · intro q
    have h := (h2 q).1
    rcases le.eq_or_lt with e | l
    · rw [e, sub_self, sign_zero, sign_eq_zero_iff] at h; exact absurd h n
    · rw [sign_neg (sub_neg.2 l), sign_eq_neg_one_iff] at h; exact h

end ProjectedSigns
