import FifthNeighbour.TwoLines

/-! Section 1: the two groups in coordinates. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

namespace FifthNeighbour

/-- `i` quarter-turns of the plane. -/
def rot (i : ZMod 4) (z : ℝ × ℝ) : ℝ × ℝ :=
  if i = 0 then z else if i = 1 then (-z.2, z.1) else if i = 2 then (-z.1, -z.2) else (z.2, -z.1)

theorem rot0 (z : ℝ × ℝ) : rot 0 z = z := rfl
theorem rot1 (z : ℝ × ℝ) : rot 1 z = (-z.2, z.1) := rfl
theorem rot2 (z : ℝ × ℝ) : rot 2 z = (-z.1, -z.2) := rfl
theorem rot3 (z : ℝ × ℝ) : rot 3 z = (z.2, -z.1) := rfl

theorem four (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- The slope of a ray from its quadrant and its angle modulo 90 degrees. -/
theorem slope_form (hp : p ≠ 0) (X : Axes p a b) {y : E} (h : ⟪p, y⟫_ℝ ≠ 0) (h' : ∀ r : ℝ, y ≠ r • p) :
    0 ≤ angle p a b y ∧ ∃ P : ℝ, 0 < P ∧ slope p a b y = rot (quadrant p a b y) (P, angle p a b y * P) := by
  obtain ⟨P, R, hP, hR, e, c⟩ := quad_form (X.plane' hp h')
  have s := side_pos h
  have s1 := side_ne p y
  have q : 0 < side p y * ⟪y, ‖p‖⁻¹ • p⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_comm]
    have := inv_pos.2 (norm_pos_iff.2 hp)
    have := mul_pos this s
    linarith
  have e' : angle p a b y = R / P := e
  refine ⟨by rw [e']; positivity, P / (side p y * ⟪y, ‖p‖⁻¹ • p⟫_ℝ), by positivity, ?_⟩
  have k : slope p a b y = (side p y * ⟪y, a⟫_ℝ / (side p y * ⟪y, ‖p‖⁻¹ • p⟫_ℝ), side p y * ⟪y, b⟫_ℝ / (side p y * ⟪y, ‖p‖⁻¹ • p⟫_ℝ)) := by
    unfold slope; rw [mul_div_mul_left _ _ s1, mul_div_mul_left _ _ s1]
  have r : R / P * (P / (side p y * ⟪y, ‖p‖⁻¹ • p⟫_ℝ)) = R / (side p y * ⟪y, ‖p‖⁻¹ • p⟫_ℝ) := by
    field_simp
  rw [k, e', r]
  generalize side p y * ⟪y, ‖p‖⁻¹ • p⟫_ℝ = l
  have qd : quadrant p a b y = quad (side p y * ⟪y, a⟫_ℝ) (side p y * ⟪y, b⟫_ℝ) := rfl
  rw [qd]
  rcases c with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> rw [h, h1, h2]
  · rw [rot0]
  · rw [rot1]; simp only [neg_div]
  · rw [rot2]; simp only [neg_div]
  · rw [rot3]; simp only [neg_div]

/-- **The four members of the group of a ray in `t - 3` untouched bases**, one in each quadrant; every untouched base has one of
them. -/
theorem four_of (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) {u : V}
    (hu : mult x T p u + 3 = (untouched x T p).card) : ∃ W : ZMod 4 → V, (∀ i, SameGroup x p u (W i)) ∧
      (∀ i, quadrant p a b (x (W i)) = i) ∧ W (quadrant p a b (x u)) = u ∧
      (∀ i, i ≠ quadrant p a b (x u) → mult x T p (W i) = 1) ∧ ∀ t ∈ untouched x T p, ∃ i, W i ∈ t := by
  have h4 := four_le hx hT hp hB
  have ha := mult_active hx hT (by omega : mult x T p u ≠ 0)
  obtain ⟨w0, w1, w2, w3⟩ := weights_top hx hT hp hB X hu
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, all⟩ := top_structure hx hT hp hB hu
  have one : ∀ i, i ≠ quadrant p a b (x u) → weight x T p a b u i = 1 := by
    intro i hi
    have c : ∀ q r : ZMod 4, r ≠ q → r = q + 1 ∨ r = q + 2 ∨ r = q + 3 := by decide
    rcases c _ _ hi with e | e | e <;> rw [e] <;> assumption
  have pick : ∀ i, ∃ y, SameGroup x p u y ∧ quadrant p a b (x y) = i ∧ (i = quadrant p a b (x u) → y = u) ∧
      (i ≠ quadrant p a b (x u) → mult x T p y = 1) ∧
      ∀ w, SameGroup x p u w → quadrant p a b (x w) = i → mult x T p w ≠ 0 → w = y := by
    intro i
    by_cases hi : i = quadrant p a b (x u)
    · refine ⟨u, SameGroup.refl ha, hi.symm, fun _ => rfl, fun n => absurd hi n, fun w hw e' h1 => ?_⟩
      by_contra n
      have := two_le_weight (T := T) hw (SameGroup.refl ha) n (e'.trans hi)
      rw [e', hi, w0] at this
      omega
    · have hj := one i hi
      obtain ⟨y, hy, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← weight, hj]; norm_num :
        ∑ w with SameGroup x p u w ∧ quadrant p a b (x w) = i, mult x T p w ≠ 0)
      obtain ⟨-, s, e⟩ := Finset.mem_filter.1 hy
      have le := le_weight (T := T) (a := a) (b := b) s
      rw [e, hj] at le
      refine ⟨y, s, e, fun h => absurd h hi, fun _ => by omega, fun w hw e' h1 => ?_⟩
      by_contra n
      have := two_le_weight (T := T) hw s n (e'.trans e.symm)
      rw [e', hj] at this
      omega
  choose W W1 W2 W3 W4 W5 using pick
  refine ⟨W, W1, W2, W3 _ rfl, W4, fun t ht => ?_⟩
  obtain ⟨w, hw, s⟩ := all t ht
  exact ⟨_, W5 _ w s rfl (Finset.card_ne_zero.2 ⟨t, Finset.mem_filter.2 ⟨ht, hw⟩⟩) ▸ hw⟩

/-- Axes with a given active ray in the direction of the first one. -/
theorem axes_at (hp : p ≠ 0) {u : V} (hu : Active x p u) : ∃ a b, Axes p a b ∧ quadrant p a b (x u) = 0 ∧ angle p a b (x u) = 0 := by
  obtain ⟨a, b, X⟩ := exists_axes hp
  have n := X.plane' hp hu.2
  set c := side p (x u) * ⟪x u, a⟫_ℝ
  set d := side p (x u) * ⟪x u, b⟫_ℝ
  have pos : 0 < c ^ 2 + d ^ 2 := by
    rcases not_and_or.1 n with h | h
    · have := sq_nonneg d; have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; linarith
    · have := sq_nonneg c; have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; linarith
  set l := √(c ^ 2 + d ^ 2)
  have l0 : 0 < l := Real.sqrt_pos.2 pos
  have l2 : l * l = c ^ 2 + d ^ 2 := Real.mul_self_sqrt pos.le
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, X.norm_a]; norm_num
  have bb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, X.norm_b]; norm_num
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact X.ab
  have unit : ∀ z : E, ⟪z, z⟫_ℝ = 1 → ‖z‖ = 1 := fun z h => by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have cd : (c / l) * (c / l) + (d / l) * (d / l) = 1 := by field_simp; linarith
  refine ⟨(c / l) • a + (d / l) • b, (-(d / l)) • a + (c / l) • b, ⟨unit _ ?_, unit _ ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, bb, ba, X.ab]; linarith
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, bb, ba, X.ab]; linarith
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, bb, ba, X.ab]; ring
  · simp only [inner_add_right, real_inner_smul_right, X.pa, X.pb]; ring
  · simp only [inner_add_right, real_inner_smul_right, X.pa, X.pb]; ring
  · have e1 : side p (x u) * ⟪x u, (c / l) • a + (d / l) • b⟫_ℝ = l := by
      simp only [inner_add_right, real_inner_smul_right]
      have : (c / l) * c + (d / l) * d = l := by field_simp; linarith
      linear_combination this
    have e2 : side p (x u) * ⟪x u, (-(d / l)) • a + (c / l) • b⟫_ℝ = 0 := by
      simp only [inner_add_right, real_inner_smul_right]
      linear_combination (-(d / l)) * (rfl : c = c) + (0 : ℝ) * l2
    have q : quad l 0 = 0 := by simp [quad, l0]
    unfold quadrant angle
    rw [e1, e2]
    exact ⟨q, by simp [residue, q]⟩

end FifthNeighbour
