import ExternalFifteen.Statement

/-!
# Signs from quadrants and ranks, and the sign of a path of three edges (101zj §4)
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched ExternalSeven
open Classical
namespace ExternalFifteen

/-! ### Two vectors in the plane -/

theorem polar {X Y X' Y' : ℝ} (n : ¬(X = 0 ∧ Y = 0)) (n' : ¬(X' = 0 ∧ Y' = 0)) : ∃ e k : ℝ, 0 < k ∧
    (residue X Y < residue X' Y' ↔ 0 < e) ∧ (residue X' Y' < residue X Y ↔ e < 0) ∧
    (quad X' Y' - quad X Y = 0 ∧ X * Y' - Y * X' = e ∧ X * X' + Y * Y' = k ∨
     quad X' Y' - quad X Y = 1 ∧ X * Y' - Y * X' = k ∧ X * X' + Y * Y' = -e ∨
     quad X' Y' - quad X Y = 2 ∧ X * Y' - Y * X' = -e ∧ X * X' + Y * Y' = -k ∨
     quad X' Y' - quad X Y = 3 ∧ X * Y' - Y * X' = -k ∧ X * X' + Y * Y' = e) := by
  obtain ⟨P, R, hP, hR, e, c⟩ := quad_form n
  obtain ⟨P', R', hP', hR', e', c'⟩ := quad_form n'
  refine ⟨P * R' - R * P', P * P' + R * R', by positivity, ?_, ?_, ?_⟩
  · rw [e, e', div_lt_div_iff₀ hP hP']; constructor <;> intro h <;> linarith
  · rw [e, e', div_lt_div_iff₀ hP' hP]; constructor <;> intro h <;> linarith
  · rcases c with ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ <;>
      rcases c' with ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ <;> rw [q, q'] <;>
      first
        | exact Or.inl ⟨by decide, by ring, by ring⟩
        | exact Or.inr (Or.inl ⟨by decide, by ring, by ring⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨by decide, by ring, by ring⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨by decide, by ring, by ring⟩))

variable {V : Type}

theorem cmp_lt {r : V → ℕ} {u w : V} (h : r u < r w) : cmp r u w = 1 := by
  unfold cmp; exact sign_pos (by omega)
theorem cmp_gt {r : V → ℕ} {u w : V} (h : r w < r u) : cmp r u w = -1 := by
  unfold cmp; exact sign_neg (by omega)

/-- **The signs read off are right**, if the ranks respect the order of the angles. -/
theorem read {X Y X' Y' : ℝ} (n : ¬(X = 0 ∧ Y = 0)) (n' : ¬(X' = 0 ∧ Y' = 0)) {q : V → ZMod 4} {r : V → ℕ} {u w : V}
    (qu : q u = quad X Y) (qw : q w = quad X' Y') (h1 : residue X Y < residue X' Y' → r u < r w)
    (h2 : residue X' Y' < residue X Y → r w < r u) :
    (X * Y' - Y * X' ≠ 0 → SignType.sign (X * Y' - Y * X') = area q r u w) ∧
    (X * X' + Y * Y' ≠ 0 → SignType.sign (X * X' + Y * Y') = dot q r u w) ∧
    (dot q r u w ≠ -1 → 0 ≤ X * X' + Y * Y') := by
  obtain ⟨e, k, hk, k1, k2, c⟩ := polar n n'
  have c1 : 0 < e → cmp r u w = 1 := fun h => cmp_lt (h1 (k1.2 h))
  have c2 : e < 0 → cmp r u w = -1 := fun h => cmp_gt (h2 (k2.2 h))
  have t1 : (1 : ZMod 4) ≠ 0 := by decide
  have t2 : (2 : ZMod 4) ≠ 0 := by decide
  have t3 : (2 : ZMod 4) ≠ 1 := by decide
  have t4 : (3 : ZMod 4) ≠ 0 := by decide
  have t5 : (3 : ZMod 4) ≠ 1 := by decide
  have t6 : (3 : ZMod 4) ≠ 2 := by decide
  unfold area dot
  rw [qu, qw]
  rcases c with ⟨d, a, b⟩ | ⟨d, a, b⟩ | ⟨d, a, b⟩ | ⟨d, a, b⟩ <;> rw [a, b, d] <;>
    simp only [t1, t2, t3, t4, t5, t6, ite_true, ite_false] <;>
    rcases lt_trichotomy e 0 with h | h | h
  all_goals first
    | (subst h; refine ⟨?_, ?_, ?_⟩ <;> intro g <;> first
        | exact absurd rfl g
        | exact absurd neg_zero g
        | exact sign_pos hk
        | exact sign_neg (neg_lt_zero.2 hk)
        | exact hk.le
        | exact absurd rfl g
        | simp)
    | (rw [c2 h]; refine ⟨fun _ => ?_, fun _ => ?_, fun g => ?_⟩ <;> first
        | exact sign_pos hk
        | exact sign_neg (neg_lt_zero.2 hk)
        | exact sign_neg h
        | (rw [neg_neg]; exact sign_pos (neg_pos.2 h))
        | exact hk.le
        | exact (neg_pos.2 h).le
        | exact absurd rfl g)
    | (rw [c1 h]; refine ⟨fun _ => ?_, fun _ => ?_, fun g => ?_⟩ <;> first
        | exact sign_pos hk
        | exact sign_neg (neg_lt_zero.2 hk)
        | exact sign_pos h
        | exact sign_neg (neg_lt_zero.2 h)
        | exact hk.le
        | exact h.le
        | exact absurd rfl g)

/-! ### Four vectors `a ⊥ y ⊥ z ⊥ b` -/

/-- **The determinant rule of §4**, in coordinates: `(a·b) y₃ z₃` is the product of the two areas. -/
theorem path_rule {a1 a2 a3 y1 y2 y3 z1 z2 z3 b1 b2 b3 : ℝ} (ay : a1 * y1 + a2 * y2 + a3 * y3 = 0)
    (yz : y1 * z1 + y2 * z2 + y3 * z3 = 0) (zb : z1 * b1 + z2 * b2 + z3 * b3 = 0) (y0 : y3 ≠ 0) (z0 : z3 ≠ 0) :
    (a1 * b1 + a2 * b2 + a3 * b3) * (y3 * z3) = (a1 * z2 - a2 * z1) * (y1 * b2 - y2 * b1) := by
  have hy : 0 < y1 ^ 2 + y2 ^ 2 + y3 ^ 2 := by positivity
  have hz : 0 < z1 ^ 2 + z2 ^ 2 + z3 ^ 2 := by positivity
  let d := a1 * (z2 * y3 - z3 * y2) - a2 * (z1 * y3 - z3 * y1) + a3 * (z1 * y2 - z2 * y1)
  let d' := y1 * (b2 * z3 - b3 * z2) - y2 * (b1 * z3 - b3 * z1) + y3 * (b1 * z2 - b2 * z1)
  have h1 : (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) * (a1 * z2 - a2 * z1) = d * y3 := by
    simp only [d]; linear_combination (y1 * z2 - y2 * z1) * ay - (y1 * a2 - y2 * a1) * yz
  have h2 : (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) * (y1 * b2 - y2 * b1) = d' * z3 := by
    simp only [d']; linear_combination (z1 * b2 - z2 * b1) * yz - (z1 * y2 - z2 * y1) * zb
  have h3 : d * d' = (a1 * b1 + a2 * b2 + a3 * b3) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) := by
    have g : d * d' = (a1 * y1 + a2 * y2 + a3 * y3) * ((z1 * b1 + z2 * b2 + z3 * b3) * (y1 * z1 + y2 * z2 + y3 * z3) -
          (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) * (y1 * b1 + y2 * b2 + y3 * b3)) -
        (a1 * b1 + a2 * b2 + a3 * b3) * ((y1 * z1 + y2 * z2 + y3 * z3) * (y1 * z1 + y2 * z2 + y3 * z3) -
          (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)) +
        (a1 * z1 + a2 * z2 + a3 * z3) * ((y1 * z1 + y2 * z2 + y3 * z3) * (y1 * b1 + y2 * b2 + y3 * b3) -
          (z1 * b1 + z2 * b2 + z3 * b3) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)) := by
      simp only [d, d']; ring
    rw [g, ay, yz, zb]; ring
  have h4 : (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) ≠ 0 := by positivity
  refine mul_left_cancel₀ h4 ?_
  linear_combination (-(z1 ^ 2 + z2 ^ 2 + z3 ^ 2) * (y1 * b2 - y2 * b1)) * h1 - d * y3 * h2 - y3 * z3 * h3

/-! ### The rays -/

variable [Fintype V] {x : V → E} {p a b : E}

theorem up_inner (u w : V) : ⟪up x p u, up x p w⟫_ℝ = side p (x u) * side p (x w) * ⟪x u, x w⟫_ℝ := by
  unfold up; rw [real_inner_smul_left, real_inner_smul_right]; ring

theorem up_orth {u w : V} (o : Orth x u w) : ⟪up x p u, up x p w⟫_ℝ = 0 := by
  have o : ⟪x u, x w⟫_ℝ = 0 := o
  rw [up_inner, o, mul_zero]

theorem orth_of_up {u w : V} (o : ⟪up x p u, up x p w⟫_ℝ = 0) : Orth x u w := by
  rw [up_inner] at o
  exact (mul_eq_zero.1 o).resolve_left (mul_ne_zero (side_ne _ _) (side_ne _ _))

theorem up_pos {u : V} (h : Active x p u) : 0 < ⟪p, up x p u⟫_ℝ := by
  unfold up; rw [real_inner_smul_right]; exact side_pos h.1

/-- Coordinates of the projection. -/
theorem up_a (u : V) (c : E) : ⟪up x p u, c⟫_ℝ = side p (x u) * ⟪x u, c⟫_ℝ := by
  unfold up; rw [real_inner_smul_left]

theorem plane_ne (hx : IsRays x) (hp : p ≠ 0) (no : Absent x p) (A : Axes p a b) (u : V) :
    ¬(⟪up x p u, a⟫_ℝ = 0 ∧ ⟪up x p u, b⟫_ℝ = 0) := by
  rw [up_a, up_a]; exact A.plane' hp (no u)

/-- The area of the projections of `a`, `z` is not 0 if they have a common active perpendicular ray. -/
theorem area_ne (hx : IsRays x) (hp : p ≠ 0) (no : Absent x p) (A : Axes p a b) {u y z : V} (hy : Active x p y)
    (o : Orth x u y) (o' : Orth x y z) (n : u ≠ z) :
    ⟪up x p u, a⟫_ℝ * ⟪up x p z, b⟫_ℝ - ⟪up x p u, b⟫_ℝ * ⟪up x p z, a⟫_ℝ ≠ 0 := by
  intro h0
  -- a combination of the two vectors is on the line of `p` and at a right angle to `y`, so it is 0
  have key : ∀ s t : ℝ, s * ⟪up x p u, a⟫_ℝ + t * ⟪up x p z, a⟫_ℝ = 0 → s * ⟪up x p u, b⟫_ℝ + t * ⟪up x p z, b⟫_ℝ = 0 →
      s • up x p u + t • up x p z = 0 := by
    intro s t h1 h2
    have o1 := up_orth (p := p) o
    have o2 := up_orth (p := p) (osymm o')
    have hw : ⟪s • up x p u + t • up x p z, up x p y⟫_ℝ = 0 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, o1, o2]; ring
    have ka : ⟪s • up x p u + t • up x p z, a⟫_ℝ = 0 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; exact h1
    have kb : ⟪s • up x p u + t • up x p z, b⟫_ℝ = 0 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; exact h2
    rw [A.inner hp, ka, kb] at hw
    have kp : ⟪p, s • up x p u + t • up x p z⟫_ℝ = 0 := by
      have := (up_pos hy).ne'
      have h3 : (‖p‖⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.2 hp))
      have hw : (‖p‖⁻¹) ^ 2 * (⟪p, s • up x p u + t • up x p z⟫_ℝ * ⟪p, up x p y⟫_ℝ) = 0 := by linarith
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hw).resolve_left h3)).resolve_right this
    rw [← inner_self_eq_zero (𝕜 := ℝ), A.inner hp, ka, kb, kp]; ring
  have par : ∀ s t : ℝ, s ≠ 0 → s • up x p u + t • up x p z = 0 → False := by
    intro s t s0 h
    unfold up at h
    rw [smul_smul, smul_smul] at h
    have c0 : s * side p (x u) ≠ 0 := mul_ne_zero s0 (side_ne _ _)
    refine hx.not_parallel z u n.symm (-((s * side p (x u))⁻¹ * (t * side p (x z)))) ?_
    have := congrArg (fun v => (s * side p (x u))⁻¹ • v) h
    simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ c0, one_smul] at this
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
  have nz := plane_ne hx hp no A z
  by_cases c : ⟪up x p z, a⟫_ℝ = 0
  · have c' : ⟪up x p z, b⟫_ℝ ≠ 0 := fun h => nz ⟨c, h⟩
    exact par _ (-⟪up x p u, b⟫_ℝ) c' (key _ _ (by linarith) (by ring))
  · exact par _ (-⟪up x p u, a⟫_ℝ) c (key _ _ (by ring) (by linarith))

/-- The sign of the path of three edges, from the real areas. -/
theorem path_sign (hp : p ≠ 0) (A : Axes p a b) {u y z w : V} (hy : Active x p y) (hz : Active x p z)
    (o1 : Orth x u y) (o2 : Orth x y z) (o3 : Orth x z w) :
    SignType.sign ⟪up x p u, up x p w⟫_ℝ =
      SignType.sign (⟪up x p u, a⟫_ℝ * ⟪up x p z, b⟫_ℝ - ⟪up x p u, b⟫_ℝ * ⟪up x p z, a⟫_ℝ) *
      SignType.sign (⟪up x p y, a⟫_ℝ * ⟪up x p w, b⟫_ℝ - ⟪up x p y, b⟫_ℝ * ⟪up x p w, a⟫_ℝ) := by
  have i : 0 < ‖p‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hp)
  have y3 : 0 < ‖p‖⁻¹ * ⟪p, up x p y⟫_ℝ := mul_pos i (up_pos hy)
  have z3 : 0 < ‖p‖⁻¹ * ⟪p, up x p z⟫_ℝ := mul_pos i (up_pos hz)
  have e : ∀ v w : V, ⟪up x p v, up x p w⟫_ℝ = ⟪up x p v, a⟫_ℝ * ⟪up x p w, a⟫_ℝ + ⟪up x p v, b⟫_ℝ * ⟪up x p w, b⟫_ℝ +
      (‖p‖⁻¹ * ⟪p, up x p v⟫_ℝ) * (‖p‖⁻¹ * ⟪p, up x p w⟫_ℝ) := fun v w => by rw [A.inner hp]; ring
  have h := path_rule ((e _ _).symm.trans (up_orth (p := p) o1)) ((e _ _).symm.trans (up_orth (p := p) o2))
    ((e _ _).symm.trans (up_orth (p := p) o3)) y3.ne' z3.ne'
  rw [← e] at h
  rw [← sign_mul, ← h, sign_mul, sign_pos (mul_pos y3 z3), mul_one]

end ExternalFifteen
