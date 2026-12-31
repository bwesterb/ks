import Hinges.Vector

/-! # Section 2 of 079: a point for each edge and a line for each ray -/

open Matrix

namespace Hinges

variable {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {x : V → Fin 3 → F}
  {D : Derivation ℤ F F}

theorem rot_unique {a b p q : Fin 3 → F} (h1 : p ⨯₃ a = q ⨯₃ a) (h2 : p ⨯₃ b = q ⨯₃ b) (hab : a ⨯₃ b ≠ 0) :
    p = q :=
  sub_eq_zero.1 (eq_zero_of_cross (a := a) (b := b) (by rw [map_sub, LinearMap.sub_apply, h1, sub_self])
    (by rw [map_sub, LinearMap.sub_apply, h2, sub_self]) hab)

theorem rot_cross {a b p : Fin 3 → F} (ha : Dv D a = p ⨯₃ a) (hb : Dv D b = p ⨯₃ b) :
    Dv D (a ⨯₃ b) = p ⨯₃ (a ⨯₃ b) := by
  rw [Dv_cross, ha, hb, leibniz_cross p a b]

theorem rot_smul {a p : Fin 3 → F} {s : F} (hs : D s = 0) (ha : Dv D a = p ⨯₃ a) :
    Dv D (s • a) = p ⨯₃ (s • a) := by
  rw [Dv_smul, hs, zero_smul, zero_add, ha, map_smul]

theorem adj_cross (hu : UnitRays x) {v w : V} (h : (perp x).Adj v w) : x v ⨯₃ x w ≠ 0 := by
  intro h0
  have := cross_norm (x v) (x w)
  rw [h0, hu v, hu w, h.2] at this
  simp at this

theorem vel_spec (hu : UnitRays x) {v w : V} (h : (perp x).Adj v w) : IsVel x D v w (vel x D v w) := by
  have h1 := dot_Dv_self D (hu v)
  have h2 := dot_Dv_self D (hu w)
  have h3 : Dv D (x v) ⬝ᵥ x w + x v ⬝ᵥ Dv D (x w) = 0 := by rw [← D_dot, h.2]; simp
  obtain ⟨e1, e2⟩ := rot_exists (hu v) (hu w) h.2 h1 h2 h3
  exact ⟨e1.symm, e2.symm⟩

theorem isVel_unique (hu : UnitRays x) {v w : V} (h : (perp x).Adj v w) {p q : Fin 3 → F}
    (hp : IsVel x D v w p) (hq : IsVel x D v w q) : p = q :=
  rot_unique (hp.1.symm.trans hq.1) (hp.2.symm.trans hq.2) (adj_cross hu h)

theorem vel_eq (hu : UnitRays x) {v w : V} (h : (perp x).Adj v w) {p : Fin 3 → F}
    (h1 : Dv D (x v) = p ⨯₃ x v) (h2 : Dv D (x w) = p ⨯₃ x w) : vel x D v w = p :=
  isVel_unique hu h (vel_spec hu h) ⟨h1, h2⟩

theorem vel_symm (hu : UnitRays x) {v w : V} (h : (perp x).Adj v w) : vel x D v w = vel x D w v :=
  vel_eq hu h (vel_spec hu h.symm).2 (vel_spec hu h.symm).1

theorem velocity : VelocityTheorem := by
  intro F V _ _ _ x D hu v w h
  exact ⟨vel_spec hu h, fun p hp => isVel_unique hu h hp (vel_spec hu h)⟩

/-- A constant whose square is one. -/
theorem D_of_sq {s : F} (h : s * s = 1) : D s = 0 := by
  have := congrArg D h
  have h1 : D (1 : F) = 0 := by simp
  rw [Derivation.leibniz, smul_eq_mul, h1] at this
  have hs : s ≠ 0 := by rintro rfl; simp at h
  have : (2 * s) * D s = 0 := by linear_combination this
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' (mul_ne_zero two_ne_zero hs)
  · exact h'

/-- The third ray of a base is moved by the angular velocity of the edge between the other two. -/
theorem third (hu : UnitRays x) {u v w : V} (huv : (perp x).Adj u v) (hvw : (perp x).Adj v w)
    (huw : (perp x).Adj u w) : Dv D (x w) = vel x D u v ⨯₃ x w := by
  have e := frame (hu u) (hu v) huv.2 (x w)
  rw [dotProduct_comm (x w) (x u), huw.2, dotProduct_comm (x w) (x v), hvw.2, zero_smul, zero_smul, zero_add,
    zero_add] at e
  have hs : (x w ⬝ᵥ (x u ⨯₃ x v)) * (x w ⬝ᵥ (x u ⨯₃ x v)) = 1 := by
    have h1 := hu w
    have h2 : (x u ⨯₃ x v) ⬝ᵥ (x u ⨯₃ x v) = 1 := by rw [cross_norm, hu u, hu v, huv.2]; ring
    rw [e, smul_dotProduct, dotProduct_smul, h2] at h1
    simpa using h1
  have := rot_smul (D_of_sq (D := D) hs) (rot_cross (vel_spec (D := D) hu huv).1 (vel_spec hu huv).2)
  rw [← e] at this
  exact this

theorem base : BaseTheorem := by
  intro F V _ _ _ x D hu u v w huv hvw huw
  exact ⟨(vel_eq hu hvw (vel_spec hu huv).2 (third hu huv hvw huw)).symm,
    (vel_eq hu huw (vel_spec hu huv).1 (third hu huv hvw huw)).symm⟩

/-! ### The line at a ray -/

theorem line_formula (hu : UnitRays x) {v y z : V} (hy : (perp x).Adj v y) (hz : (perp x).Adj v z) :
    D (x y ⬝ᵥ x z) = (vel x D v y - vel x D v z) ⬝ᵥ (x y ⨯₃ x z) := by
  rw [D_dot, (vel_spec (D := D) hu hy).2, (vel_spec (D := D) hu hz).2, cross_dot (vel x D v y) (x y) (x z),
    dot_cross (vel x D v z) (x y) (x z), sub_dotProduct]
  ring

theorem line_diff (hu : UnitRays x) {v y z : V} (hy : (perp x).Adj v y) (hz : (perp x).Adj v z) :
    vel x D v y - vel x D v z = (x v ⬝ᵥ (vel x D v y - vel x D v z)) • x v := by
  apply eq_smul_of_cross (hu v)
  rw [cross_swap, map_sub, LinearMap.sub_apply, ← (vel_spec (D := D) hu hy).1, ← (vel_spec (D := D) hu hz).1,
    sub_self, neg_zero]

theorem line_cross (hu : UnitRays x) {v y z : V} (hy : (perp x).Adj v y) (hz : (perp x).Adj v z) :
    x y ⨯₃ x z = (x v ⬝ᵥ (x y ⨯₃ x z)) • x v := by
  apply eq_smul_of_cross (hu v)
  rw [bac, hy.2, hz.2]; simp

theorem line : LineTheorem := by
  intro F V _ _ _ x D hu v y z hy hz
  exact ⟨line_formula hu hy hz, ⟨_, line_diff hu hy hz⟩, ⟨_, line_cross hu hy hz⟩⟩

theorem hinge_iff (hu : UnitRays x) (hd : Distinct x) (v : V) : Hinge x D v ↔
    ∃ y z, (perp x).Adj v y ∧ (perp x).Adj v z ∧ vel x D v y ≠ vel x D v z := by
  constructor
  · rintro ⟨y, z, hy, hz, h⟩
    refine ⟨y, z, hy, hz, fun e => h ?_⟩
    rw [line_formula hu hy hz, e, sub_self, zero_dotProduct]
  · rintro ⟨y, z, hy, hz, h⟩
    refine ⟨y, z, hy, hz, fun e => ?_⟩
    rw [line_formula hu hy hz, line_diff hu hy hz, line_cross hu hy hz, smul_dotProduct, dotProduct_smul, hu v,
      smul_eq_mul, smul_eq_mul, mul_one] at e
    rcases mul_eq_zero.1 e with e | e
    · apply h
      have := line_diff (D := D) hu hy hz
      rw [e, zero_smul] at this
      exact sub_eq_zero.1 this
    · have hc := line_cross hu hy hz
      rw [e, zero_smul] at hc
      by_cases hyz : y = z
      · exact h (hyz ▸ rfl)
      · exact hd y z hyz hc

theorem hinge : HingeTheorem := by
  intro F V _ _ _ x D hu hd v
  exact hinge_iff hu hd v

end Hinges
