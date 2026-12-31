import Hinges.Main

/-! # Section 1 of 079b, "If A is the large side then h = 8": the calculation in the gadget of Clifton -/

open Matrix Hinges

namespace EightHinges

variable {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {x : V → Fin 3 → F}
  {D : Derivation ℤ F F}

/-- **The situation of the calculation.**  `A` is a velocity; `p`, `q` lie in its block and are not at a right angle; the two
bases `r, u, v` and `y, w, z` (`r` is the ray `x` of the text) lie outside the block, `r ⊥ y`, `p ⊥ u, w`, `q ⊥ v, z`. -/
structure Small (x : V → Fin 3 → F) (D : Derivation ℤ F F) (A : Fin 3 → F) (p q r u v y w z : V) : Prop where
  pA : p ∈ Block x D A
  qA : q ∈ Block x D A
  out : ∀ s, s = r ∨ s = u ∨ s = v ∨ s = y ∨ s = w ∨ s = z → s ∉ Block x D A
  ru : (perp x).Adj r u
  rv : (perp x).Adj r v
  uv : (perp x).Adj u v
  yw : (perp x).Adj y w
  yz : (perp x).Adj y z
  wz : (perp x).Adj w z
  ry : (perp x).Adj r y
  pu : (perp x).Adj p u
  pw : (perp x).Adj p w
  qv : (perp x).Adj q v
  qz : (perp x).Adj q z
  pq : x p ⬝ᵥ x q ≠ 0

variable {A : Fin 3 → F} {p q r u v y w z : V}

/-- The marks exchanged. -/
theorem Small.marks (h : Small x D A p q r u v y w z) : Small x D A q p r v u y z w :=
  ⟨h.qA, h.pA, fun s hs => h.out s (by tauto), h.rv, h.ru, h.uv.symm, h.yz, h.yw, h.wz.symm, h.ry, h.qv, h.qz, h.pu, h.pw,
    by rw [dotProduct_comm]; exact h.pq⟩

/-- The bases exchanged. -/
theorem Small.bases (h : Small x D A p q r u v y w z) : Small x D A p q y w z r u v :=
  ⟨h.pA, h.qA, fun s hs => h.out s (by tauto), h.yw, h.yz, h.wz, h.ru, h.rv, h.uv, h.ry.symm, h.pw, h.pu, h.qz, h.qv, h.pq⟩

/-- In a base `a, b, c` the vector `a × b` is a nonzero multiple of `c`. -/
theorem third_dir {a b c : Fin 3 → F} (hc : c ⬝ᵥ c = 1) (ac : a ⬝ᵥ c = 0) (bc : b ⬝ᵥ c = 0) (ab : a ⨯₃ b ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ a ⨯₃ b = s • c := by
  have e := cross_par (n := c) (u := a) (w := b) (by rw [dotProduct_comm]; exact ac) (by rw [dotProduct_comm]; exact bc)
  rw [hc, one_smul] at e
  exact ⟨_, fun h => ab (by rw [e, h, zero_smul]), e⟩

theorem perp_third {a b c n : Fin 3 → F} (hc : c ⬝ᵥ c = 1) (ac : a ⬝ᵥ c = 0) (bc : b ⬝ᵥ c = 0) (ab : a ⨯₃ b ≠ 0) :
    n ⬝ᵥ (a ⨯₃ b) = 0 ↔ n ⬝ᵥ c = 0 := by
  obtain ⟨s, hs, e⟩ := third_dir hc ac bc ab
  rw [e, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right hs]

/-- Two vectors moved by `A` and `W` with a constant inner product. -/
theorem relative {a b A W : Fin 3 → F} (ha : Dv D a = A ⨯₃ a) (hb : Dv D b = W ⨯₃ b) (h : D (a ⬝ᵥ b) = 0) :
    (W - A) ⬝ᵥ (a ⨯₃ b) = 0 := by
  rw [D_dot, ha, hb, cross_dot A a b, dot_cross W a b] at h
  rw [sub_dotProduct]; linear_combination -h

theorem ne_of_block {a b : V} (ha : a ∈ Block x D A) (hb : b ∉ Block x D A) : a ≠ b := fun e => hb (e ▸ ha)

/-- **The rays `u` (and `v`, `w`, `z`) are hinges.** -/
theorem Small.hinge_u (h : Small x D A p q r u v y w z) (hu : UnitRays x) (hd : Distinct x) : Hinge x D u := by
  by_contra nh
  rw [hinge_iff hu hd] at nh
  push Not at nh
  set W := vel x D r u with hW
  have e1 : vel x D p u = W := by
    rw [vel_symm hu h.pu, hW, vel_symm hu h.ru]
    exact nh p r h.pu.symm h.ru.symm
  have WA : W ≠ A := fun e => h.out r (by tauto) ⟨u, h.ru, e⟩
  obtain ⟨p', hp', ep⟩ := h.pA
  have par := line_diff (D := D) hu h.pu hp'
  rw [e1, ep] at par
  have k := relative (block_rot hu h.qA) (third hu h.ru h.uv h.rv) (by rw [h.qv.2]; simp)
  rw [← hW, par, smul_dotProduct, smul_eq_mul] at k
  have c0 : x p ⬝ᵥ (W - A) ≠ 0 := fun e => WA (by rw [e, zero_smul] at par; exact sub_eq_zero.1 par)
  have k := (mul_eq_zero.1 k).resolve_left c0
  -- `u ⊥ q`
  have uq : x q ⬝ᵥ x u = 0 := by
    refine (perp_third (hu u) h.pu.2 h.uv.symm.2 (hd p v (ne_of_block h.pA (h.out v (by tauto))))).1 ?_
    have e : x q ⬝ᵥ (x p ⨯₃ x v) = -(x p ⬝ᵥ (x q ⨯₃ x v)) := by
      simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [e, k, neg_zero]
  -- so `q` is the ray `r`
  obtain ⟨s, hs, e⟩ := third_dir (hu r) h.ru.symm.2 h.rv.symm.2 (adj_cross hu h.uv)
  have : x q ⨯₃ (x u ⨯₃ x v) = 0 := by rw [bac, h.qv.2, uq]; simp
  rw [e, map_smul] at this
  exact hd q r (ne_of_block h.qA (h.out r (by tauto))) ((smul_eq_zero.1 this).resolve_left hs)

/-- Expansion of an inner product in a base. -/
theorem expand (hu : UnitRays x) {a b c : V} (ab : (perp x).Adj a b) (ac : (perp x).Adj a c) (bc : (perp x).Adj b c)
    (n m : Fin 3 → F) : n ⬝ᵥ m = (n ⬝ᵥ x a) * (m ⬝ᵥ x a) + (n ⬝ᵥ x b) * (m ⬝ᵥ x b) + (n ⬝ᵥ x c) * (m ⬝ᵥ x c) := by
  obtain ⟨s, -, e⟩ := third_dir (hu c) ac.2 bc.2 (adj_cross hu ab)
  have ss : s * s = 1 := by
    have h1 : (x a ⨯₃ x b) ⬝ᵥ (x a ⨯₃ x b) = 1 := by rw [cross_norm, hu a, hu b, ab.2]; ring
    rw [e, smul_dotProduct, dotProduct_smul, hu c] at h1; simpa using h1
  have f := frame (hu a) (hu b) ab.2 m
  conv_lhs => rw [f, e]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  linear_combination (n ⬝ᵥ x c) * (m ⬝ᵥ x c) * ss

/-- Two numbers with constant product, bound by `ab = c (1 - a)(1 - b)` with a constant `c ≠ 0`, are constant. -/
theorem both_const {a b c : F} (hab : D (a * b) = 0) (hc : D c = 0) (c0 : c ≠ 0) (a0 : a ≠ 0) (e : a * b = c * ((1 - a) * (1 - b))) :
    D a = 0 := by
  have h1 : D (1 : F) = 0 := by simp
  have e' := congrArg D e
  simp only [Derivation.leibniz, map_sub, smul_eq_mul, h1, hc] at e' hab
  have s : D a + D b = 0 := by
    have : c * (D a + D b) = 0 := by linear_combination c * hab - hab + e'
    exact (mul_eq_zero.1 this).resolve_left c0
  have : (b - a) * D a = 0 := by linear_combination hab - a * s
  rcases mul_eq_zero.1 this with h | h
  · have : b = a := sub_eq_zero.1 h
    rw [this] at s; linarith
  · exact h

theorem const_of_sq {a : F} (a0 : a ≠ 0) (h : D (a * a) = 0) : D a = 0 := by
  rw [Derivation.leibniz, smul_eq_mul] at h
  have : (2 * a) * D a = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero a0)

/-- **The ray `r` (and `y`) is a hinge.** -/
theorem Small.hinge_r (h : Small x D A p q r u v y w z) (hu : UnitRays x) (hd : Distinct x) : Hinge x D r := by
  by_contra nh
  rw [hinge_iff hu hd] at nh
  push Not at nh
  set W := vel x D r u with hW
  have WA : W - A ≠ 0 := fun e => h.out r (by tauto) ⟨u, h.ru, sub_eq_zero.1 e⟩
  have mr : Dv D (x r) = W ⨯₃ x r := (vel_spec hu h.ru).1
  have mu : Dv D (x u) = W ⨯₃ x u := (vel_spec hu h.ru).2
  have mv : Dv D (x v) = W ⨯₃ x v := third hu h.ru h.uv h.rv
  have my : Dv D (x y) = W ⨯₃ x y := by rw [hW, nh u y h.ru h.ry]; exact (vel_spec hu h.ry).2
  have mp := block_rot hu h.pA
  have mq := block_rot hu h.qA
  -- the expansions
  have e1 := expand hu h.ru h.rv h.uv (x p) (x q)
  have e2 := expand hu h.yw h.yz h.wz (x p) (x q)
  have e3 := expand hu h.ru h.rv h.uv (x p) (x y)
  have e4 := expand hu h.ru h.rv h.uv (x q) (x y)
  have e5 := expand hu h.ru h.rv h.uv (x p) (x p)
  have e6 := expand hu h.ru h.rv h.uv (x q) (x q)
  rw [h.pu.2, h.qv.2] at e1
  rw [h.pw.2, h.qz.2] at e2
  rw [h.pu.2, h.ry.symm.2] at e3
  rw [h.qv.2, h.ry.symm.2] at e4
  rw [h.pu.2, hu p] at e5
  rw [h.qv.2, hu q] at e6
  set P := x p ⬝ᵥ x r
  set Q := x q ⬝ᵥ x r
  set β := x p ⬝ᵥ x v
  set γ := x q ⬝ᵥ x u
  have cs := D_dot_rot D my mu
  have ct := D_dot_rot D my mv
  have cpq := D_dot_rot D mp mq
  set s := x y ⬝ᵥ x u
  set t := x y ⬝ᵥ x v
  have n0 := h.pq
  have k1 : x p ⬝ᵥ x q = P * Q := by rw [e1]; ring
  have k2 : x p ⬝ᵥ x q = (s * t) * (β * γ) := by rw [e2, e3, e4]; ring
  have P0 : P ≠ 0 := fun e => n0 (by rw [k1, e, zero_mul])
  have Q0 : Q ≠ 0 := fun e => n0 (by rw [k1, e, mul_zero])
  have st0 : s * t ≠ 0 := fun e => n0 (by rw [k2, e, zero_mul])
  have β0 : β ≠ 0 := fun e => n0 (by rw [k2, e]; ring)
  have γ0 : γ ≠ 0 := fun e => n0 (by rw [k2, e]; ring)
  have cPQ : D ((P * P) * (Q * Q)) = 0 := by
    have : (P * P) * (Q * Q) = (x p ⬝ᵥ x q) * (x p ⬝ᵥ x q) := by rw [k1]; ring
    rw [this, Derivation.leibniz, cpq]; simp
  have cst : D ((s * t) * (s * t)) = 0 := by simp [Derivation.leibniz, cs, ct]
  have rel : (P * P) * (Q * Q) = ((s * t) * (s * t)) * ((1 - P * P) * (1 - Q * Q)) := by
    have h1 : 1 - P * P = β * β := by linear_combination e5
    have h2 : 1 - Q * Q = γ * γ := by linear_combination e6
    rw [h1, h2]
    linear_combination (P * Q + s * t * (β * γ)) * (k1.symm.trans k2)
  have cP : D P = 0 := const_of_sq P0 (both_const cPQ cst (mul_ne_zero st0 st0) (mul_ne_zero P0 P0) rel)
  have cQ : D Q = 0 := const_of_sq Q0 (both_const (by rw [mul_comm]; exact cPQ) cst (mul_ne_zero st0 st0) (mul_ne_zero Q0 Q0)
    (by linear_combination rel))
  -- the relative velocity is orthogonal to `p × r`, `q × r` and `p × u`
  have o1 := relative mp mr cP
  have o2 := relative mq mr cQ
  have o3 := relative mp mu (by rw [h.pu.2]; simp)
  obtain ⟨σ, σ0, eσ⟩ := third_dir (hu v) h.rv.2 h.uv.2 (adj_cross hu h.ru)
  obtain ⟨τ, τ0, eτ⟩ := third_dir (hu u) h.uv.symm.2 h.ru.2 (adj_cross hu h.rv.symm)
  -- `p = P r + β v`, `q = Q r + γ u`
  have fp : x p = P • x r + β • x v := by
    have k : ∀ m : Fin 3 → F, m ⬝ᵥ (x p - (P • x r + β • x v)) = 0 := fun m => by
      have := expand hu h.ru h.rv h.uv m (x p)
      rw [h.pu.2] at this
      rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, this, smul_eq_mul, smul_eq_mul]; ring
    exact sub_eq_zero.1 (eq_zero_of_dot_self (k _))
  have fq : x q = Q • x r + γ • x u := by
    have k : ∀ m : Fin 3 → F, m ⬝ᵥ (x q - (Q • x r + γ • x u)) = 0 := fun m => by
      have := expand hu h.ru h.rv h.uv m (x q)
      rw [h.qv.2] at this
      rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, this, smul_eq_mul, smul_eq_mul]; ring
    exact sub_eq_zero.1 (eq_zero_of_dot_self (k _))
  have ou : (W - A) ⬝ᵥ x u = 0 := by
    rw [fp, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, cross_self, smul_zero, zero_add,
      eτ, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at o1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 o1).resolve_left β0)).resolve_left τ0
  have ov : (W - A) ⬝ᵥ x v = 0 := by
    rw [fq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, cross_self, smul_zero, zero_add,
      cross_swap, eσ, smul_neg, dotProduct_neg, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, neg_eq_zero] at o2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 o2).resolve_left γ0)).resolve_left σ0
  have oo : (W - A) ⬝ᵥ (x u ⨯₃ x v) = 0 := by
    rw [fp, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, eσ, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, ov, cross_swap, dotProduct_neg] at o3
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, neg_eq_zero] at o3
    exact (mul_eq_zero.1 o3).resolve_left β0
  exact WA (eq_zero_of_perp ou ov oo (adj_cross hu h.uv))

/-- **All six interior rays are hinges.** -/
theorem Small.all (h : Small x D A p q r u v y w z) (hu : UnitRays x) (hd : Distinct x) :
    Hinge x D r ∧ Hinge x D u ∧ Hinge x D v ∧ Hinge x D y ∧ Hinge x D w ∧ Hinge x D z :=
  ⟨h.hinge_r hu hd, h.hinge_u hu hd, h.marks.hinge_u hu hd, h.bases.hinge_r hu hd, h.bases.hinge_u hu hd,
    h.bases.marks.hinge_u hu hd⟩

end EightHinges
