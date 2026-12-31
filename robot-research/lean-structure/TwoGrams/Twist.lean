import TwoGrams.Statement

/-! # Two rotations and one bilinear test -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares RamseyTest

namespace TwoGrams

/-! ### Vectors -/

theorem cr_add_right (a p q : E) : cr a (p + q) = cr a p + cr a q := by ext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_smul_right (a p : E) (r : ℝ) : cr a (r • p) = r • cr a p := by ext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_neg_left (a p : E) : cr (-a) p = -cr a p := by ext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_smul_left (a p : E) (r : ℝ) : cr (r • a) p = r • cr a p := by ext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_cr_cr (a p q : E) : cr (cr a p) (cr a q) = ⟪a, cr p q⟫_ℝ • a := by simp only [inner_eq]; ext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_self_cr (a p : E) : cr a (cr a p) = ⟪a, p⟫_ℝ • a - ⟪a, a⟫_ℝ • p := by simp only [inner_eq]; ext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_self (a : E) : cr a a = 0 := by ext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_zero (p : E) : cr 0 p = 0 := by ext i; fin_cases i <;> simp [cr]

/-- **Skew on a frame means a cross product.** -/
theorem skew {x y z u v w : E} (h : Frame x y z) (xx : ⟪u, x⟫_ℝ = 0) (yy : ⟪v, y⟫_ℝ = 0) (zz : ⟪w, z⟫_ℝ = 0) (xy : ⟪u, y⟫_ℝ + ⟪x, v⟫_ℝ = 0) (xz : ⟪u, z⟫_ℝ + ⟪x, w⟫_ℝ = 0)
    (yz : ⟪v, z⟫_ℝ + ⟪y, w⟫_ℝ = 0) : ∃ a : E, u = cr a x ∧ v = cr a y ∧ w = cr a z := by
  have key : ∀ {x y z u v w : E}, Frame x y z → ⟪u, x⟫_ℝ = 0 → ⟪u, y⟫_ℝ + ⟪x, v⟫_ℝ = 0 → ⟪u, z⟫_ℝ + ⟪x, w⟫_ℝ = 0 → u = cr ((1 / 2 : ℝ) • (cr x u + cr y v + cr z w)) x := fun {x y z u v w} h xx xy xz => by
    obtain ⟨u1, u2, u3⟩ := h.unit
    obtain ⟨o1, o2, o3⟩ := h.orth
    have triple : ∀ p q r : E, cr (cr p q) r = ⟪p, r⟫_ℝ • q - ⟪q, r⟫_ℝ • p := fun p q r => by
      simp only [inner_eq]; ext i; fin_cases i <;> simp [cr] <;> ring
    have lin : ∀ p q r s : E, cr ((1 / 2 : ℝ) • (p + q + r)) s = (1 / 2 : ℝ) • (cr p s + cr q s + cr r s) := fun p q r s => by
      ext i; fin_cases i <;> simp [cr] <;> ring
    rw [lin, triple, triple, triple, u1, real_inner_comm x y, real_inner_comm x z, o1, o2, xx, real_inner_comm x v, real_inner_comm x w,
      show ⟪x, v⟫_ℝ = -⟪u, y⟫_ℝ by linarith, show ⟪x, w⟫_ℝ = -⟪u, z⟫_ℝ by linarith]
    have ex := h.expand u
    rw [real_inner_comm u x, real_inner_comm u y, real_inner_comm u z, xx, zero_smul, zero_add] at ex
    rw [show (1 / 2 : ℝ) • ((1 : ℝ) • u - (0 : ℝ) • x + ((0 : ℝ) • v - -⟪u, y⟫_ℝ • y) + ((0 : ℝ) • w - -⟪u, z⟫_ℝ • z)) = (1 / 2 : ℝ) • (u + (⟪u, y⟫_ℝ • y + ⟪u, z⟫_ℝ • z)) by module, ← ex]
    module
  refine ⟨_, key h xx xy xz, ?_, ?_⟩
  · convert key h.rot yy yz (by rw [real_inner_comm x v, real_inner_comm u y]; linarith) using 3; abel
  · convert key h.rot.rot zz (by rw [real_inner_comm x w, real_inner_comm u z]; linarith) (by rw [real_inner_comm y w, real_inner_comm v z]; linarith) using 3; abel

/-! ### Rotations -/

/-- An isometry that respects cross products: a rotation. -/
def Rot (Q : E ≃ₗᵢ[ℝ] E) : Prop := ∀ p q, Q (cr p q) = cr (Q p) (Q q)

/-- Two frames with the same orientation are joined by a rotation. -/
theorem exists_rot {x y : Fin 3 → E} (hx : Frame (x 0) (x 1) (x 2)) (hy : Frame (y 0) (y 1) (y 2)) (o : orient y = orient x) : ∃ Q : E ≃ₗᵢ[ℝ] E, Rot Q ∧ ∀ k, Q (x k) = y k := by
  have basis : ∀ {x : Fin 3 → E}, Frame (x 0) (x 1) (x 2) → ∃ B : OrthonormalBasis (Fin 3) ℝ E, ∀ k, B k = x k := fun {x} h => by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
    have on : Orthonormal ℝ x := by
      refine ⟨fun i => ?_, fun i j ij => ?_⟩
      · fin_cases i
        exacts [RamseyTest.norm_one_of h1, RamseyTest.norm_one_of h2, RamseyTest.norm_one_of h3]
      · fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | assumption | (rw [real_inner_comm]; assumption)
    exact ⟨(basisOfOrthonormalOfCardEqFinrank on (by simp)).toOrthonormalBasis (by simpa using on), fun k => by simp⟩
  obtain ⟨B, hB⟩ := basis hx
  obtain ⟨C, hC⟩ := basis hy
  let Q := B.equiv C (Equiv.refl _)
  have hQ : ∀ k, Q (x k) = y k := fun k => by rw [← hB, ← hC]; simp [Q]
  -- the cross products inside a frame
  have cross : ∀ {x y z : E}, Frame x y z → cr x y = ⟪x, cr y z⟫_ℝ • z ∧ cr y z = ⟪x, cr y z⟫_ℝ • x ∧ cr z x = ⟪x, cr y z⟫_ℝ • y := fun {x y z} h => by
    have cyc : ∀ a b c : E, ⟪a, cr b c⟫_ℝ = ⟪b, cr c a⟫_ℝ := fun a b c => by simp only [inner_eq]; simp [cr]; ring
    have t : ∀ {x y z : E}, Frame x y z → cr y z = ⟪x, cr y z⟫_ℝ • x := fun {x y z} h => by
      conv_lhs => rw [h.expand (cr y z)]
      rw [inner_cr_left, inner_cr_right, zero_smul, zero_smul, add_zero, add_zero]
    refine ⟨?_, t h, ?_⟩
    · rw [cyc, cyc]; exact t h.rot.rot
    · rw [cyc]; exact t h.rot
  obtain ⟨x1, x2, x3⟩ := cross hx
  obtain ⟨y1, y2, y3⟩ := cross hy
  change cr (y 0) (y 1) = orient y • y 2 at y1
  change cr (y 1) (y 2) = orient y • y 0 at y2
  change cr (y 2) (y 0) = orient y • y 1 at y3
  change cr (x 0) (x 1) = orient x • x 2 at x1
  change cr (x 1) (x 2) = orient x • x 0 at x2
  change cr (x 2) (x 0) = orient x • x 1 at x3
  refine ⟨Q, fun p q => ?_, hQ⟩
  have expd : ∀ (x : Fin 3 → E) (r s t r' s' t' : ℝ), cr (r • x 0 + s • x 1 + t • x 2) (r' • x 0 + s' • x 1 + t' • x 2) =
      (r * s' - s * r') • cr (x 0) (x 1) + (s * t' - t * s') • cr (x 1) (x 2) + (t * r' - r * t') • cr (x 2) (x 0) := fun x r s t r' s' t' => by
    ext i; fin_cases i <;> simp [cr] <;> ring
  rw [hx.expand p, hx.expand q]
  simp only [map_add, map_smul, hQ]
  rw [expd, expd, x1, x2, x3, y1, y2, y3, o]
  simp only [map_add, map_smul, hQ]

/-! ### `A Q = c I + [a]×` -/

/-- `Aᵀ p = Q (c p − a × p)`, that is `A Q = c I + [a]×`; the linear map `α` is `Aᵀ`. -/
def Twist (α : E →ₗ[ℝ] E) (c : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (a : E) : Prop := ∀ p, α p = Q (c • p - cr a p)

variable {α : E →ₗ[ℝ] E} {c : ℝ} {Q Q' : E ≃ₗᵢ[ℝ] E} {a a' : E}

/-- The nine tests in one frame. -/
theorem exists_twist {x y z : E} (h : Frame x y z) (Q : E ≃ₗᵢ[ℝ] E) (xx : ⟪α x, Q x⟫_ℝ = c) (yy : ⟪α y, Q y⟫_ℝ = c) (zz : ⟪α z, Q z⟫_ℝ = c) (xy : ⟪α x, Q y⟫_ℝ + ⟪α y, Q x⟫_ℝ = 0)
    (xz : ⟪α x, Q z⟫_ℝ + ⟪α z, Q x⟫_ℝ = 0) (yz : ⟪α y, Q z⟫_ℝ + ⟪α z, Q y⟫_ℝ = 0) : ∃ a, Twist α c Q a := by
  obtain ⟨u1, u2, u3⟩ := h.unit
  obtain ⟨o1, o2, o3⟩ := h.orth
  have m : ∀ p q, ⟪Q.symm (α p), q⟫_ℝ = ⟪α p, Q q⟫_ℝ := fun p q => by rw [← Q.inner_map_map, Q.apply_symm_apply]
  have o1' := (real_inner_comm x y).trans o1; have o2' := (real_inner_comm x z).trans o2; have o3' := (real_inner_comm y z).trans o3
  obtain ⟨a, h1, h2, h3⟩ := skew (u := c • x - Q.symm (α x)) (v := c • y - Q.symm (α y)) (w := c • z - Q.symm (α z)) h (by rw [inner_sub_left, m, xx, real_inner_smul_left, u1]; ring)
    (by rw [inner_sub_left, m, yy, real_inner_smul_left, u2]; ring) (by rw [inner_sub_left, m, zz, real_inner_smul_left, u3]; ring)
    (by rw [real_inner_comm (c • y - _) x]; simp only [inner_sub_left, m, real_inner_smul_left, o1, o1']; linarith)
    (by rw [real_inner_comm (c • z - _) x]; simp only [inner_sub_left, m, real_inner_smul_left, o2, o2']; linarith)
    (by rw [real_inner_comm (c • z - _) y]; simp only [inner_sub_left, m, real_inner_smul_left, o3, o3']; linarith)
  have k : ∀ {p}, c • p - Q.symm (α p) = cr a p → α p = Q (c • p - cr a p) := fun {p} e => by rw [← e, sub_sub_cancel, Q.apply_symm_apply]
  refine ⟨a, fun p => ?_⟩
  rw [h.expand p]
  generalize ⟪x, p⟫_ℝ = r; generalize ⟪y, p⟫_ℝ = s; generalize ⟪z, p⟫_ℝ = t
  have e : c • (r • x + s • y + t • z) - cr a (r • x + s • y + t • z) = r • (c • x - cr a x) + s • (c • y - cr a y) + t • (c • z - cr a z) := by
    simp only [cr_add_right, cr_smul_right]; module
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, k h1, k h2, k h3]
  rw [map_add Q, map_add Q, map_smul Q, map_smul Q, map_smul Q]

theorem Twist.norm (h : Twist α c Q a) (p : E) : ⟪α p, α p⟫_ℝ = (c ^ 2 + ⟪a, a⟫_ℝ) * ⟪p, p⟫_ℝ - ⟪a, p⟫_ℝ ^ 2 := by
  rw [h, Q.inner_map_map, inner_sub_left, inner_sub_right, inner_sub_right, inner_cr_cr, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    inner_cr_right, real_inner_comm p (cr a p), inner_cr_right, real_inner_comm a p]
  ring

/-- **All the vectors `a` agree up to the sign.** -/
theorem Twist.unique (h : Twist α c Q a) (h' : Twist α c Q' a') : a' = a ∨ a' = -a := by
  have e := fun p => (h.norm p).symm.trans (h'.norm p)
  have n : ⟪a, a⟫_ℝ = ⟪a', a'⟫_ℝ := by
    have e1 := e !₂[1, 0, 0]; have e2 := e !₂[0, 1, 0]; have e3 := e !₂[0, 0, 1]
    simp only [inner_eq] at e1 e2 e3 ⊢; simp at e1 e2 e3; linarith
  have k := e a
  rw [← n] at k
  have p : ⟪a' - a, a' - a⟫_ℝ * ⟪a' + a, a' + a⟫_ℝ = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_comm a' a, ← n]
    linear_combination (-4 : ℝ) * k
  rcases mul_eq_zero.1 p with k | k
  · exact Or.inl (sub_eq_zero.1 (inner_self_eq_zero.1 k))
  · exact Or.inr (eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 k))

/-- Two rotations that agree up to one sign on all `a × p` agree on `a`. -/
theorem axis_agree {s : ℝ} (hs : s * s = 1) (r : Rot Q) (r' : Rot Q') (h : ∀ p, Q' (cr a p) = s • Q (cr a p)) : Q' a = Q a := by
  have k : ∀ p q, ⟪a, cr p q⟫_ℝ • Q' a = ⟪a, cr p q⟫_ℝ • Q a := fun p q => by
    rw [← map_smul, ← map_smul, ← cr_cr_cr, r, r', h, h, cr_smul_left, cr_smul_right, smul_smul, hs, one_smul]
  by_cases a0 : a = 0
  · rw [a0, map_zero, map_zero]
  have : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    by_contra n; push Not at n
    exact a0 (by ext i; fin_cases i; exacts [n.1, n.2.1, n.2.2])
  rcases this with n | n | n
  · have := k !₂[0, 1, 0] !₂[0, 0, 1]; rw [show ⟪a, cr !₂[0, 1, 0] !₂[0, 0, 1]⟫_ℝ = a 0 by rw [inner_eq]; simp [cr]] at this; exact smul_right_injective _ n this
  · have := k !₂[0, 0, 1] !₂[1, 0, 0]; rw [show ⟪a, cr !₂[0, 0, 1] !₂[1, 0, 0]⟫_ℝ = a 1 by rw [inner_eq]; simp [cr]] at this; exact smul_right_injective _ n this
  · have := k !₂[1, 0, 0] !₂[0, 1, 0]; rw [show ⟪a, cr !₂[1, 0, 0] !₂[0, 1, 0]⟫_ℝ = a 2 by rw [inner_eq]; simp [cr]] at this; exact smul_right_injective _ n this

/-- **At most one rotation for each sign.** -/
theorem Twist.same (r : Rot Q) (r' : Rot Q') (n : c ≠ 0 ∨ a ≠ 0) (h : Twist α c Q a) (h' : Twist α c Q' a) : ∀ p, Q' p = Q p := fun p => by
  have k : ∀ p, Q' (c • p - cr a p) = Q (c • p - cr a p) := fun p => (h' p).symm.trans (h p)
  by_cases c0 : c = 0
  · have a0 := n.resolve_left (not_not.2 c0)
    have k' : ∀ p, Q' (cr a p) = Q (cr a p) := fun p => by have := k p; rw [c0, zero_smul, zero_sub, map_neg, map_neg] at this; exact neg_injective this
    have ka := axis_agree (s := 1) (by norm_num) r r' fun p => by rw [one_smul, k']
    have e := k' (cr a p)
    rw [cr_self_cr] at e
    simp only [map_sub, map_smul, ka] at e
    have := sub_right_injective e
    exact smul_right_injective _ (fun z => a0 (inner_self_eq_zero.1 z)) this
  · have e := k (c ^ 2 • p + c • cr a p + ⟪a, p⟫_ℝ • a)
    have i : c • (c ^ 2 • p + c • cr a p + ⟪a, p⟫_ℝ • a) - cr a (c ^ 2 • p + c • cr a p + ⟪a, p⟫_ℝ • a) = (c * (c ^ 2 + ⟪a, a⟫_ℝ)) • p := by
      rw [cr_add_right, cr_add_right, cr_smul_right, cr_smul_right, cr_smul_right, cr_self, cr_self_cr]; module
    rw [i, map_smul, map_smul] at e
    have : 0 ≤ ⟪a, a⟫_ℝ := real_inner_self_nonneg
    exact smul_right_injective _ (mul_ne_zero c0 (by positivity)) e

/-- **The relative rotation has the axis `a`.** -/
theorem Twist.axis (r : Rot Q) (r' : Rot Q') (h : Twist α c Q a) (h' : Twist α c Q' (-a)) : Q' a = Q a := by
  have k : ∀ p, Q' (c • p + cr a p) = Q (c • p - cr a p) := fun p => by have := (h' p).symm.trans (h p); rwa [cr_neg_left, sub_neg_eq_add] at this
  by_cases c0 : c = 0
  · exact axis_agree (s := -1) (by norm_num) r r' fun p => by have := k p; rw [c0, zero_smul, zero_sub, zero_add, map_neg] at this; rw [this, neg_one_smul]
  · have := k a
    rw [cr_self, add_zero, sub_zero, map_smul, map_smul] at this
    exact smul_right_injective _ c0 this

/-- **A right angle between bases of opposite signs has one end on the line of `a`.** -/
theorem Twist.edge (r : Rot Q) (r' : Rot Q') (h : Twist α c Q a) (h' : Twist α c Q' (-a)) {x z : E} (ux : ⟪x, x⟫_ℝ = 1) (uz : ⟪z, z⟫_ℝ = 1) (o : ⟪x, z⟫_ℝ = 0) (im : ⟪Q x, Q' z⟫_ℝ = 0)
    (bis : ⟪α x, Q' z⟫_ℝ + ⟪α z, Q x⟫_ℝ = 0) : (∃ s : ℝ, a = s • x) ∨ ∃ s : ℝ, a = s • z := by
  have ax := h.axis r r' h'
  have o' := (real_inner_comm x z).trans o
  have d : ⟪a, cr x z⟫_ℝ = 0 := by
    rw [h' x, h z, Q.inner_map_map, Q'.inner_map_map, cr_neg_left, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, o, o', inner_neg_left] at bis
    have e1 : ⟪cr a x, z⟫_ℝ = ⟪a, cr x z⟫_ℝ := by simp only [inner_eq]; simp [cr]; ring
    have e2 : ⟪cr a z, x⟫_ℝ = -⟪a, cr x z⟫_ℝ := by simp only [inner_eq]; simp [cr]; ring
    rw [e1, e2] at bis; linarith
  have ex := (frame_cr ux uz o).expand a
  rw [real_inner_comm a (cr x z), d, zero_smul, add_zero] at ex
  by_cases x0 : ⟪x, a⟫_ℝ = 0
  · rw [x0, zero_smul, zero_add] at ex; exact Or.inr ⟨_, ex⟩
  by_cases z0 : ⟪z, a⟫_ℝ = 0
  · rw [z0, zero_smul, add_zero] at ex; exact Or.inl ⟨_, ex⟩
  exfalso
  have qz : Q z = Q' z := by
    have e : ⟪Q a, Q' z⟫_ℝ = ⟪a, z⟫_ℝ := by rw [← ax, Q'.inner_map_map]
    rw [ex, map_add, map_smul, map_smul, inner_add_left, inner_add_left] at e
    simp only [real_inner_smul_left, im, o, uz, mul_zero, zero_add] at e
    have e := mul_left_cancel₀ z0 e
    have : ⟪Q z - Q' z, Q z - Q' z⟫_ℝ = 0 := by
      simp only [inner_sub_left, inner_sub_right, Q.inner_map_map, Q'.inner_map_map, real_inner_comm (Q z) (Q' z), e, uz]; norm_num
    exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
  have qx : Q x = Q' x := by
    have e := ax
    rw [ex, map_add, map_add, map_smul, map_smul, map_smul, map_smul, qz] at e
    exact (smul_right_injective _ x0 (add_right_cancel e)).symm
  have ca : cr a x = ⟪z, a⟫_ℝ • cr z x := by
    conv_lhs => rw [ex]
    ext i; fin_cases i <;> simp [cr] <;> ring
  have t := (h x).symm.trans (h' x)
  rw [cr_neg_left, sub_neg_eq_add, map_sub, map_add, map_smul, map_smul, qx, ca, map_smul, map_smul, r, r', qx, qz, ← r'] at t
  have t0 : ⟪z, a⟫_ℝ • Q' (cr z x) = 0 := by
    have := sub_eq_zero.2 t
    rw [show c • Q' x - ⟪z, a⟫_ℝ • Q' (cr z x) - (c • Q' x + ⟪z, a⟫_ℝ • Q' (cr z x)) = (-2 : ℝ) • (⟪z, a⟫_ℝ • Q' (cr z x)) by module] at this
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have t1 : cr z x = 0 := by have := (smul_eq_zero.1 t0).resolve_left z0; exact (map_eq_zero_iff Q' Q'.injective).1 this
  have := inner_cr_cr z x z x
  rw [t1, inner_zero_left, ux, uz, o', o] at this; norm_num at this

end TwoGrams
