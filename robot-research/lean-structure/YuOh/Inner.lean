import YuOh.Cube

/-! The inner rays of a gadget whose terminals are two body diagonals; the symmetries of the cube. -/

open scoped InnerProductSpace

namespace YuOh

open TriangleRules Interval

/-- `v` lies on the line of the integer vector `z`, turned by `U`. -/
def On (U : E ≃ₗᵢ[ℝ] E) (v : E) (z : ℤ × ℤ × ℤ) : Prop := ∃ r : ℝ, v = r • U (toE z)

theorem thales_of_orth {a b c p q : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0)
    (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (pa : ⟪p, a⟫_ℝ = 0) (qb : ⟪q, b⟫_ℝ = 0) :
    ⟪c, p⟫_ℝ * ⟪c, q⟫_ℝ = ⟪p, q⟫_ℝ * ⟪c, c⟫_ℝ := by
  have h := (thales_of_base (p := p) (p' := q) ⟨hat_norm ha, hat_norm hb, hat_norm hc, hat_orth ab,
    hat_orth ac, hat_orth bc⟩ (by rw [hat, real_inner_smul_left, real_inner_comm, pa, mul_zero])
    (by rw [hat, real_inner_smul_left, real_inner_comm, qb, mul_zero])).2
  have := norm_ne_zero_iff.2 hc
  rw [hat, real_inner_smul_left, real_inner_smul_left] at h
  rw [real_inner_self_eq_norm_sq, ← h]
  field_simp

/-- The two forced rays: `c₁ c₂ = c₀²`, `d₁ d₂ = d₀²`, `c ⟂ d` leaves only two axes. -/
theorem axis_core {c0 c1 c2 d0 d1 d2 : ℝ} (hc : c1 * c2 = c0 ^ 2) (hd : d1 * d2 = d0 ^ 2)
    (h : c0 * d0 + c1 * d1 + c2 * d2 = 0) (c_ne : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0)
    (d_ne : d0 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0) :
    c0 = 0 ∧ d0 = 0 ∧ ((c2 = 0 ∧ c1 ≠ 0 ∧ d1 = 0 ∧ d2 ≠ 0) ∨ (c1 = 0 ∧ c2 ≠ 0 ∧ d2 = 0 ∧ d1 ≠ 0)) := by
  have e : (c1 * d1) * (c2 * d2) = (c1 * d1 + c2 * d2) ^ 2 := by
    have h1 : c0 * d0 = -(c1 * d1 + c2 * d2) := by linarith
    calc _ = (c0 * d0) ^ 2 := by rw [mul_pow, ← hc, ← hd]; ring
      _ = _ := by rw [h1]; ring
  have u : c1 * d1 = 0 := by
    have : (c1 * d1) ^ 2 = 0 := by nlinarith [sq_nonneg (c1 * d1), sq_nonneg (c2 * d2), sq_nonneg (c1 * d1 + c2 * d2)]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have v : c2 * d2 = 0 := by
    have : (c2 * d2) ^ 2 = 0 := by nlinarith [sq_nonneg (c1 * d1), sq_nonneg (c2 * d2), sq_nonneg (c1 * d1 + c2 * d2)]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have zc : c1 = 0 ∨ c2 = 0 → c0 = 0 := fun h => by
    have : c0 ^ 2 = 0 := by rw [← hc]; exact mul_eq_zero.2 h
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have zd : d1 = 0 ∨ d2 = 0 → d0 = 0 := fun h => by
    have : d0 ^ 2 = 0 := by rw [← hd]; exact mul_eq_zero.2 h
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  rcases mul_eq_zero.1 u with h1 | h1 <;> rcases mul_eq_zero.1 v with h2 | h2
  · have := zc (.inl h1); tauto
  · have := zc (.inl h1); have := zd (.inr h2); tauto
  · have := zc (.inr h2); have := zd (.inl h1); tauto
  · have := zd (.inl h1); tauto

/-- One base of a gadget, coordinates: `p = ρ(1,1,1)`, `q = σ(-1,1,1)`, `c` on the axis 1. -/
theorem faces {ρ σ a0 a1 a2 b0 b1 b2 c1 : ℝ} (hρ : ρ ≠ 0) (hσ : σ ≠ 0) (hc : c1 ≠ 0)
    (pa : ρ * a0 + ρ * a1 + ρ * a2 = 0) (qb : -σ * b0 + σ * b1 + σ * b2 = 0)
    (ac : a1 * c1 = 0) (bc : b1 * c1 = 0) : a1 = 0 ∧ a2 = -a0 ∧ b1 = 0 ∧ b2 = b0 := by
  have h1 := (mul_eq_zero.1 ac).resolve_right hc
  have h2 := (mul_eq_zero.1 bc).resolve_right hc
  subst h1 h2
  refine ⟨rfl, ?_, rfl, ?_⟩
  · have : ρ * (a0 + a2) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hρ; linarith
  · have : σ * (b2 - b0) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hσ; linarith

/-- The six inner lines in the order `c a b d a' b'`. -/
def Six (U : E ≃ₗᵢ[ℝ] E) (c a b d a' b' : E) : Prop :=
  On U c (0, 1, 0) ∧ On U a (1, 0, -1) ∧ On U b (1, 0, 1) ∧
  On U d (0, 0, 1) ∧ On U a' (1, -1, 0) ∧ On U b' (1, 1, 0)

variable {V : Type} {G : SimpleGraph V} {x : V → E}

/-- **The inner rays**, terminals `(1,1,1)` and `(-1,1,1)`. -/
theorem six_of (hx : Orthogonal G x) {p q a b c a' b' d : V} (g : Gadget G p q a b c a' b' d)
    {U : E ≃ₗᵢ[ℝ] E} (hp : On U (x p) (1, 1, 1)) (hq : On U (x q) (-1, 1, 1)) :
    Six U (x c) (x a) (x b) (x d) (x a') (x b') ∨ Six U (x d) (x a') (x b') (x c) (x a) (x b) := by
  have o := fun {v w} (h : G.Adj v w) => hx.orth v w h
  have t1 := thales_of_orth (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero c) (o g.ab) (o g.ac) (o g.bc)
    (o g.pa) (o g.qb)
  have t2 := thales_of_orth (hx.ne_zero a') (hx.ne_zero b') (hx.ne_zero d) (o g.ab') (o g.ad) (o g.bd)
    (o g.pa') (o g.qb')
  have ha := o g.pa; have hb := o g.qb; have ha' := o g.pa'; have hb' := o g.qb'
  have hac := o g.ac; have hbc := o g.bc; have had := o g.ad; have hbd := o g.bd; have hcd := o g.cd
  obtain ⟨ρ, p0, p1, p2⟩ := line_iff.1 hp
  obtain ⟨σ, q0, q1, q2⟩ := line_iff.1 hq
  have hρ : ρ ≠ 0 := by
    rintro rfl; rcases symm_ne (U := U) (hx.ne_zero p) with h | h | h <;> apply h <;> simp [p0, p1, p2]
  have hσ : σ ≠ 0 := by
    rintro rfl; rcases symm_ne (U := U) (hx.ne_zero q) with h | h | h <;> apply h <;> simp [q0, q1, q2]
  rw [inner_symm U] at t1 t2 ha hb ha' hb' hac hbc had hbd hcd
  rw [inner_symm U (x c) (x q), inner_symm U (x p) (x q), inner_symm U (x c) (x c)] at t1
  rw [inner_symm U (x d) (x q), inner_symm U (x p) (x q), inner_symm U (x d) (x d)] at t2
  simp only [p0, p1, p2, q0, q1, q2] at t1 t2 ha hb ha' hb'
  push_cast at t1 t2 ha hb ha' hb'
  have hs : ρ * σ ≠ 0 := mul_ne_zero hρ hσ
  have k1 : U.symm (x c) 1 * U.symm (x c) 2 = U.symm (x c) 0 ^ 2 := by
    apply mul_left_cancel₀ hs; linear_combination (1 / 2) * t1
  have k2 : U.symm (x d) 1 * U.symm (x d) 2 = U.symm (x d) 0 ^ 2 := by
    apply mul_left_cancel₀ hs; linear_combination (1 / 2) * t2
  obtain ⟨c0, d0, h | h⟩ := axis_core k1 k2 hcd (symm_ne (hx.ne_zero c)) (symm_ne (hx.ne_zero d))
  · obtain ⟨c2, c1, d1, d2⟩ := h
    left
    obtain ⟨a1, a2, b1, b2⟩ := faces hρ hσ c1 (a0 := U.symm (x a) 0) (a1 := U.symm (x a) 1) (a2 := U.symm (x a) 2) (b0 := U.symm (x b) 0) (b1 := U.symm (x b) 1) (b2 := U.symm (x b) 2)
      (by linear_combination ha) (by linear_combination hb)
      (by simpa [c0, c2] using hac) (by simpa [c0, c2] using hbc)
    obtain ⟨a1', a2', b1', b2'⟩ := faces hρ hσ d2 (a0 := U.symm (x a') 0) (a1 := U.symm (x a') 2)
      (a2 := U.symm (x a') 1) (b0 := U.symm (x b') 0) (b1 := U.symm (x b') 2) (b2 := U.symm (x b') 1)
      (by linear_combination ha') (by linear_combination hb')
      (by simpa [d0, d1] using had) (by simpa [d0, d1] using hbd)
    exact ⟨line_iff.2 ⟨U.symm (x c) 1, by simp [c0], by simp, by simp [c2]⟩,
      line_iff.2 ⟨U.symm (x a) 0, by simp, by simp [a1], by simp [a2]⟩,
      line_iff.2 ⟨U.symm (x b) 0, by simp, by simp [b1], by simp [b2]⟩,
      line_iff.2 ⟨U.symm (x d) 2, by simp [d0], by simp [d1], by simp⟩,
      line_iff.2 ⟨U.symm (x a') 0, by simp, by simp [a2'], by simp [a1']⟩,
      line_iff.2 ⟨U.symm (x b') 0, by simp, by simp [b2'], by simp [b1']⟩⟩
  · obtain ⟨c1, c2, d2, d1⟩ := h
    right
    obtain ⟨a1, a2, b1, b2⟩ := faces hρ hσ d1 (a0 := U.symm (x a') 0) (a1 := U.symm (x a') 1) (a2 := U.symm (x a') 2) (b0 := U.symm (x b') 0) (b1 := U.symm (x b') 1) (b2 := U.symm (x b') 2)
      (by linear_combination ha') (by linear_combination hb')
      (by simpa [d0, d2] using had) (by simpa [d0, d2] using hbd)
    obtain ⟨a1', a2', b1', b2'⟩ := faces hρ hσ c2 (a0 := U.symm (x a) 0) (a1 := U.symm (x a) 2)
      (a2 := U.symm (x a) 1) (b0 := U.symm (x b) 0) (b1 := U.symm (x b) 2) (b2 := U.symm (x b) 1)
      (by linear_combination ha) (by linear_combination hb)
      (by simpa [c0, c1] using hac) (by simpa [c0, c1] using hbc)
    exact ⟨line_iff.2 ⟨U.symm (x d) 1, by simp [d0], by simp, by simp [d2]⟩,
      line_iff.2 ⟨U.symm (x a') 0, by simp, by simp [a1], by simp [a2]⟩,
      line_iff.2 ⟨U.symm (x b') 0, by simp, by simp [b1], by simp [b2]⟩,
      line_iff.2 ⟨U.symm (x c) 2, by simp [c0], by simp [c1], by simp⟩,
      line_iff.2 ⟨U.symm (x a) 0, by simp, by simp [a2'], by simp [a1']⟩,
      line_iff.2 ⟨U.symm (x b) 0, by simp, by simp [b2'], by simp [b1']⟩⟩

/-! ### Symmetries of the cube -/

/-- Coordinates of an integer vector. -/
def co (z : ℤ × ℤ × ℤ) : Fin 3 → ℤ := ![z.1, z.2.1, z.2.2]

/-- Permute the coordinates by `σ` and change signs by `s`. -/
def act (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (z : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let g : Fin 3 → ℤ := fun k => (if s k then -1 else 1) * co z (σ.symm k)
  (g 0, g 1, g 2)

/-- The same on `E`. -/
noncomputable def signed (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : E ≃ₗᵢ[ℝ] E :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun k => if s k then .neg ℝ else .refl ℝ ℝ)

theorem toE_co (z : ℤ × ℤ × ℤ) (k : Fin 3) : toE z k = co z k := by
  fin_cases k <;> simp [toE, co]

theorem signed_toE (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (z : ℤ × ℤ × ℤ) :
    signed σ s (toE z) = toE (act σ s z) := by
  have h : ∀ k, signed σ s (toE z) k = (if s k then -1 else 1) * co z (σ.symm k) := by
    intro k
    simp only [signed, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrRight_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply]
    rw [← toE_co]
    split_ifs <;> simp [Equiv.piCongrLeft', *]
  ext k
  rw [h, toE_co]
  fin_cases k <;> simp [act, co]

theorem on_signed {U : E ≃ₗᵢ[ℝ] E} {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → Bool} {v : E}
    {z : ℤ × ℤ × ℤ} : On ((signed σ s).trans U) v z ↔ On U v (act σ s z) := by
  simp only [On, LinearIsometryEquiv.trans_apply, signed_toE]

def negz (z : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (-z.1, -z.2.1, -z.2.2)

theorem toE_neg (z : ℤ × ℤ × ℤ) : toE (negz z) = -toE z := by
  ext k; fin_cases k <;> simp [toE, negz]

theorem on_neg {U : E ≃ₗᵢ[ℝ] E} {v : E} {z w : ℤ × ℤ × ℤ} (h : w = z ∨ w = negz z)
    (hv : On U v w) : On U v z := by
  rcases h with rfl | rfl
  · exact hv
  · obtain ⟨r, hr⟩ := hv
    exact ⟨-r, by rw [hr, toE_neg, map_neg, smul_neg, neg_smul]⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
set_option maxRecDepth 10000 in
/-- Two body diagonals are moved to any other two by a symmetry that permutes the nine other rays. -/
theorem symmetry : ∀ i j : Fin 4, i ≠ j → ∃ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
    (cube (diag i) = act σ s (1, 1, 1) ∨ cube (diag i) = negz (act σ s (1, 1, 1))) ∧
    (cube (diag j) = act σ s (-1, 1, 1) ∨ cube (diag j) = negz (act σ s (-1, 1, 1))) ∧
    ∀ k : Fin 13, k.val < 9 → ∃ l : Fin 13, l.val < 9 ∧
      (act σ s (cube k) = cube l ∨ act σ s (cube k) = negz (cube l)) := by
  decide +kernel

end YuOh
