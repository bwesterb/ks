import SignField.OneLabel

/-!
# Signs of inner products between frames that touch (math-model 056by7, sections 1 and 2)

Only finitely many vectors of `ℝ³`; no Kochen-Specker system and no colouring occurs.
-/

open scoped InnerProductSpace Matrix
open TriangleRules LinearRelations OneFailure

namespace SignField

theorem slots : ∀ p q : Fin 3, (p + 2, q + 2) ≠ (p, q) ∧ (p, q + 2) ≠ (p, q) ∧ (p + 1, q + 2) ≠ (p, q) := by decide
theorem third : ∀ p : Fin 3, p + 1 ≠ p ∧ p + 2 ≠ p ∧ p + 1 ≠ p + 2 := by decide

/-- The matrix with rows `f 0`, `f 1`, `f 2`. -/
def rows (f : Fin 3 → E) : Matrix (Fin 3) (Fin 3) ℝ := fun m n => f m n

/-- The **orientation** `o(F)`: the sign of the determinant of the ordered frame. -/
noncomputable def ori (f : Fin 3 → E) : SignType := SignType.sign (rows f).det

/-- The sign `S(u,v)` of an inner product. -/
noncomputable def sg (u v : E) : SignType := SignType.sign ⟪u, v⟫_ℝ

/-- `f` and `g` **touch** in the slots `p` and `q`: `f p` is at a right angle to `g q`, `f p` is not on the line of another vector of `g`, and `g q` not on the line of another
vector of `f`.  (If the frames have no line in common this is only `f p ⟂ g q`.) -/
structure Touch (f g : Fin 3 → E) (p q : Fin 3) : Prop where
  left : Orthonormal ℝ f
  right : Orthonormal ℝ g
  zero : ⟪f p, g q⟫_ℝ = 0
  apart : ∀ m, f p ≠ g m ∧ f p ≠ -g m
  apart' : ∀ m, g q ≠ f m ∧ g q ≠ -f m

/-- The product `S(i,c) S(a,j) S(b,d)` at a contact `i = f p`, `j = g q`; `i, a, b` and `j, c, d` in cyclic order. -/
noncomputable def factor (f g : Fin 3 → E) (p q : Fin 3) : SignType := sg (f p) (g (q + 1)) * sg (f (p + 1)) (g q) * sg (f (p + 2)) (g (q + 2))

variable {f g : Fin 3 → E} {p q : Fin 3}

theorem rows_mul (f g : Fin 3 → E) (m n : Fin 3) : (rows f * (rows g)ᵀ) m n = ⟪f m, g n⟫_ℝ := by
  simp [Matrix.mul_apply, rows, PiLp.inner_apply, mul_comm]

theorem rows_orth (hf : Orthonormal ℝ f) : rows f * (rows f)ᵀ = 1 := by
  ext m n; rw [rows_mul, orthonormal_iff_ite.1 hf, Matrix.one_apply]

theorem det_ne (hf : Orthonormal ℝ f) : (rows f).det ≠ 0 := fun h => by
  have := congrArg Matrix.det (rows_orth hf)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this; exact zero_ne_one this

/-- A cyclic change of order keeps the orientation. -/
theorem det_shift (f : Fin 3 → E) (p : Fin 3) : (rows fun m => f (p + m)).det = (rows f).det := by
  fin_cases p <;> simp [Matrix.det_fin_three, rows] <;> ring

theorem Touch.shift (h : Touch f g p q) : Touch (fun m => f (p + m)) (fun m => g (q + m)) 0 0 :=
  ⟨h.left.comp _ (add_right_injective p), h.right.comp _ (add_right_injective q), by simpa using h.zero, fun m => by simpa using h.apart (q + m), fun m => by simpa using h.apart' (p + m)⟩

/-- In a frame: a unit vector at a right angle to two of the vectors is the third, up to sign. -/
theorem eq_or_neg (hg : Orthonormal ℝ g) {w : E} (hw : ⟪w, w⟫_ℝ = 1) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h1 : ⟪w, g i⟫_ℝ = 0) (h2 : ⟪w, g j⟫_ℝ = 0) :
    w = g k ∨ w = -g k := by
  have o := orthonormal_iff_ite.1 hg
  have n := fun i => hg.ne_zero i
  have ks : ⟪g k, g k⟫_ℝ = 1 := by rw [o, ite_eq_left rfl]
  have P := parseval (n i) (n j) (n k) (by rw [o, ite_eq_right ij]) (by rw [o, ite_eq_right ik]) (by rw [o, ite_eq_right jk])
  have sq : ⟪w, g k⟫_ℝ ^ 2 = 1 := by
    have := P w w
    rw [h1, h2, hw, ks, real_inner_comm w (g k)] at this; linear_combination -this
  have : (⟪w, g k⟫_ℝ - 1) * (⟪w, g k⟫_ℝ + 1) = 0 := by linear_combination sq
  rcases mul_eq_zero.1 this with e | e
  · left
    refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm w (g k), hw, ks]; linarith
  · right
    refine add_eq_zero_iff_eq_neg.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm w (g k), hw, ks]; linarith

/-- The matrix of inner products at a contact in the slots 0, 0. -/
theorem Touch.table (h : Touch f g 0 0) : (∀ m n, (m, n) ≠ (0, 0) → ⟪f m, g n⟫_ℝ ≠ 0) ∧
    (rows f).det * (rows g).det * ⟪f 2, g 2⟫_ℝ = -(⟪f 0, g 1⟫_ℝ * ⟪f 1, g 0⟫_ℝ) ∧
    ⟪f 0, g 1⟫_ℝ * ⟪f 1, g 1⟫_ℝ = -(⟪f 0, g 2⟫_ℝ * ⟪f 1, g 2⟫_ℝ) := by
  have uf : ⟪f 0, f 0⟫_ℝ = 1 := by rw [orthonormal_iff_ite.1 h.left, ite_eq_left rfl]
  have ug : ⟪g 0, g 0⟫_ℝ = 1 := by rw [orthonormal_iff_ite.1 h.right, ite_eq_left rfl]
  have z' : ⟪g 0, f 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.zero
  set M := rows f * (rows g)ᵀ with hM
  have e : ∀ m n, M m n = ⟪f m, g n⟫_ℝ := rows_mul f g
  have o1 : M * Mᵀ = 1 := by
    have g1 : (rows g)ᵀ * rows g = 1 := mul_eq_one_comm.1 (rows_orth h.right)
    rw [hM, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ (rows g), g1, Matrix.one_mul, rows_orth h.left]
  have dM : M.det = (rows f).det * (rows g).det := by rw [hM, Matrix.det_mul, Matrix.det_transpose]
  have adj : M.adjugate = M.det • Mᵀ := by
    calc M.adjugate = M.adjugate * (M * Mᵀ) := by rw [o1, Matrix.mul_one]
      _ = M.det • Mᵀ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have co : ∀ m n, M.adjugate n m = (rows f).det * (rows g).det * ⟪f m, g n⟫_ℝ := fun m n => by
    rw [adj, dM, Matrix.smul_apply, Matrix.transpose_apply, e, smul_eq_mul]
  have a01 : ⟪f 0, g 1⟫_ℝ ≠ 0 := fun k => (eq_or_neg h.right uf (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide : (1 : Fin 3) ≠ 2) h.zero k).elim (h.apart 2).1 (h.apart 2).2
  have a02 : ⟪f 0, g 2⟫_ℝ ≠ 0 := fun k => (eq_or_neg h.right uf (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide : (2 : Fin 3) ≠ 1) h.zero k).elim (h.apart 1).1 (h.apart 1).2
  have a10 : ⟪f 1, g 0⟫_ℝ ≠ 0 := fun k =>
    (eq_or_neg h.left ug (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide : (1 : Fin 3) ≠ 2) z' (by rw [real_inner_comm]; exact k)).elim (h.apart' 2).1 (h.apart' 2).2
  have a20 : ⟪f 2, g 0⟫_ℝ ≠ 0 := fun k =>
    (eq_or_neg h.left ug (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide : (2 : Fin 3) ≠ 1) z' (by rw [real_inner_comm]; exact k)).elim (h.apart' 1).1 (h.apart' 1).2
  have z : M 0 0 = 0 := by rw [e]; exact h.zero
  have c22 := co 2 2; have c11 := co 1 1; have c12 := co 1 2; have c21 := co 2 1
  rw [Matrix.adjugate_fin_three] at c22 c11 c12 c21
  simp [z, e, h.zero] at c22 c11 c12 c21
  have row : ⟪f 0, g 1⟫_ℝ * ⟪f 1, g 1⟫_ℝ + ⟪f 0, g 2⟫_ℝ * ⟪f 1, g 2⟫_ℝ = 0 := by
    have := congrFun (congrFun o1 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_three] at this
    simpa [e, h.zero] using this
  refine ⟨fun m n ne => ?_, by linarith, by linarith⟩
  have b22 : ⟪f 2, g 2⟫_ℝ ≠ 0 := fun k => by rw [k] at c22; simp at c22; tauto
  have b11 : ⟪f 1, g 1⟫_ℝ ≠ 0 := fun k => by rw [k] at c11; simp at c11; tauto
  have b12 : ⟪f 1, g 2⟫_ℝ ≠ 0 := fun k => by rw [k] at c12; simp at c12; tauto
  have b21 : ⟪f 2, g 1⟫_ℝ ≠ 0 := fun k => by rw [k] at c21; simp at c21; tauto
  have three : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases three m with rfl | rfl | rfl <;> rcases three n with rfl | rfl | rfl <;> first | assumption | exact absurd rfl ne

theorem sign_sq {r : ℝ} (h : r ≠ 0) : SignType.sign r * SignType.sign r = 1 := by
  rw [← sign_mul]; exact sign_pos (mul_self_pos.2 h)

theorem Touch.ne (h : Touch f g p q) {m n : Fin 3} (k : (m, n) ≠ (p, q)) : ⟪f m, g n⟫_ℝ ≠ 0 := by
  have := h.shift.table.1 (m - p) (n - q) (fun e => k (by
    rw [Prod.mk.injEq] at e ⊢; exact ⟨sub_eq_zero.1 e.1, sub_eq_zero.1 e.2⟩))
  simpa using this

/-- **Contact law**, (1) of 056by7: `o(F) o(G) = −S(i,c) S(a,j) S(b,d)`. -/
theorem contact_law (h : Touch f g p q) : ori f * ori g = -factor f g p q := by
  obtain ⟨-, e, -⟩ := h.shift.table
  rw [det_shift, det_shift] at e
  simp only [add_zero] at e
  have n := h.ne (m := p + 2) (n := q + 2) (slots p q).1
  have k := congrArg SignType.sign e
  rw [Left.sign_neg, sign_mul, sign_mul, sign_mul] at k
  unfold ori factor sg
  rw [← mul_one (SignType.sign (rows f).det * _), ← sign_sq n, ← mul_assoc, k, neg_mul]

/-- **Orthogonal rows**: `S(a,c) S(a,d) S(i,c) S(i,d) = −1`. -/
theorem row_law (h : Touch f g p q) :
    sg (f (p + 1)) (g (q + 1)) * sg (f (p + 1)) (g (q + 2)) * sg (f p) (g (q + 1)) * sg (f p) (g (q + 2)) = -1 := by
  obtain ⟨-, -, e⟩ := h.shift.table
  simp only [add_zero] at e
  have n1 := h.ne (m := p) (n := q + 2) (slots p q).2.1
  have n2 := h.ne (m := p + 1) (n := q + 2) (slots p q).2.2
  unfold sg
  rw [← sign_mul, ← sign_mul, ← sign_mul]
  refine sign_neg ?_
  have : ⟪f (p + 1), g (q + 1)⟫_ℝ * ⟪f (p + 1), g (q + 2)⟫_ℝ * ⟪f p, g (q + 1)⟫_ℝ * ⟪f p, g (q + 2)⟫_ℝ = -(⟪f p, g (q + 2)⟫_ℝ * ⟪f (p + 1), g (q + 2)⟫_ℝ) ^ 2 := by
    linear_combination (⟪f p, g (q + 2)⟫_ℝ * ⟪f (p + 1), g (q + 2)⟫_ℝ) * e
  rw [this]
  exact neg_neg_of_pos (by positivity)

/-- **Walks**: along `k` contacts the product of the factors is `(−1)^k o(first) o(last)`.  The slots may change at every step. -/
theorem walk_law {w : ℕ → Fin 3 → E} {p q : ℕ → Fin 3} (k : ℕ) (h0 : Orthonormal ℝ (w 0)) (h : ∀ m < k, Touch (w m) (w (m + 1)) (p m) (q m)) :
    ∏ m ∈ Finset.range k, factor (w m) (w (m + 1)) (p m) (q m) = (-1) ^ k * (ori (w 0) * ori (w k)) := by
  have sq : ∀ {f}, Orthonormal ℝ f → ori f * ori f = 1 := fun hf => sign_sq (det_ne hf)
  induction k with
  | zero => simp [sq h0]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih fun m hm => h m (by omega)]
    have t := h k (by omega)
    have c := contact_law t
    have s := sq t.left
    rw [show factor (w k) (w (k + 1)) (p k) (q k) = -(ori (w k) * ori (w (k + 1))) by rw [c, neg_neg]]
    generalize ori (w 0) = a at *; generalize ori (w k) = b at *; generalize ori (w (k + 1)) = d at *
    rw [pow_succ]; generalize ((-1 : SignType) ^ k) = e
    revert s; clear * -; revert a b d e; decide

/-- **Closed walks**: the product over `k` contacts is `(−1)^k`. -/
theorem closed_walk_law {w : ℕ → Fin 3 → E} {p q : ℕ → Fin 3} (k : ℕ) (h0 : Orthonormal ℝ (w 0)) (h : ∀ m < k, Touch (w m) (w (m + 1)) (p m) (q m)) (hk : w k = w 0) :
    ∏ m ∈ Finset.range k, factor (w m) (w (m + 1)) (p m) (q m) = (-1) ^ k := by
  rw [walk_law k h0 h, hk, show ori (w 0) * ori (w 0) = 1 from sign_sq (det_ne h0), mul_one]

/-! ### Section 2: paths without a listed frame -/

/-- **Path identity**: `i ⟂ j`, `h` a unit vector at right angles to both, `w ⟂ i`, `v ⟂ j`: `w·v = (w·h)(v·h)`. -/
theorem path_identity {i j h w v : E} (i0 : i ≠ 0) (j0 : j ≠ 0) (ij : ⟪i, j⟫_ℝ = 0) (ih : ⟪i, h⟫_ℝ = 0) (jh : ⟪j, h⟫_ℝ = 0) (hh : ⟪h, h⟫_ℝ = 1) (wi : ⟪w, i⟫_ℝ = 0) (vj : ⟪v, j⟫_ℝ = 0) :
    ⟪w, v⟫_ℝ = ⟪w, h⟫_ℝ * ⟪v, h⟫_ℝ := by
  have h0 : h ≠ 0 := by rintro rfl; rw [inner_zero_left] at hh; exact zero_ne_one hh
  rw [parseval i0 j0 h0 ij ih jh w v, wi, hh, real_inner_comm v j, vj, real_inner_comm v h]; ring

/-- The factor `w·h` is not zero when `w` is not on the line of `j`. -/
theorem normal_ne {i j h w : E} (i0 : i ≠ 0) (j0 : j ≠ 0) (ij : ⟪i, j⟫_ℝ = 0) (ih : ⟪i, h⟫_ℝ = 0) (jh : ⟪j, h⟫_ℝ = 0) (h0 : h ≠ 0) (wi : ⟪w, i⟫_ℝ = 0) (wj : ∀ c : ℝ, w ≠ c • j) : ⟪w, h⟫_ℝ ≠ 0 := by
  intro k
  refine wj (⟪w, j⟫_ℝ / ⟪j, j⟫_ℝ) (ext_inner_right ℝ fun z => ?_)
  rw [parseval i0 j0 h0 ij ih jh w z, wi, k, real_inner_smul_left]; ring

/-- `w` and `v` at the ends `i`, `j` of a right angle, `w` not on the line of `j`, `v` not on the line of `i`. -/
structure Ends (i j w v : E) : Prop where
  left : ⟪w, i⟫_ℝ = 0
  right : ⟪v, j⟫_ℝ = 0
  left_ne : ∀ c : ℝ, w ≠ c • j
  right_ne : ∀ c : ℝ, v ≠ c • i

/-- `w·v ≠ 0`; no normal is mentioned. -/
theorem path_ne {i j w v : E} (i0 : i ≠ 0) (j0 : j ≠ 0) (ij : ⟪i, j⟫_ℝ = 0) (k : Ends i j w v) : ⟪w, v⟫_ℝ ≠ 0 := by
  obtain ⟨n, n0, ni, nj⟩ := exists_perp i j
  have n1 : ‖n‖ ≠ 0 := norm_ne_zero_iff.2 n0
  have hh : ⟪‖n‖⁻¹ • n, ‖n‖⁻¹ • n⟫_ℝ = 1 := by rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have ih : ⟪i, ‖n‖⁻¹ • n⟫_ℝ = 0 := by rw [real_inner_smul_right, real_inner_comm, ni, mul_zero]
  have jh : ⟪j, ‖n‖⁻¹ • n⟫_ℝ = 0 := by rw [real_inner_smul_right, real_inner_comm, nj, mul_zero]
  have h0 : ‖n‖⁻¹ • n ≠ 0 := smul_ne_zero (inv_ne_zero n1) n0
  rw [path_identity i0 j0 ij ih jh hh k.left k.right]
  exact mul_ne_zero (normal_ne i0 j0 ij ih jh h0 k.left k.left_ne) (normal_ne j0 i0 (by rw [real_inner_comm]; exact ij) jh ih h0 k.right k.right_ne)

/-- **Four-sign rule**, (2) of 056by7: `S(w,v) S(a,c) S(a,v) S(w,c) = +1`. -/
theorem four_signs {i j w v a c : E} (i0 : i ≠ 0) (j0 : j ≠ 0) (ij : ⟪i, j⟫_ℝ = 0) (k : Ends i j w v) (k' : Ends i j a c) : sg w v * sg a c * sg a v * sg w c = 1 := by
  obtain ⟨n, n0, ni, nj⟩ := exists_perp i j
  have n1 : ‖n‖ ≠ 0 := norm_ne_zero_iff.2 n0
  have hh : ⟪‖n‖⁻¹ • n, ‖n‖⁻¹ • n⟫_ℝ = 1 := by rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have ih : ⟪i, ‖n‖⁻¹ • n⟫_ℝ = 0 := by rw [real_inner_smul_right, real_inner_comm, ni, mul_zero]
  have jh : ⟪j, ‖n‖⁻¹ • n⟫_ℝ = 0 := by rw [real_inner_smul_right, real_inner_comm, nj, mul_zero]
  have P := fun {w v : E} (h1 : ⟪w, i⟫_ℝ = 0) (h2 : ⟪v, j⟫_ℝ = 0) => path_identity i0 j0 ij ih jh hh h1 h2
  have a1 := path_ne i0 j0 ij k; have a2 := path_ne i0 j0 ij k'
  unfold sg
  rw [← sign_mul, ← sign_mul, ← sign_mul]
  refine sign_pos ?_
  have : ⟪w, v⟫_ℝ * ⟪a, c⟫_ℝ * ⟪a, v⟫_ℝ * ⟪w, c⟫_ℝ = (⟪w, v⟫_ℝ * ⟪a, c⟫_ℝ) ^ 2 := by
    rw [P k.left k.right, P k'.left k'.right, P k'.left k.right, P k.left k'.right]; ring
  rw [this]; positivity

/-- For two frames that touch, the followers `a = f (p+1)`, `c = g (q+1)` may be used in the four-sign rule. -/
theorem Touch.ends (h : Touch f g p q) : Ends (f p) (g q) (f (p + 1)) (g (q + 1)) := by
  have o := orthonormal_iff_ite.1 h.left; have o' := orthonormal_iff_ite.1 h.right
  have np : p + 1 ≠ p := (third p).1
  have nq : q + 1 ≠ q := (third q).1
  have s1 := h.ne (m := p + 1) (n := q + 1) (fun e => np (Prod.mk.inj e).1)
  have s2 := h.ne (m := p + 2) (n := q) (fun e => absurd (Prod.mk.inj e).1 (third p).2.1)
  have s3 := h.ne (m := p) (n := q + 2) (fun e => absurd (Prod.mk.inj e).2 (third q).2.1)
  refine ⟨by rw [o, ite_eq_right np], by rw [o', ite_eq_right nq], fun c e => ?_, fun c e => ?_⟩
  · have k : ⟪f (p + 1), g q⟫_ℝ = c := by rw [e, real_inner_smul_left, o', ite_eq_left rfl, mul_one]
    have z : ⟪f (p + 1), f (p + 2)⟫_ℝ = 0 := by rw [o, ite_eq_right (third p).2.2]
    rw [e, real_inner_smul_left, real_inner_comm] at z
    rcases mul_eq_zero.1 z with z | z
    · rw [e, z, zero_smul, inner_zero_left] at s1; exact s1 rfl
    · exact s2 z
  · have z : ⟪g (q + 1), g (q + 2)⟫_ℝ = 0 := by rw [o', ite_eq_right (third q).2.2]
    rw [e, real_inner_smul_left] at z
    rcases mul_eq_zero.1 z with z | z
    · rw [e, z, zero_smul, inner_zero_right] at s1; exact s1 rfl
    · exact s3 z

end SignField
