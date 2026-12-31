import ThirtyContacts.Statement

/-!
# Section 2 of 056bp21: the sign equations hold for real rays

READ THIS.  `signs_of_real`: for unit vectors on different real rays, all equations of `SignEquations` hold, also when `G` has only some of the right angles.  `no_rays`: so if the equations have
no solution, there are no such rays.  `refuted`: the elimination in `dense_signs.hpp` is a proof that there is no solution.  Nothing is assumed.
The single statements for vectors: `contact_nonzero`, `row_negative`, `cofactor_sign`, `path_product`, `four_dots`.
-/

open scoped InnerProductSpace
open TriangleRules SignField

namespace ThirtyContacts

/-! ### Real vectors -/

variable {f g : Fin 3 → E} {p q : Fin 3}

/-- Two orthonormal frames without a common line that have a right angle touch in the sense of 056by7. -/
theorem touch (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (d : ∀ k l, ∀ r : ℝ, g l ≠ r • f k) (z : ⟪f p, g q⟫_ℝ = 0) : Touch f g p q where
  left := hf
  right := hg
  zero := z
  apart := fun m => ⟨fun e => d p m 1 (by rw [one_smul, e]), fun e => d p m (-1) (by rw [neg_one_smul, e, neg_neg])⟩
  apart' := fun m => ⟨fun e => d m q 1 (by rw [one_smul, e]), fun e => d m q (-1) (by rw [neg_one_smul, e])⟩

/-- **The other eight dots are not zero.** -/
theorem contact_nonzero (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (d : ∀ k l, ∀ r : ℝ, g l ≠ r • f k) (z : ⟪f p, g q⟫_ℝ = 0) {k l : Fin 3} (h : (k, l) ≠ (p, q)) : ⟪f k, g l⟫_ℝ ≠ 0 :=
  (touch hf hg d z).ne h

/-- **A rectangle with the row of the contact is negative**: rows `p` and `k ≠ p`, the two columns other than `q`. -/
theorem row_negative (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (d : ∀ k l, ∀ r : ℝ, g l ≠ r • f k) (z : ⟪f p, g q⟫_ℝ = 0) {k : Fin 3} (h : k ≠ p) :
    ⟪f k, g (q + 1)⟫_ℝ * ⟪f k, g (q + 2)⟫_ℝ * ⟪f p, g (q + 1)⟫_ℝ * ⟪f p, g (q + 2)⟫_ℝ < 0 := by
  have o : ⟪f p, f k⟫_ℝ = 0 := hf.2 h.symm
  have n1 := contact_nonzero hf hg d z (k := k) (l := q + 1) fun e => h (Prod.mk.inj e).1
  have n2 := contact_nonzero hf hg d z (k := p) (l := q + 1) fun e => (third q).1 (Prod.mk.inj e).2
  have e : ⟪f p, g q⟫_ℝ * ⟪f k, g q⟫_ℝ + ⟪f p, g (q + 1)⟫_ℝ * ⟪f k, g (q + 1)⟫_ℝ + ⟪f p, g (q + 2)⟫_ℝ * ⟪f k, g (q + 2)⟫_ℝ = 0 := by
    have m : rows g * (rows g).transpose = 1 := rows_orth hg
    have m' : (rows g).transpose * rows g = 1 := mul_eq_one_comm.1 m
    have t : (rows f * (rows g).transpose) * (rows f * (rows g).transpose).transpose = rows f * (rows f).transpose := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (rows g).transpose, m', Matrix.one_mul]
    have t := congrFun (congrFun t p) k
    rw [rows_mul, o, Matrix.mul_apply] at t
    simp only [Matrix.transpose_apply, rows_mul] at t
    rw [← t, ← Equiv.sum_comp (Equiv.addLeft q), Fin.sum_univ_three]
    simp
  rw [z, zero_mul, zero_add] at e
  have : ⟪f k, g (q + 1)⟫_ℝ * ⟪f k, g (q + 2)⟫_ℝ * ⟪f p, g (q + 1)⟫_ℝ * ⟪f p, g (q + 2)⟫_ℝ = -(⟪f p, g (q + 1)⟫_ℝ * ⟪f k, g (q + 1)⟫_ℝ) ^ 2 := by
    linear_combination (⟪f p, g (q + 1)⟫_ℝ * ⟪f k, g (q + 1)⟫_ℝ) * e
  rw [this]; exact neg_neg_of_pos (by positivity)

/-- **Three-edge paths**: `w·v = (w·n)(v·n)`, and no factor is zero. -/
theorem path_product {i j n w v : E} (i0 : i ≠ 0) (j0 : j ≠ 0) (ij : ⟪i, j⟫_ℝ = 0) (hn : ‖n‖ = 1) (i_n : ⟪i, n⟫_ℝ = 0) (j_n : ⟪j, n⟫_ℝ = 0) (wi : ⟪w, i⟫_ℝ = 0) (vj : ⟪v, j⟫_ℝ = 0)
    (wj : ∀ c : ℝ, w ≠ c • j) (vi : ∀ c : ℝ, v ≠ c • i) : ⟪w, v⟫_ℝ = ⟪w, n⟫_ℝ * ⟪v, n⟫_ℝ ∧ ⟪w, n⟫_ℝ ≠ 0 ∧ ⟪v, n⟫_ℝ ≠ 0 := by
  have nn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have n0 : n ≠ 0 := by rintro rfl; rw [norm_zero] at hn; exact zero_ne_one hn
  exact ⟨path_identity i0 j0 ij i_n j_n nn wi vj, normal_ne i0 j0 ij i_n j_n n0 wi wj, normal_ne j0 i0 (by rw [real_inner_comm]; exact ij) j_n i_n n0 vj vi⟩

/-- **Two paths over the same right angle**: the four dots are not zero and their product is positive. -/
theorem four_dots {i j w v a d : E} (i0 : i ≠ 0) (j0 : j ≠ 0) (ij : ⟪i, j⟫_ℝ = 0) (wi : ⟪w, i⟫_ℝ = 0) (ai : ⟪a, i⟫_ℝ = 0) (vj : ⟪v, j⟫_ℝ = 0) (dj : ⟪d, j⟫_ℝ = 0) (wj : ∀ c : ℝ, w ≠ c • j)
    (aj : ∀ c : ℝ, a ≠ c • j) (vi : ∀ c : ℝ, v ≠ c • i) (di : ∀ c : ℝ, d ≠ c • i) : 0 < ⟪w, v⟫_ℝ * ⟪w, d⟫_ℝ * ⟪a, v⟫_ℝ * ⟪a, d⟫_ℝ := by
  have k := four_signs i0 j0 ij (w := w) (v := v) (a := a) (c := d) ⟨wi, vj, wj, vi⟩ ⟨ai, dj, aj, di⟩
  unfold SignField.sg at k
  rw [← sign_mul, ← sign_mul, ← sign_mul, sign_eq_one_iff] at k
  linarith

/-- **The orientation at a contact**: `det f · det g` has the sign of `-(i·c)(a·j)(u·d)`. -/
theorem cofactor_sign (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (d : ∀ k l, ∀ r : ℝ, g l ≠ r • f k) (z : ⟪f p, g q⟫_ℝ = 0) :
    (rows f).det * (rows g).det * (⟪f p, g (q + 1)⟫_ℝ * ⟪f (p + 1), g q⟫_ℝ * ⟪f (p + 2), g (q + 2)⟫_ℝ) < 0 := by
  have k := contact_law (touch hf hg d z)
  have n1 := det_ne hf; have n2 := det_ne hg
  have m1 := contact_nonzero hf hg d z (k := p) (l := q + 1) fun e => (third q).1 (Prod.mk.inj e).2
  have m2 := contact_nonzero hf hg d z (k := p + 1) (l := q) fun e => (third p).1 (Prod.mk.inj e).1
  have m3 := contact_nonzero hf hg d z (k := p + 2) (l := q + 2) fun e => (third p).2.1 (Prod.mk.inj e).1
  unfold ori factor SignField.sg at k
  rw [← sign_mul, ← sign_mul, ← sign_mul] at k
  rw [← sign_eq_neg_one_iff, sign_mul, k, neg_mul, SignField.sign_sq (mul_ne_zero (mul_ne_zero m1 m2) m3)]

/-! ### Bits -/

theorem bit_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) : bit (r * s) = bit r + bit s := by
  unfold bit
  rcases lt_or_gt_of_ne hr with h | h <;> rcases lt_or_gt_of_ne hs with k | k
  · rw [ite_eq_right (not_lt.2 (mul_pos_of_neg_of_neg h k).le), ite_eq_left h, ite_eq_left k]; decide
  · rw [ite_eq_left (mul_neg_of_neg_of_pos h k), ite_eq_left h, ite_eq_right (not_lt.2 k.le)]; decide
  · rw [ite_eq_left (mul_neg_of_pos_of_neg h k), ite_eq_right (not_lt.2 h.le), ite_eq_left k]; decide
  · rw [ite_eq_right (not_lt.2 (mul_pos h k).le), ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 k.le)]; decide

theorem bit_neg {r : ℝ} (h : r < 0) : bit r = 1 := ite_eq_left h
theorem bit_pos {r : ℝ} (h : 0 < r) : bit r = 0 := ite_eq_right (not_lt.2 h.le)

theorem bit4 {r s t u : ℝ} (h : r * s * t * u ≠ 0) : bit (r * s * t * u) = bit r + bit s + bit t + bit u := by
  have h1 := left_ne_zero_of_mul h; have h2 := left_ne_zero_of_mul h1
  rw [bit_mul h1 (right_ne_zero_of_mul h), bit_mul h2 (right_ne_zero_of_mul h1), bit_mul (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)]

variable {V B : Type*} {G : SimpleGraph V} {t : B → Fin 3 → V} {x : V → E}

theorem Rays.frame (h : Rays G t x) (b : B) : Orthonormal ℝ fun k => x (t b k) := ⟨fun _ => h.unit _, fun k l kl => h.right _ _ (h.base b k l kl)⟩

/-- **Section 2 is right**: the signs of the dot products and of the orientations of real rays solve all the equations. -/
theorem signs_of_real (h : Rays G t x) : SignEquations G t (fun v w => bit ⟪x v, x w⟫_ℝ) fun b => bit (rows fun k => x (t b k)).det := by
  have n0 : ∀ v, x v ≠ 0 := fun v e => by have := h.unit v; rw [e, norm_zero] at this; exact zero_ne_one this
  have dis : ∀ {b b'}, (∀ k l, t b k ≠ t b' l) → ∀ k l, ∀ r : ℝ, x (t b' l) ≠ r • x (t b k) := fun d k l => h.lines _ _ (d k l)
  have adj : ∀ {v w}, G.Adj v w → ⟪x v, x w⟫_ℝ = 0 := fun a => h.right _ _ a
  refine ⟨fun v w => by simp only [real_inner_comm], fun v => ?_, fun b b' d p q e => ?_, fun b b' d p q e => ?_, fun b b' d p q e => ?_, fun b b' d p q e => ?_, fun i j n w v ij i_n j_n wi vj wj vi => ?_,
    fun i j w v a d ij wi vj ai dj wj aj vi di => ?_⟩
  · exact bit_pos (by rw [real_inner_self_eq_norm_sq, h.unit]; norm_num)
  · have k := row_negative (h.frame b) (h.frame b') (dis d) (adj e) (third p).1
    rw [← bit4 k.ne]; exact bit_neg k
  · have k := row_negative (h.frame b) (h.frame b') (dis d) (adj e) (third p).2.1
    rw [← bit4 k.ne]; exact bit_neg k
  · have k := row_negative (h.frame b') (h.frame b) (dis fun k l => (d l k).symm) (adj e.symm) (third q).1
    simp only [real_inner_comm (x (t b _)) (x (t b' _))] at k
    simp only [real_inner_comm] at k ⊢
    rw [← bit4 k.ne]; exact bit_neg k
  · have k := cofactor_sign (h.frame b) (h.frame b') (dis d) (adj e)
    have m1 := left_ne_zero_of_mul k.ne; have m2 := right_ne_zero_of_mul k.ne
    have m3 := left_ne_zero_of_mul m2
    have e := bit_neg k
    rw [bit_mul m1 m2, bit_mul (left_ne_zero_of_mul m1) (right_ne_zero_of_mul m1), bit_mul m3 (right_ne_zero_of_mul m2), bit_mul (left_ne_zero_of_mul m3) (right_ne_zero_of_mul m3)] at e
    rw [← e]; ring
  · obtain ⟨e, n1, n2⟩ := path_product (n0 i) (n0 j) (adj ij) (h.unit n) (adj i_n) (adj j_n) (adj wi) (adj vj) (h.lines _ _ wj.symm) (h.lines _ _ vi.symm)
    simp only [e, bit_mul n1 n2]
    generalize bit _ = r; generalize bit _ = s; revert r s; decide
  · have k := four_dots (n0 i) (n0 j) (adj ij) (adj wi) (adj ai) (adj vj) (adj dj) (h.lines _ _ wj.symm) (h.lines _ _ aj.symm) (h.lines _ _ vi.symm) (h.lines _ _ di.symm)
    rw [← bit4 k.ne']; exact bit_pos k

/-- **How a search uses it**: if the equations have no solution, there are no real rays with these right angles, whatever further right angles there may be. -/
theorem no_rays (h : ∀ σ ω, ¬SignEquations G t σ ω) (x : V → E) : ¬Rays G t x := fun k => h _ _ (signs_of_real k)

/-- Equations stay true when right angles are added, so an early rejection is final. -/
theorem SignEquations.mono {G' : SimpleGraph V} {σ : V → V → ZMod 2} {ω : B → ZMod 2} (h : SignEquations G' t σ ω) (le : G ≤ G') : SignEquations G t σ ω where
  symm := h.symm
  self := h.self
  row := fun b b' d p q e => h.row b b' d p q (le e)
  row' := fun b b' d p q e => h.row' b b' d p q (le e)
  column := fun b b' d p q e => h.column b b' d p q (le e)
  cofactor := fun b b' d p q e => h.cofactor b b' d p q (le e)
  normal := fun i j n w v a1 a2 a3 a4 a5 => h.normal i j n w v (le a1) (le a2) (le a3) (le a4) (le a5)
  path := fun i j w v a d a1 a2 a3 a4 a5 => h.path i j w v a d (le a1) (le a2) (le a3) (le a4) (le a5)

/-- **The elimination is sound**: equations `Σ cₖ sₖ = r` over the field with two elements; if some of them add up to `0 = 1`, there is no solution. -/
theorem refuted {ι κ : Type*} [Fintype κ] (c : ι → κ → ZMod 2) (r : ι → ZMod 2) (S : Finset ι) (left : ∀ k, ∑ i ∈ S, c i k = 0) (right : ∑ i ∈ S, r i = 1) (s : κ → ZMod 2) :
    ¬∀ i ∈ S, ∑ k, c i k * s k = r i := fun h => by
  have e : ∑ i ∈ S, ∑ k, c i k * s k = 1 := (Finset.sum_congr rfl h).trans right
  rw [Finset.sum_comm] at e
  simp only [← Finset.sum_mul, left, zero_mul, Finset.sum_const_zero] at e
  exact zero_ne_one e

end ThirtyContacts
