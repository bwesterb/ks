import TightFrame.Comb
import Mathlib.Data.Real.Basic

/-!
# The algebra (sections 3 and 4)

`Conf t D q`: what the geometry gives for the Gram matrix `D` of six unit centres, an orientation `t` and the four matchings `q`. -/

namespace TightFrame

structure Conf (t : Fin 6 → Fin 6 → Bool) (D : Fin 6 → Fin 6 → ℝ) (q : Fin 4 → Fin 3 → Pr) : Prop where
  symm : ∀ x y, D x y = D y x
  diag : ∀ x, D x x = 1
  /-- `D² = 2 D`. -/
  sq : ∀ x y, ∑ z, D x z * D z y = 2 * D x y
  ne : ∀ x y, t x y = true → D x y ≠ 0
  lt : ∀ x y, x ≠ y → D x y ^ 2 < 1
  /-- (3) -/
  tri : ∀ x y z, t x y = true → t x z = true → y ≠ z → D y z = D x y * D x z
  /-- (2) -/
  comp : ∀ e : Fin 6 → Fin 6, Function.Injective e →
    D (e 0) (e 1) * D (e 1) (e 2) * D (e 2) (e 0) = -(D (e 3) (e 4) * D (e 4) (e 5) * D (e 5) (e 3))
  arcs : ∀ k j, arc t (q k j) = true
  disj : ∀ k i j, i ≠ j → dis (q k i) (q k j) = true
  /-- The rays `p` of two arcs of one matching are orthogonal. -/
  orth : ∀ k i j, i ≠ j → let a := q k i; let b := q k j
    D a.1 b.1 - D a.1 a.2 * D a.2 b.1 - D b.1 b.2 * D a.1 b.2 + D a.1 a.2 * D b.1 b.2 * D a.2 b.2 = 0
  cover : ∀ a, arc t a = true → ∃ k j, q k j = a

/-- Other signs of the unit vectors. -/
theorem Conf.flip {t : Fin 6 → Fin 6 → Bool} {D : Fin 6 → Fin 6 → ℝ} {q : Fin 4 → Fin 3 → Pr} (h : Conf t D q) {s : Fin 6 → ℝ}
    (hs : ∀ x, s x * s x = 1) : Conf t (fun x y => s x * s y * D x y) q where
  symm x y := by rw [h.symm x y]; ring
  diag x := by rw [h.diag, hs]; ring
  sq x y := by
    have e : ∀ z, s x * s z * D x z * (s z * s y * D z y) = s x * s y * (D x z * D z y) := fun z => by
      linear_combination (s x * s y * D x z * D z y) * hs z
    simp only [e]; rw [← Finset.mul_sum, h.sq]; ring
  ne x y hxy := by
    have : ∀ x, s x ≠ 0 := fun x k => by have := hs x; rw [k] at this; norm_num at this
    exact mul_ne_zero (mul_ne_zero (this x) (this y)) (h.ne x y hxy)
  lt x y hxy := by
    have e : (s x * s y * D x y) ^ 2 = D x y ^ 2 := by
      linear_combination (s y * s y * D x y ^ 2) * hs x + D x y ^ 2 * hs y
    rw [e]; exact h.lt x y hxy
  tri x y z a b c := by rw [h.tri x y z a b c]; linear_combination (-(s y * s z * D x y * D x z)) * hs x
  comp e he := by
    have k : ∀ a b c : Fin 6, s a * s b * D a b * (s b * s c * D b c) * (s c * s a * D c a) = D a b * D b c * D c a := by
      intro a b c
      linear_combination (s b * s b * (s c * s c) * (D a b * D b c * D c a)) * hs a + (s c * s c * (D a b * D b c * D c a)) * hs b +
        (D a b * D b c * D c a) * hs c
    rw [k, k]; exact h.comp e he
  arcs := h.arcs
  disj := h.disj
  orth k i j hij := by
    have o := h.orth k i j hij
    dsimp only at o ⊢
    generalize q k i = a at o ⊢
    generalize q k j = b at o ⊢
    linear_combination (s a.1 * s b.1) * o - (s a.1 * s b.1 * D a.1 a.2 * D a.2 b.1) * hs a.2 -
      (s a.1 * s b.1 * D b.1 b.2 * D a.1 b.2) * hs b.2 +
      (s a.1 * s b.1 * D a.1 a.2 * D b.1 b.2 * D a.2 b.2) * (s b.2 * s b.2 * hs a.2 + hs b.2)
  cover := h.cover

theorem exists_sign {x : ℝ} (h : x ≠ 0) : ∃ s : ℝ, s * s = 1 ∧ 0 < s * x := by
  rcases lt_or_gt_of_ne h with k | k
  · exact ⟨-1, by norm_num, by linarith⟩
  · exact ⟨1, by norm_num, by linarith⟩

/-! ### The cyclic orientation (section 3) -/

/-- The block between two pairs. -/
theorem block {t p q r s : ℝ} (ht : 0 < t) (h1 : p * q = t) (h2 : r * s = t) (h3 : p * r + q * s = -(2 * t))
    (h4 : (p * r) * (q * s) = t ^ 2) : r = -q ∧ s = -p := by
  have e : p * r - q * s = 0 := by
    have : (p * r - q * s) ^ 2 = 0 := by
      linear_combination (p * r + q * s - 2 * t) * h3 - 4 * h4
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have p0 : p ≠ 0 := by rintro rfl; rw [zero_mul] at h1; exact ht.ne h1
  have q0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at h1; exact ht.ne h1
  exact ⟨mul_left_cancel₀ p0 (by linarith), mul_left_cancel₀ q0 (by linarith)⟩

theorem ge_of {t t' x y : ℝ} (ht : 0 < t) (ht' : 0 < t') (h : x + y = -(2 * t)) (h' : x * y = t' ^ 2) : t' ≤ t := by
  have : t' ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg (x - y)]
  exact (pow_le_pow_iff_left₀ ht'.le ht.le two_ne_zero).1 this

/-- Rank one: `u = v`. -/
theorem rank_one {t p q p' q' : ℝ} (ht : 0 < t) (h1 : p * q = t) (h2 : p' * q' = t) (h3 : p * p' = q * q') (h4 : q * p' = p * q') :
    p = q := by
  have p0' : p' ≠ 0 := by rintro rfl; rw [zero_mul] at h2; exact ht.ne h2
  have : (p - q) * (p + q) = 0 := by
    apply mul_left_cancel₀ p0'
    linear_combination p * h3 - q * h4
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · have : q = -p := by linarith
    rw [this] at h1; nlinarith [sq_nonneg p]

theorem cyc_false {D : Fin 6 → Fin 6 → ℝ} {q : Fin 4 → Fin 3 → Pr} (h : Conf cyc D q) : False := by
  -- signs: the three internal dots are positive
  obtain ⟨s3, a3, b3⟩ := exists_sign (x := D 0 3) (by
    rw [h.tri 2 0 3 (by decide) (by decide) (by decide)]
    exact mul_ne_zero (h.ne _ _ (by decide)) (h.ne _ _ (by decide)))
  obtain ⟨s4, a4, b4⟩ := exists_sign (x := D 1 4) (by
    rw [h.tri 0 1 4 (by decide) (by decide) (by decide)]
    exact mul_ne_zero (h.ne _ _ (by decide)) (h.ne _ _ (by decide)))
  obtain ⟨s5, a5, b5⟩ := exists_sign (x := D 2 5) (by
    rw [h.tri 1 2 5 (by decide) (by decide) (by decide)]
    exact mul_ne_zero (h.ne _ _ (by decide)) (h.ne _ _ (by decide)))
  have h' := h.flip (s := ![1, 1, 1, s3, s4, s5]) (by intro x; fin_cases x <;> simp [a3, a4, a5])
  have t0 : 0 < 1 * s3 * D 0 3 := by linarith
  have t1 : 0 < 1 * s4 * D 1 4 := by linarith
  have t2 : 0 < 1 * s5 * D 2 5 := by linarith
  generalize hD : (fun x y => ![1, 1, 1, s3, s4, s5] x * ![1, 1, 1, s3, s4, s5] y * D x y) = D' at h'
  rw [show 1 * s3 * D 0 3 = D' 0 3 by rw [← hD]; rfl] at t0
  rw [show 1 * s4 * D 1 4 = D' 1 4 by rw [← hD]; rfl] at t1
  rw [show 1 * s5 * D 2 5 = D' 2 5 by rw [← hD]; rfl] at t2
  clear hD b3 b4 b5 a3 a4 a5 h
  have h := h'; clear h'
  have T := fun x y z a b c => h.tri x y z a b c
  have e01 := T 0 1 4 (by decide) (by decide) (by decide)
  have e31 := T 3 1 4 (by decide) (by decide) (by decide)
  have e12 := T 1 2 5 (by decide) (by decide) (by decide)
  have e42 := T 4 2 5 (by decide) (by decide) (by decide)
  have e20 := T 2 0 3 (by decide) (by decide) (by decide)
  have e50 := T 5 0 3 (by decide) (by decide) (by decide)
  have S := fun x y => h.sq x y
  simp only [Fin.sum_univ_six] at S
  have s14 := S 1 4; have s25 := S 2 5; have s03 := S 0 3
  have s01 := S 0 1; have s04 := S 0 4; have s12 := S 1 2; have s15 := S 1 5; have s20 := S 2 0; have s23 := S 2 3
  have s00 := S 0 0
  rw [h.diag, h.diag] at s14 s25 s03 s01 s04 s12 s15 s20 s23
  rw [h.diag] at s00
  rw [h.symm 1 0, h.symm 1 3] at s14
  rw [h.symm 5 4] at s14
  rw [h.symm 2 1, h.symm 2 4] at s25
  rw [h.symm 0 2, h.symm 0 5] at s03
  rw [h.symm 2 1, h.symm 4 1, h.symm 5 1, h.symm 0 2, h.symm 0 5] at s01
  rw [h.symm 2 4, h.symm 5 4, h.symm 0 2, h.symm 0 5] at s04
  rw [h.symm 1 0, h.symm 1 3, h.symm 0 2, h.symm 3 2, h.symm 5 2] at s12
  rw [h.symm 1 0, h.symm 1 3, h.symm 0 5, h.symm 3 5] at s15
  rw [h.symm 2 1, h.symm 2 4, h.symm 1 0, h.symm 4 0, h.symm 3 0] at s20
  rw [h.symm 2 1, h.symm 2 4, h.symm 1 3, h.symm 4 3] at s23
  rw [h.symm 1 0, h.symm 2 0, h.symm 3 0, h.symm 4 0, h.symm 5 0, h.symm 0 2, h.symm 0 5] at s00
  have k1 : D' 1 2 * D' 4 2 + D' 1 5 * D' 4 5 = -(2 * D' 1 4) := by
    rw [h.symm 2 4] at s14; linear_combination s14 + e01 + e31
  have k2 : D' 2 0 * D' 5 0 + D' 2 3 * D' 5 3 = -(2 * D' 2 5) := by
    rw [h.symm 0 5, h.symm 3 5] at s25; linear_combination s25 + e12 + e42
  have k0 : D' 0 1 * D' 3 1 + D' 0 4 * D' 3 4 = -(2 * D' 0 3) := by
    rw [h.symm 1 3, h.symm 4 3] at s03; linear_combination s03 + e20 + e50
  have m1 : (D' 1 2 * D' 4 2) * (D' 1 5 * D' 4 5) = D' 2 5 ^ 2 := by
    linear_combination (-(D' 4 2 * D' 4 5)) * e12 - D' 2 5 * e42
  have m2 : (D' 2 0 * D' 5 0) * (D' 2 3 * D' 5 3) = D' 0 3 ^ 2 := by
    linear_combination (-(D' 5 0 * D' 5 3)) * e20 - D' 0 3 * e50
  have m0 : (D' 0 1 * D' 3 1) * (D' 0 4 * D' 3 4) = D' 1 4 ^ 2 := by
    linear_combination (-(D' 3 1 * D' 3 4)) * e01 - D' 1 4 * e31
  have g1 := ge_of t1 t2 k1 m1
  have g2 := ge_of t2 t0 k2 m2
  have g0 := ge_of t0 t1 k0 m0
  obtain ⟨t, ht⟩ : ∃ t, t = D' 0 3 := ⟨_, rfl⟩
  have q0 : D' 0 3 = t := ht.symm
  have q1 : D' 1 4 = t := by rw [ht]; linarith
  have q2 : D' 2 5 = t := by rw [ht]; linarith
  have tp : 0 < t := by rw [ht]; exact t0
  have q1' : D' 4 1 = t := by rw [h.symm, q1]
  have q2' : D' 5 2 = t := by rw [h.symm, q2]
  have q0' : D' 3 0 = t := by rw [h.symm, q0]
  rw [q1] at e01 e31 k1 m0
  rw [q2] at e12 e42 k2 m1
  rw [q0] at e20 e50 k0 m2
  obtain ⟨r1, r1'⟩ := block tp e12.symm e42.symm k1 m1
  obtain ⟨r2, r2'⟩ := block tp e20.symm e50.symm k2 m2
  obtain ⟨r0, r0'⟩ := block tp e01.symm e31.symm k0 m0
  -- `u = v` in the three blocks
  have w1 : D' 1 2 = D' 1 5 := rank_one (p' := D' 2 0) (q' := D' 2 3) tp e12.symm e20.symm
    (by rw [q0, q1, r0, r2] at s01; linear_combination s01) (by rw [q0, q1, r0', r1, r1', r2] at s04; linear_combination -s04)
  have w2 : D' 2 0 = D' 2 3 := rank_one (p' := D' 0 1) (q' := D' 0 4) tp e20.symm e01.symm
    (by rw [q1, q2, r1, r0] at s12; linear_combination s12) (by rw [q1, q2, r1', r0, r2, r2'] at s15; linear_combination -s15)
  have w0 : D' 0 1 = D' 0 4 := rank_one (p' := D' 1 2) (q' := D' 1 5) tp e01.symm e12.symm
    (by rw [q2, q0, r2, r1] at s20; linear_combination s20) (by rw [q2, q0, r2', r1, r0, r0'] at s23; linear_combination -s23)
  have v0 : D' 0 1 ^ 2 = t := by rw [sq]; nth_rewrite 2 [w0]; exact e01.symm
  have v1 : D' 1 2 ^ 2 = t := by rw [sq]; nth_rewrite 2 [w1]; exact e12.symm
  have v2 : D' 2 0 ^ 2 = t := by rw [sq]; nth_rewrite 2 [w2]; exact e20.symm
  rw [← w1] at r1; rw [← w2] at r2; rw [← w0] at r0
  have five : t ^ 2 + 4 * t = 1 := by
    rw [q0, r2, ← w0] at s00
    linear_combination s00 - 2 * v0 - 2 * v2
  -- a matching
  obtain ⟨i, j, hij, hi, hj⟩ := cyc_matching _ (h.arcs 0 0) (q 0 1) (by rw [h.arcs, h.disj 0 0 1 (by decide)]; rfl) (q 0 2)
    (by rw [h.arcs, h.disj 0 0 2 (by decide), h.disj 0 1 2 (by decide)]; rfl)
  have qe : ∀ i, (![q 0 0, q 0 1, q 0 2] : Fin 3 → Pr) i = q 0 i := by intro i; fin_cases i <;> rfl
  rw [qe] at hi hj
  have o := h.orth 0 i j hij
  have ai := h.arcs 0 i; have aj := h.arcs 0 j; have dd := h.disj 0 i j hij
  dsimp only at o
  generalize q 0 i = a at *
  generalize q 0 j = b at *
  obtain ⟨x, y⟩ := a
  obtain ⟨y', z⟩ := b
  have fin : ∀ X Y Z : ℝ, X ^ 2 = t → Y ^ 2 = t → Z ^ 2 = t → X * (1 - 2 * t) = Y * Z → False := by
    intro X Y Z hX hY hZ e
    have e2 : t * (1 - 2 * t) ^ 2 = t * t := by
      calc t * (1 - 2 * t) ^ 2 = (X * (1 - 2 * t)) ^ 2 := by rw [mul_pow, hX]
        _ = t * t := by rw [e, mul_pow, hY, hZ]
    have e3 := mul_left_cancel₀ tp.ne' e2
    have : t = 5 / 21 := by linarith
    rw [this] at five; norm_num at five
  have g1 : ∀ x : Fin 6, x.val % 3 = 0 → x = 0 ∨ x = 3 := by decide
  have g2 : ∀ x y : Fin 6, x.val % 3 = 0 → cyc x y = true → y = 1 ∨ y = 4 := by decide
  have g3 : ∀ y' z : Fin 6, y'.val % 3 = 1 → cyc y' z = true → (y' = 1 ∨ y' = 4) ∧ (z = 2 ∨ z = 5) := by decide
  have yy : y ≠ y' := by
    simp only [dis, Bool.and_eq_true, decide_eq_true_eq] at dd; exact dd.1.2
  have cx := g1 x hi
  obtain ⟨cy', cz⟩ := g3 y' z hj aj
  have cy : (y = 1 ∧ y' = 4) ∨ (y = 4 ∧ y' = 1) := by
    rcases g2 x y hi ai with e | e <;> rcases cy' with e' | e'
    exacts [(yy (e.trans e'.symm)).elim, Or.inl ⟨e, e'⟩, Or.inr ⟨e, e'⟩, (yy (e.trans e'.symm)).elim]
  have z02 : D' 0 2 = D' 2 0 := h.symm _ _
  have z05 : D' 0 5 = -D' 2 0 := by rw [h.symm, r2]
  have z32 : D' 3 2 = D' 2 0 := by rw [h.symm, w2]
  have z35 : D' 3 5 = -D' 2 0 := by rw [h.symm, r2']
  have w0' := w0.symm; have w1' := w1.symm
  rcases cx with rfl | rfl <;> rcases cy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases cz with rfl | rfl <;>
    simp only [q1, q1', r0, r0', r1, r1', z02, z05, z32, z35, w0', w1'] at o
  · exact fin (D' 0 1) (-D' 1 2) (D' 2 0) v0 (by rw [neg_sq, v1]) v2 (by linear_combination o + D' 0 1 * v1)
  · exact fin (D' 0 1) (-D' 1 2) (-D' 2 0) v0 (by rw [neg_sq, v1]) (by rw [neg_sq, v2]) (by linear_combination o + D' 0 1 * v1)
  · exact fin (D' 0 1) (D' 1 2) (D' 2 0) v0 v1 v2 (by linear_combination o + D' 0 1 * v1)
  · exact fin (D' 0 1) (D' 1 2) (-D' 2 0) v0 v1 (by rw [neg_sq, v2]) (by linear_combination o + D' 0 1 * v1)
  · exact fin (-D' 0 1) (-D' 1 2) (D' 2 0) (by rw [neg_sq, v0]) (by rw [neg_sq, v1]) v2 (by linear_combination o - D' 0 1 * v1)
  · exact fin (-D' 0 1) (-D' 1 2) (-D' 2 0) (by rw [neg_sq, v0]) (by rw [neg_sq, v1]) (by rw [neg_sq, v2]) (by linear_combination o - D' 0 1 * v1)
  · exact fin (-D' 0 1) (D' 1 2) (D' 2 0) (by rw [neg_sq, v0]) v1 v2 (by linear_combination o - D' 0 1 * v1)
  · exact fin (-D' 0 1) (D' 1 2) (-D' 2 0) (by rw [neg_sq, v0]) v1 (by rw [neg_sq, v2]) (by linear_combination o - D' 0 1 * v1)

end TightFrame
