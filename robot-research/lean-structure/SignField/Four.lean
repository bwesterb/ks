import SignField.Classes
import Mathlib.Tactic

/-!
# Four rays (math-model 049l, section 2)

`12 = a, 13 = b, 14 = c, 23 = d, 24 = e, 34 = f`: the inner products of four unit vectors in 3-space.  The triangles: `A = abd`, `B = ace`, `C = bcf`, `D = def`.
-/

namespace SignField

/-- The hypotheses on the six inner products of four different unit vectors in 3-space, no two at a right angle, squares in `L`; `gram`: the 4 x 4 Gram determinant is 0. -/
structure Four (L : Subfield ℝ) (a b c d e f : ℝ) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  c0 : c ≠ 0
  d0 : d ≠ 0
  e0 : e ≠ 0
  f0 : f ≠ 0
  a2 : a ^ 2 ∈ L
  b2 : b ^ 2 ∈ L
  c2 : c ^ 2 ∈ L
  d2 : d ^ 2 ∈ L
  e2 : e ^ 2 ∈ L
  f2 : f ^ 2 ∈ L
  a1 : a ^ 2 < 1
  b1 : b ^ 2 < 1
  c1 : c ^ 2 < 1
  d1 : d ^ 2 < 1
  e1 : e ^ 2 < 1
  f1 : f ^ 2 < 1
  gram : 1 - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) + a ^ 2 * f ^ 2 + b ^ 2 * e ^ 2 + c ^ 2 * d ^ 2
    + 2 * (a * b * d + a * c * e + b * c * f + d * e * f) - 2 * (a * b * e * f + a * c * d * f + b * c * d * e) = 0

section Group
variable {G : Type*} [CommGroup G] {x y z : G}

theorem g_move (h : x * x = 1) : x * y = z ↔ y = x * z := by
  constructor
  · rintro rfl; rw [← mul_assoc, h, one_mul]
  · rintro rfl; rw [← mul_assoc, h, one_mul]

theorem g_eq (h : y * y = 1) : x * y = 1 ↔ x = y := by rw [mul_comm, g_move h, mul_one]

theorem g_cancel (h : y * y = 1) : x * y * y = x := by rw [mul_assoc, h, mul_one]

theorem g_cancel' (h : y * y = 1) : y * x * y = x := by rw [mul_comm y, g_cancel h]

end Group

open Classical in
/-- `r` if `s` is in the class of `w`, else 0. -/
noncomputable def pick (L : Subfield ℝ) (w s r : ℝ) : ℝ := if cl L s = cl L w then r else 0

variable {L : Subfield ℝ} {a b c d e f : ℝ}

namespace Four

/-- Exchange rays 1 and 2. -/
theorem swap12 (h : Four L a b c d e f) : Four L a d e b c f :=
  ⟨h.a0, h.d0, h.e0, h.b0, h.c0, h.f0, h.a2, h.d2, h.e2, h.b2, h.c2, h.f2, h.a1, h.d1, h.e1, h.b1, h.c1, h.f1, by linear_combination h.gram⟩

/-- Exchange rays 1 and 3. -/
theorem swap13 (h : Four L a b c d e f) : Four L d b f a e c :=
  ⟨h.d0, h.b0, h.f0, h.a0, h.e0, h.c0, h.d2, h.b2, h.f2, h.a2, h.e2, h.c2, h.d1, h.b1, h.f1, h.a1, h.e1, h.c1, by linear_combination h.gram⟩

/-- Exchange rays 1 and 4. -/
theorem swap14 (h : Four L a b c d e f) : Four L e f c d a b :=
  ⟨h.e0, h.f0, h.c0, h.d0, h.a0, h.b0, h.e2, h.f2, h.c2, h.d2, h.a2, h.b2, h.e1, h.f1, h.c1, h.d1, h.a1, h.b1, by linear_combination h.gram⟩

variable (h : Four L a b c d e f)
include h

theorem A0 : a * b * d ≠ 0 := mul_ne_zero (mul_ne_zero h.a0 h.b0) h.d0
theorem B0 : a * c * e ≠ 0 := mul_ne_zero (mul_ne_zero h.a0 h.c0) h.e0
theorem C0 : b * c * f ≠ 0 := mul_ne_zero (mul_ne_zero h.b0 h.c0) h.f0
theorem D0 : d * e * f ≠ 0 := mul_ne_zero (mul_ne_zero h.d0 h.e0) h.f0
theorem A2 : (a * b * d) ^ 2 ∈ L := by rw [mul_pow, mul_pow]; exact L.mul_mem (L.mul_mem h.a2 h.b2) h.d2
theorem B2 : (a * c * e) ^ 2 ∈ L := by rw [mul_pow, mul_pow]; exact L.mul_mem (L.mul_mem h.a2 h.c2) h.e2
theorem C2 : (b * c * f) ^ 2 ∈ L := by rw [mul_pow, mul_pow]; exact L.mul_mem (L.mul_mem h.b2 h.c2) h.f2
theorem D2 : (d * e * f) ^ 2 ∈ L := by rw [mul_pow, mul_pow]; exact L.mul_mem (L.mul_mem h.d2 h.e2) h.f2

/-- The four labels have sum (here: product) zero. -/
theorem labels : cl L (d * e * f) = cl L (a * b * d) * cl L (a * c * e) * cl L (b * c * f) := by
  rw [← cl_mul h.A0 h.B0, ← cl_mul (mul_ne_zero h.A0 h.B0) h.C0, cl_eq h.D0 (mul_ne_zero (mul_ne_zero h.A0 h.B0) h.C0)
    (by rw [mul_pow, mul_pow]; exact L.mul_mem (L.mul_mem h.A2 h.B2) h.C2)]
  rw [show d * e * f * (a * b * d * (a * c * e) * (b * c * f)) = a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 * e ^ 2 * f ^ 2 by ring]
  exact L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem h.a2 h.b2) h.c2) h.d2) h.e2) h.f2

/-- **The Gram expansion (1), one class at a time**: the seven terms in the class of `w`, for any `w ∉ L` in the class of one of the terms. -/
theorem class_terms {w : ℝ} (hw : w = a * b * d ∨ w = a * c * e ∨ w = b * c * f ∨ w = d * e * f ∨ w = a * c * d * f) (hn : cl L w ≠ 1) :
    open Classical in
    (if cl L (a * b * d) = cl L w then a * b * d else 0) + (if cl L (a * c * e) = cl L w then a * c * e else 0) +
    (if cl L (b * c * f) = cl L w then b * c * f else 0) + (if cl L (d * e * f) = cl L w then d * e * f else 0) -
    (if cl L (a * b * d) * cl L (a * c * e) = cl L w then b * c * d * e else 0) - (if cl L (a * b * d) * cl L (b * c * f) = cl L w then a * c * d * f else 0) -
    (if cl L (a * c * e) * cl L (b * c * f) = cl L w then a * b * e * f else 0) = 0 := by
  classical
  have n1 : b * c * d * e ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h.b0 h.c0) h.d0) h.e0
  have n2 : a * c * d * f ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h.a0 h.c0) h.d0) h.f0
  have n3 : a * b * e * f ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h.a0 h.b0) h.e0) h.f0
  have q1 : (b * c * d * e) ^ 2 ∈ L := by rw [mul_pow, mul_pow, mul_pow]; exact L.mul_mem (L.mul_mem (L.mul_mem h.b2 h.c2) h.d2) h.e2
  have q2 : (a * c * d * f) ^ 2 ∈ L := by rw [mul_pow, mul_pow, mul_pow]; exact L.mul_mem (L.mul_mem (L.mul_mem h.a2 h.c2) h.d2) h.f2
  have q3 : (a * b * e * f) ^ 2 ∈ L := by rw [mul_pow, mul_pow, mul_pow]; exact L.mul_mem (L.mul_mem (L.mul_mem h.a2 h.b2) h.e2) h.f2
  have k1 : cl L (a * b * d) * cl L (a * c * e) = cl L (-(b * c * d * e)) := by
    rw [cl_neg n1, ← cl_mul h.A0 h.B0, cl_eq (mul_ne_zero h.A0 h.B0) n1 q1, show a * b * d * (a * c * e) * (b * c * d * e) = a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 * e ^ 2 by ring]
    exact L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem h.a2 h.b2) h.c2) h.d2) h.e2
  have k2 : cl L (a * b * d) * cl L (b * c * f) = cl L (-(a * c * d * f)) := by
    rw [cl_neg n2, ← cl_mul h.A0 h.C0, cl_eq (mul_ne_zero h.A0 h.C0) n2 q2, show a * b * d * (b * c * f) * (a * c * d * f) = a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 * f ^ 2 by ring]
    exact L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem h.a2 h.b2) h.c2) h.d2) h.f2
  have k3 : cl L (a * c * e) * cl L (b * c * f) = cl L (-(a * b * e * f)) := by
    rw [cl_neg n3, ← cl_mul h.B0 h.C0, cl_eq (mul_ne_zero h.B0 h.C0) n3 q3, show a * c * e * (b * c * f) * (a * b * e * f) = a ^ 2 * b ^ 2 * c ^ 2 * e ^ 2 * f ^ 2 by ring]
    exact L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem h.a2 h.b2) h.c2) h.e2) h.f2
  let z : Fin 7 → ℝ := ![a * b * d, a * c * e, b * c * f, d * e * f, -(b * c * d * e), -(a * c * d * f), -(a * b * e * f)]
  have z0 : ∀ i, z i ≠ 0 := by
    intro i; fin_cases i
    exacts [h.A0, h.B0, h.C0, h.D0, neg_ne_zero.2 n1, neg_ne_zero.2 n2, neg_ne_zero.2 n3]
  have z2 : ∀ i, z i ^ 2 ∈ L := by
    intro i; fin_cases i
    exacts [h.A2, h.B2, h.C2, h.D2, by show (-(b * c * d * e)) ^ 2 ∈ L; rwa [neg_sq], by show (-(a * c * d * f)) ^ 2 ∈ L; rwa [neg_sq],
      by show (-(a * b * e * f)) ^ 2 ∈ L; rwa [neg_sq]]
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  have hs : ∑ i, z i ∈ L := by
    have : ∑ i, z i = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) - 1 - (a ^ 2 * f ^ 2 + b ^ 2 * e ^ 2 + c ^ 2 * d ^ 2)) / 2 := by
      simp only [Fin.sum_univ_succ, z]
      simp
      linear_combination h.gram / 2
    rw [this]
    exact L.div_mem (L.sub_mem (L.sub_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem h.a2 h.b2) h.c2) h.d2) h.e2) h.f2) L.one_mem)
      (L.add_mem (L.add_mem (L.mul_mem h.a2 h.f2) (L.mul_mem h.b2 h.e2)) (L.mul_mem h.c2 h.d2))) two
  obtain ⟨j, hj⟩ : ∃ j, cl L (z j) = cl L w := by
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨5, cl_neg n2⟩]
  have key := class_sum z z0 z2 hs (j := j) (fun m => hn (by rw [← hj]; exact (cl_eq_one (z0 j)).2 m))
  have key' : ∑ i, pick L w (z i) (z i) = 0 := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans key
    unfold pick
    by_cases c1 : z i * z j ∈ L
    · rw [ite_eq_left c1, ite_eq_left (((cl_eq (z0 i) (z0 j) (z2 j)).2 c1).trans hj)]
    · rw [ite_eq_right c1, ite_eq_right fun e => c1 ((cl_eq (z0 i) (z0 j) (z2 j)).1 (e.trans hj.symm))]
  have ng : ∀ s r, pick L w s (-r) = -pick L w s r := fun s r => by unfold pick; split_ifs <;> simp
  rw [k1, k2, k3]
  change pick L w _ _ + pick L w _ _ + pick L w _ _ + pick L w _ _ - pick L w _ _ - pick L w _ _ - pick L w _ _ = 0
  rw [Fin.sum_univ_seven] at key'
  change pick L w (a * b * d) (a * b * d) + pick L w (a * c * e) (a * c * e) + pick L w (b * c * f) (b * c * f) + pick L w (d * e * f) (d * e * f) +
    pick L w (-(b * c * d * e)) (-(b * c * d * e)) + pick L w (-(a * c * d * f)) (-(a * c * d * f)) + pick L w (-(a * b * e * f)) (-(a * b * e * f)) = 0 at key'
  rw [ng, ng, ng] at key'
  linear_combination key'

theorem not_all (hAB : cl L (a * b * d) ≠ cl L (a * c * e)) (hAC : cl L (a * b * d) ≠ cl L (b * c * f)) (hBC : cl L (a * c * e) ≠ cl L (b * c * f))
    (hD : cl L (d * e * f) = 1) : False := by
  classical
  have l := h.labels
  have sA := cl_sq h.A2; have sB := cl_sq h.B2; have sC := cl_sq h.C2
  rw [hD] at l
  have eC : cl L (b * c * f) = cl L (a * b * d) * cl L (a * c * e) := ((g_eq sC).1 l.symm).symm
  have eA : cl L (a * b * d) = cl L (a * c * e) * cl L (b * c * f) := by rw [eC, mul_comm (cl L (a * b * d)), ← mul_assoc, sB, one_mul]
  have eB : cl L (a * c * e) = cl L (a * b * d) * cl L (b * c * f) := by rw [eC, ← mul_assoc, sA, one_mul]
  have A1 : cl L (a * b * d) ≠ 1 := fun c1 => hBC (by rw [eB, c1, one_mul])
  have B1 : cl L (a * c * e) ≠ 1 := fun c1 => hAC (by rw [eA, c1, one_mul])
  have k1 := h.class_terms (Or.inl rfl) A1
  have k2 := h.class_terms (Or.inr (Or.inl rfl)) B1
  rw [hD, ← eA, ← eB, ← eC] at k1 k2
  simp only [hAB, hAC, hBC, hAB.symm, hAC.symm, hBC.symm, A1.symm, B1.symm, ite_true, ite_false] at k1 k2
  have d1 : d = e * f := by
    refine mul_left_cancel₀ (mul_ne_zero h.a0 h.b0) ?_; linear_combination k1
  have e1 : e = d * f := by
    refine mul_left_cancel₀ (mul_ne_zero h.a0 h.c0) ?_; linear_combination k2
  have : f ^ 2 = 1 := by
    refine mul_left_cancel₀ h.d0 ?_
    rw [mul_one]; nth_rw 2 [d1]; rw [e1]; ring
  exact absurd h.f1 (by rw [this]; exact lt_irrefl _)

/-- **The four labels occur in pairs.** -/
theorem pairs : (cl L (a * b * d) = cl L (a * c * e) ∧ cl L (b * c * f) = cl L (d * e * f)) ∨ (cl L (a * b * d) = cl L (b * c * f) ∧ cl L (a * c * e) = cl L (d * e * f)) ∨
    (cl L (a * b * d) = cl L (d * e * f) ∧ cl L (a * c * e) = cl L (b * c * f)) := by
  classical
  have l := h.labels
  have sA := cl_sq h.A2; have sB := cl_sq h.B2; have sC := cl_sq h.C2
  by_cases hAB : cl L (a * b * d) = cl L (a * c * e)
  · left; exact ⟨hAB, by rw [l, hAB, sB, one_mul]⟩
  by_cases hAC : cl L (a * b * d) = cl L (b * c * f)
  · right; left; exact ⟨hAC, by rw [l, hAC, g_cancel' sC]⟩
  by_cases hBC : cl L (a * c * e) = cl L (b * c * f)
  · right; right; exact ⟨by rw [l, hBC, g_cancel sC], hBC⟩
  exfalso
  have dA : cl L (d * e * f) ≠ cl L (a * b * d) := fun k => hBC (by
    rw [l] at k; exact (g_eq sC).1 (mul_eq_left.1 ((mul_assoc _ _ _).symm.trans k)))
  have dB : cl L (d * e * f) ≠ cl L (a * c * e) := fun k => hAC (by
    rw [l, mul_right_comm] at k; exact (g_eq sC).1 (mul_eq_right.1 k))
  have dC : cl L (d * e * f) ≠ cl L (b * c * f) := fun k => hAB (by
    rw [l] at k; exact (g_eq sB).1 (mul_eq_right.1 k))
  by_cases D1 : cl L (d * e * f) = 1
  · exact h.not_all hAB hAC hBC D1
  by_cases A1 : cl L (a * b * d) = 1
  · refine h.swap14.not_all ?_ ?_ ?_ ?_ <;>
      simp only [show e * f * d = d * e * f by ring, show e * c * a = a * c * e by ring, show f * c * b = b * c * f by ring, show d * a * b = a * b * d by ring]
    exacts [dB, dC, hBC, A1]
  by_cases B1 : cl L (a * c * e) = 1
  · refine h.swap13.not_all ?_ ?_ ?_ ?_ <;>
      simp only [show d * b * a = a * b * d by ring, show d * f * e = d * e * f by ring, show b * f * c = b * c * f by ring, show a * e * c = a * c * e by ring]
    exacts [fun k => dA k.symm, hAC, dC, B1]
  by_cases C1 : cl L (b * c * f) = 1
  · refine h.swap12.not_all ?_ ?_ ?_ ?_ <;>
      try simp only [show a * d * b = a * b * d by ring, show a * e * c = a * c * e by ring, ne_eq]
    exacts [hAB, fun k => dA k.symm, fun k => dB k.symm, C1]
  have k := h.class_terms (Or.inl rfl) A1
  have t1 : ¬cl L (a * b * d) * cl L (a * c * e) = cl L (a * b * d) := fun k => B1 (mul_eq_left.1 k)
  have t2 : ¬cl L (a * b * d) * cl L (b * c * f) = cl L (a * b * d) := fun k => C1 (mul_eq_left.1 k)
  have t3 : ¬cl L (a * c * e) * cl L (b * c * f) = cl L (a * b * d) := fun k => D1 (l.trans ((mul_assoc _ _ _).trans (by rw [k, sA])))
  simp only [Ne.symm hAB, Ne.symm hAC, dA, t1, t2, t3, ite_true, ite_false, add_zero, sub_zero] at k
  exact h.A0 k

/-- **Two different nonzero labels**, `P` on the triangles 123, 124 and `Q` on 134, 234: the signs are opposite and the four cross products have the same square. -/
theorem two_labels (hAB : cl L (a * b * d) = cl L (a * c * e)) (hAC : cl L (a * b * d) ≠ cl L (b * c * f)) (A1 : cl L (a * b * d) ≠ 1) (C1 : cl L (b * c * f) ≠ 1) :
    a * b * d = -(a * c * e) ∧ b * c * f = -(d * e * f) ∧ c ^ 2 = b ^ 2 ∧ d ^ 2 = b ^ 2 ∧ e ^ 2 = b ^ 2 := by
  classical
  have l := h.labels
  have sA := cl_sq h.A2; have sB := cl_sq h.B2; have sC := cl_sq h.C2
  have hD : cl L (d * e * f) = cl L (b * c * f) := by rw [l, hAB, sB, one_mul]
  have x2 : cl L (a * b * d) * cl L (b * c * f) ≠ cl L (a * b * d) := fun k => C1 (mul_eq_left.1 k)
  have x3 : cl L (a * b * d) * cl L (b * c * f) ≠ cl L (b * c * f) := fun k => A1 (mul_eq_right.1 k)
  have x4 : cl L (a * b * d) * cl L (b * c * f) ≠ 1 := fun k => hAC ((g_eq sC).1 k)
  have n2 : a * c * d * f ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h.a0 h.c0) h.d0) h.f0
  have q2 : (a * c * d * f) ^ 2 ∈ L := by rw [mul_pow, mul_pow, mul_pow]; exact L.mul_mem (L.mul_mem (L.mul_mem h.a2 h.c2) h.d2) h.f2
  have w : cl L (a * c * d * f) = cl L (a * b * d) * cl L (b * c * f) := by
    rw [← cl_mul h.A0 h.C0, eq_comm, cl_eq (mul_ne_zero h.A0 h.C0) n2 q2, show a * b * d * (b * c * f) * (a * c * d * f) = a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 * f ^ 2 by ring]
    exact L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem h.a2 h.b2) h.c2) h.d2) h.f2
  have k1 := h.class_terms (Or.inl rfl) A1
  have k2 := h.class_terms (Or.inr (Or.inr (Or.inl rfl))) C1
  have k3 := h.class_terms (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by rw [w]; exact x4)
  rw [w] at k3
  rw [hD, ← hAB, sA] at k1 k2 k3
  simp only [hAC, hAC.symm, x2, x3, x4, x2.symm, x3.symm, x4.symm, A1.symm, C1.symm, ite_true, ite_false, add_zero, sub_zero, zero_add, zero_sub] at k1 k2 k3
  have r1 : b * d = -(c * e) := mul_left_cancel₀ h.a0 (by linear_combination k1)
  have r2 : b * c = -(d * e) := mul_right_cancel₀ h.f0 (by linear_combination k2)
  have r3 : c * d = -(b * e) := mul_left_cancel₀ (mul_ne_zero h.a0 h.f0) (by linear_combination -k3)
  refine ⟨by linear_combination a * r1, by linear_combination f * r2, ?_, ?_, ?_⟩
  · refine mul_left_cancel₀ (mul_ne_zero h.d0 h.e0) ?_; linear_combination (c * e) * r3 - (b * e) * r1
  · refine mul_left_cancel₀ (mul_ne_zero h.c0 h.e0) ?_; linear_combination (d * e) * r3 - (b * e) * r2
  · refine mul_left_cancel₀ (mul_ne_zero h.c0 h.d0) ?_; linear_combination (d * e) * r1 - (b * d) * r2

/-- One common nonzero label: the four products have sum 0. -/
theorem one_label (hAB : cl L (a * b * d) = cl L (a * c * e)) (hAC : cl L (a * b * d) = cl L (b * c * f)) (A1 : cl L (a * b * d) ≠ 1) :
    a * b * d + a * c * e + b * c * f + d * e * f = 0 := by
  classical
  have sA := cl_sq h.A2
  have hD : cl L (d * e * f) = cl L (a * b * d) := by rw [h.labels, ← hAB, ← hAC, sA, one_mul]
  have k1 := h.class_terms (Or.inl rfl) A1
  rw [hD, ← hAB, ← hAC, sA] at k1
  simpa only [A1.symm, ite_true, ite_false, sub_zero] using k1

end Four
end SignField
