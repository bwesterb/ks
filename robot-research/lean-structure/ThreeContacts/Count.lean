import ThreeContacts.Poly

/-!
# Counting: at most eight solutions of the two equations on the two circles

Every solution gives a root `z = c + i u` of the eliminant.  Where `H ≠ 0` there is one solution over
`z`; where `H = 0` there are at most two, and `z` is at least a double root.
-/

open Polynomial

namespace ThreeContacts

/-- The two circles and the two contacts, for `q = (c, u, y, s)`. -/
def Data.Sol (p : Data ℂ) (q : ℂ × ℂ × ℂ × ℂ) : Prop :=
  q.1 ^ 2 + q.2.1 ^ 2 = 1 ∧ q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 1 ∧
  p.A * q.2.2.1 - q.2.1 * q.2.2.2 = -(p.B * q.1) ∧
  (p.γ * p.d + p.e * (p.a * q.2.1 - p.b * q.1)) * q.2.2.1 +
    (p.γ * p.e - p.d * (p.a * q.2.1 - p.b * q.1)) * q.2.2.2 = -(p.δ * (p.a * q.1 + p.b * q.2.1))

/-- The point `z = c + i u`. -/
noncomputable def zz (q : ℂ × ℂ × ℂ × ℂ) : ℂ := q.1 + Complex.I * q.2.1

variable {p : Data ℂ} {q r : ℂ × ℂ × ℂ × ℂ}

theorem inv_z (h : q.1 ^ 2 + q.2.1 ^ 2 = 1) : zz q * (q.1 - Complex.I * q.2.1) = 1 := by
  unfold zz; linear_combination h - q.2.1 ^ 2 * Complex.I_sq

theorem z_ne (h : q.1 ^ 2 + q.2.1 ^ 2 = 1) : zz q ≠ 0 := left_ne_zero_of_mul_eq_one (inv_z h)

theorem cc_z (h : q.1 ^ 2 + q.2.1 ^ 2 = 1) : cc.eval (zz q) = zz q * q.1 := by
  rw [eval_cc]; unfold zz
  linear_combination -h / 2 + q.2.1 ^ 2 * Complex.I_sq / 2

theorem uu_z (h : q.1 ^ 2 + q.2.1 ^ 2 = 1) : uu.eval (zz q) = zz q * q.2.1 := by
  rw [eval_uu]; unfold zz
  linear_combination -(Complex.I / 2) * h -
    (q.1 * q.2.1 + Complex.I * q.2.1 ^ 2 / 2) * Complex.I_sq

theorem same_z (hq : q.1 ^ 2 + q.2.1 ^ 2 = 1) (hr : r.1 ^ 2 + r.2.1 ^ 2 = 1) (h : zz q = zz r) :
    q.1 = r.1 ∧ q.2.1 = r.2.1 := by
  constructor <;> refine mul_left_cancel₀ (z_ne hq) ?_
  · rw [← cc_z hq, h, cc_z hr]
  · rw [← uu_z hq, h, uu_z hr]

theorem eval_H (z : ℂ) (c u : ℂ) (hc : cc.eval z = z * c) (hu : uu.eval z = z * u) :
    (p.poly.H X cc uu).eval z = z ^ 2 * p.H 1 c u := by
  simp [Data.H, Data.poly, hc, hu]; ring

theorem eval_N (z : ℂ) (c u : ℂ) (hc : cc.eval z = z * c) (hu : uu.eval z = z * u) :
    (p.poly.N X cc uu).eval z = z ^ 2 * p.N 1 c u := by
  simp [Data.N, Data.poly, hc, hu]; ring

theorem eval_M (z : ℂ) (c u : ℂ) (hc : cc.eval z = z * c) (hu : uu.eval z = z * u) :
    (p.poly.M X cc uu).eval z = z ^ 2 * p.M 1 c u := by
  simp [Data.M, Data.poly, hc, hu]; ring

/-- Cramer's rule. -/
theorem cramer (h : p.Sol q) : p.N 1 q.1 q.2.1 = p.H 1 q.1 q.2.1 * q.2.2.1 ∧
    p.M 1 q.1 q.2.1 = p.H 1 q.1 q.2.1 * q.2.2.2 := by
  obtain ⟨-, -, h1, h2⟩ := h
  simp only [Data.H, Data.N, Data.M]
  constructor
  · linear_combination -(p.γ * p.e - p.d * (p.a * q.2.1 - p.b * q.1)) * h1 - q.2.1 * h2
  · linear_combination (p.γ * p.d + p.e * (p.a * q.2.1 - p.b * q.1)) * h1 - p.A * h2

/-- The eliminant. -/
noncomputable def Data.elim (p : Data ℂ) : ℂ[X] :=
  p.poly.N X cc uu ^ 2 + p.poly.M X cc uu ^ 2 - p.poly.H X cc uu ^ 2

theorem root (h : p.Sol q) : p.elim.IsRoot (zz q) := by
  have hc := cc_z h.1
  have hu := uu_z h.1
  obtain ⟨h1, h2⟩ := cramer h
  rw [IsRoot, Data.elim, eval_sub, eval_add, eval_pow, eval_pow, eval_pow, eval_H _ _ _ hc hu,
    eval_N _ _ _ hc hu, eval_M _ _ _ hc hu, h1, h2]
  linear_combination (zz q ^ 4 * p.H 1 q.1 q.2.1 ^ 2) * h.2.1

theorem double (hp : p.Good) (h : p.Sol q) (h0 : p.H 1 q.1 q.2.1 = 0) :
    2 ≤ p.elim.rootMultiplicity (zz q) := by
  have hc := cc_z h.1
  have hu := uu_z h.1
  obtain ⟨h1, h2⟩ := cramer h
  rw [h0, zero_mul] at h1 h2
  have dH : X - C (zz q) ∣ p.poly.H X cc uu := dvd_iff_isRoot.2 (by
    rw [IsRoot, eval_H _ _ _ hc hu, h0, mul_zero])
  have dN : X - C (zz q) ∣ p.poly.N X cc uu := dvd_iff_isRoot.2 (by
    rw [IsRoot, eval_N _ _ _ hc hu, h1, mul_zero])
  have dM : X - C (zz q) ∣ p.poly.M X cc uu := dvd_iff_isRoot.2 (by
    rw [IsRoot, eval_M _ _ _ hc hu, h2, mul_zero])
  exact (le_rootMultiplicity_iff (elim_ne hp)).2
    (dvd_sub (dvd_add (pow_dvd_pow_of_dvd dN 2) (pow_dvd_pow_of_dvd dM 2)) (pow_dvd_pow_of_dvd dH 2))

theorem one_of_H (hq : p.Sol q) (hr : p.Sol r) (h : zz q = zz r) (h0 : p.H 1 q.1 q.2.1 ≠ 0) :
    q = r := by
  obtain ⟨e1, e2⟩ := same_z hq.1 hr.1 h
  obtain ⟨n1, m1⟩ := cramer hq
  obtain ⟨n2, m2⟩ := cramer hr
  rw [← e1, ← e2] at n2 m2
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext (mul_left_cancel₀ h0 (n1.symm.trans n2))
    (mul_left_cancel₀ h0 (m1.symm.trans m2))))

/-- A line meets the circle in at most two points. -/
theorem two_of_line (hp : p.Good) {q r t : ℂ × ℂ × ℂ × ℂ} (hq : p.Sol q) (hr : p.Sol r) (ht : p.Sol t)
    (h1 : zz q = zz r) (h2 : zz q = zz t) : q = r ∨ q = t ∨ r = t := by
  obtain ⟨e1, e2⟩ := same_z hq.1 hr.1 h1
  obtain ⟨f1, f2⟩ := same_z hq.1 ht.1 h2
  obtain ⟨c, u, y1, s1⟩ := q
  obtain ⟨c2, u2, y2, s2⟩ := r
  obtain ⟨c3, u3, y3, s3⟩ := t
  dsimp only at e1 e2 f1 f2
  subst e1 e2 f1 f2
  obtain ⟨k, a1, a2, -⟩ := hq
  obtain ⟨-, b1, b2, -⟩ := hr
  obtain ⟨-, c1, c2, -⟩ := ht
  dsimp only at k a1 a2 b1 b2 c1 c2
  have A0 := hp.A0
  -- equal `s` gives equal points
  have eqs : ∀ y s y' s' : ℂ, p.A * y - u * s = -(p.B * c) → p.A * y' - u * s' = -(p.B * c) →
      s = s' → ((c, u, y, s) : ℂ × ℂ × ℂ × ℂ) = (c, u, y', s') := fun y s y' s' h h' e => by
    subst e
    rw [show y = y' from mul_left_cancel₀ A0 (by linear_combination h - h')]
  by_contra H
  push Not at H
  have s12 : s1 - s2 ≠ 0 := fun e => H.1 (eqs _ _ _ _ a2 b2 (sub_eq_zero.1 e))
  have s13 : s1 - s3 ≠ 0 := fun e => H.2.1 (eqs _ _ _ _ a2 c2 (sub_eq_zero.1 e))
  have s23 : s2 - s3 ≠ 0 := fun e => H.2.2 (eqs _ _ _ _ b2 c2 (sub_eq_zero.1 e))
  have quad : ∀ y s : ℂ, y ^ 2 + s ^ 2 = 1 → p.A * y - u * s = -(p.B * c) →
      (u ^ 2 + p.A ^ 2) * s ^ 2 - 2 * u * p.B * c * s + ((p.B * c) ^ 2 - p.A ^ 2) = 0 :=
    fun y s h h' => by
      linear_combination p.A ^ 2 * h - (p.A * y + u * s - p.B * c) * h'
  have q1 := quad _ _ a1 a2
  have q2 := quad _ _ b1 b2
  have q3 := quad _ _ c1 c2
  have l12 : (u ^ 2 + p.A ^ 2) * (s1 + s2) - 2 * u * p.B * c = 0 :=
    mul_left_cancel₀ s12 (by linear_combination q1 - q2)
  have l13 : (u ^ 2 + p.A ^ 2) * (s1 + s3) - 2 * u * p.B * c = 0 :=
    mul_left_cancel₀ s13 (by linear_combination q1 - q3)
  have z1 : u ^ 2 + p.A ^ 2 = 0 := mul_left_cancel₀ s23 (by linear_combination l12 - l13)
  have z2 : u * (p.B * c) = 0 := by linear_combination -l12 / 2 + (s1 + s2) / 2 * z1
  have z3 : (p.B * c) ^ 2 = p.A ^ 2 := by linear_combination q1 - s1 ^ 2 * z1 + 2 * s1 * z2
  rcases mul_eq_zero.1 z2 with e | e
  · exact pow_ne_zero 2 A0 (by linear_combination z1 - u * e)
  · exact pow_ne_zero 2 A0 (by linear_combination -z3 + p.B * c * e)

/-- **At most eight solutions**, also over the complex numbers. -/
theorem sol_card (hp : p.Good) (F : Finset (ℂ × ℂ × ℂ × ℂ)) (hF : ∀ q ∈ F, p.Sol q) : F.card ≤ 8 := by
  classical
  have h0 : p.elim ≠ 0 := elim_ne hp
  calc F.card = ∑ z ∈ F.image zz, (F.filter (fun q => zz q = z)).card :=
        Finset.card_eq_sum_card_image zz F
    _ ≤ ∑ z ∈ F.image zz, p.elim.roots.count z := by
        refine Finset.sum_le_sum fun z hz => ?_
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
        rw [count_roots]
        by_cases hH : p.H 1 q.1 q.2.1 = 0
        · refine le_trans ?_ (double hp (hF q hq) hH)
          by_contra H
          push Not at H
          obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 H
          rw [Finset.mem_filter] at ha hb hc
          rcases two_of_line hp (hF a ha.1) (hF b hb.1) (hF c hc.1) (ha.2.trans hb.2.symm)
            (ha.2.trans hc.2.symm) with e | e | e
          exacts [ab e, ac e, bc e]
        · refine le_trans (Finset.card_le_one.2 fun a ha b hb => ?_)
            ((rootMultiplicity_pos h0).2 (root (hF q hq)))
          rw [Finset.mem_filter] at ha hb
          rw [← one_of_H (hF q hq) (hF a ha.1) ha.2.symm hH,
            ← one_of_H (hF q hq) (hF b hb.1) hb.2.symm hH]
    _ ≤ ∑ z ∈ p.elim.roots.toFinset, p.elim.roots.count z := by
        refine Finset.sum_le_sum_of_subset fun z hz => ?_
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
        exact Multiset.mem_toFinset.2 ((mem_roots h0).2 (root (hF q hq)))
    _ = p.elim.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ p.elim.natDegree := card_roots' _
    _ ≤ 8 := elim_degree

end ThreeContacts
