import RealEmbeddings.Statement

/-! # Why the sign of the form is forced (049d, section 1): any ordered field, any vectors -/

namespace RealEmbeddings

variable {V : Type} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Two vectors of the sign that occurs once are not orthogonal. -/
theorem not_orth_of_minority {a b c u0 u1 u2 w0 w1 w2 : K} (hb : 0 < b) (hc : 0 < c)
    (hu : b * u1 * u1 + c * u2 * u2 < a * u0 * u0) (hw : b * w1 * w1 + c * w2 * w2 < a * w0 * w0) :
    a * u0 * w0 ≠ b * u1 * w1 + c * u2 * w2 := by
  intro e
  have pu : 0 ≤ b * u1 * u1 + c * u2 * u2 := by
    rw [mul_assoc, mul_assoc]
    exact add_nonneg (mul_nonneg hb.le (mul_self_nonneg _)) (mul_nonneg hc.le (mul_self_nonneg _))
  have pw : 0 ≤ b * w1 * w1 + c * w2 * w2 := by
    rw [mul_assoc, mul_assoc]
    exact add_nonneg (mul_nonneg hb.le (mul_self_nonneg _)) (mul_nonneg hc.le (mul_self_nonneg _))
  have h1 := mul_lt_mul'' hu hw pu pw
  have h2 : (b * u1 * w1 + c * u2 * w2) ^ 2 + b * c * (u1 * w2 - u2 * w1) ^ 2 =
      (b * u1 * u1 + c * u2 * u2) * (b * w1 * w1 + c * w2 * w2) := by ring
  have h3 : 0 ≤ b * c * (u1 * w2 - u2 * w1) ^ 2 := mul_nonneg (mul_pos hb hc).le (sq_nonneg _)
  have h4 : (a * u0 * w0) ^ 2 = a * u0 * u0 * (a * w0 * w0) := by ring
  rw [← h4, e, ← h2] at h1
  linarith

/-- An orthogonal triple contains a vector of the sign that occurs once. -/
theorem minority_in_base {a b c : K} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {u v w : Fin 3 → K}
    (h1 : a * u 0 * v 0 = b * u 1 * v 1 + c * u 2 * v 2)
    (h2 : a * u 0 * w 0 = b * u 1 * w 1 + c * u 2 * w 2)
    (h3 : a * v 0 * w 0 = b * v 1 * w 1 + c * v 2 * w 2)
    (nu : a * u 0 * u 0 < b * u 1 * u 1 + c * u 2 * u 2)
    (nv : a * v 0 * v 0 < b * v 1 * v 1 + c * v 2 * v 2)
    (nw : a * w 0 * w 0 < b * w 1 * w 1 + c * w 2 * w 2) : False := by
  have p := mul_pos (mul_pos (sub_pos.2 nu) (sub_pos.2 nv)) (sub_pos.2 nw)
  have q : 0 ≤ a * b * c * (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0)) ^ 2 := mul_nonneg (mul_pos (mul_pos ha hb) hc).le (sq_nonneg _)
  have g1 := sub_eq_zero.2 h1
  have g2 := sub_eq_zero.2 h2
  have g3 := sub_eq_zero.2 h3
  have e : a * b * c * (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0)) ^ 2 =
      -((b * u 1 * u 1 + c * u 2 * u 2 - a * u 0 * u 0) * (b * v 1 * v 1 + c * v 2 * v 2 - a * v 0 * v 0) *
        (b * w 1 * w 1 + c * w 2 * w 2 - a * w 0 * w 0)) := by
    generalize u 0 = u0 at *; generalize u 1 = u1 at *; generalize u 2 = u2 at *
    generalize v 0 = v0 at *; generalize v 1 = v1 at *; generalize v 2 = v2 at *
    generalize w 0 = w0 at *; generalize w 1 = w1 at *; generalize w 2 = w2 at *
    have e1 : a * b * c * (u0 * (v1 * w2 - v2 * w1) - u1 * (v0 * w2 - v2 * w0) + u2 * (v0 * w1 - v1 * w0)) ^ 2 =
      -((b * u1 * u1 + c * u2 * u2 - a * u0 * u0) * (b * v1 * v1 + c * v2 * v2 - a * v0 * v0) *
        (b * w1 * w1 + c * w2 * w2 - a * w0 * w0)) +
      2 * (a * u0 * v0 - (b * u1 * v1 + c * u2 * v2)) * (a * u0 * w0 - (b * u1 * w1 + c * u2 * w2)) *
        (a * v0 * w0 - (b * v1 * w1 + c * v2 * w2)) +
      (b * u1 * u1 + c * u2 * u2 - a * u0 * u0) * (a * v0 * w0 - (b * v1 * w1 + c * v2 * w2)) ^ 2 +
      (b * v1 * v1 + c * v2 * v2 - a * v0 * v0) * (a * u0 * w0 - (b * u1 * w1 + c * u2 * w2)) ^ 2 +
      (b * w1 * w1 + c * w2 * w2 - a * w0 * w0) * (a * u0 * v0 - (b * u1 * v1 + c * u2 * v2)) ^ 2 := by ring
    rw [e1, g1, g2, g3]; ring
  rw [e] at q; linarith

/-- The colouring: 1 for the vectors of the sign that occurs once. -/
theorem colouring_of_mixed {R : V → V → Prop} {S : Set V} (h : NoColouring R S) (y : V → Fin 3 → K)
    {a b c : K} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hR : ∀ v w, R v w → a * y v 0 * y w 0 = b * y v 1 * y w 1 + c * y v 2 * y w 2)
    (h0 : ∀ v ∈ S, a * y v 0 * y v 0 ≠ b * y v 1 * y v 1 + c * y v 2 * y v 2) : False := by
  obtain ⟨u, v, w, -, -, -, uv, uw, vw, hu, hv, hw, nu, nv, nw⟩ :=
    h {v | b * y v 1 * y v 1 + c * y v 2 * y v 2 < a * y v 0 * y v 0}
      fun v hv w hw _ r => not_orth_of_minority hb hc hv hw (hR v w r)
  have lt : ∀ v ∈ S, v ∉ {v | b * y v 1 * y v 1 + c * y v 2 * y v 2 < a * y v 0 * y v 0} →
      a * y v 0 * y v 0 < b * y v 1 * y v 1 + c * y v 2 * y v 2 := fun v hv n =>
    lt_of_le_of_ne (not_lt.1 n) (h0 v hv)
  exact minority_in_base ha hb hc (hR u v uv) (hR u w uw) (hR v w vw) (lt u hu nu) (lt v hv nv) (lt w hw nw)

/-- **The sign is forced.**  Vectors `y v` over an ordered field, orthogonal for a nonsingular diagonal
form whenever `R` holds, with nonzero norm for `v ∈ S`; the triples in `S` have no colouring.  Then the
form is definite. -/
theorem definite_of_noColouring {R : V → V → Prop} {S : Set V} (h : NoColouring R S)
    (D : Fin 3 → K) (hD : ∀ i, D i ≠ 0) (y : V → Fin 3 → K) (hR : ∀ v w, R v w → form D (y v) (y w) = 0)
    (h0 : ∀ v ∈ S, form D (y v) (y v) ≠ 0) : (∀ i, 0 < D i) ∨ ∀ i, D i < 0 := by
  simp only [form, Fin.sum_univ_three] at hR h0
  have k := fun (f : Fin 3 → Fin 3) {a b c : K} => colouring_of_mixed (K := K) (a := a) (b := b) (c := c) h (fun v i => y v (f i))
  have neg : ∀ {r : K}, r < 0 → 0 < -r := fun h => neg_pos.2 h
  rcases lt_or_gt_of_ne (hD 0) with a | a <;> rcases lt_or_gt_of_ne (hD 1) with b | b <;>
    rcases lt_or_gt_of_ne (hD 2) with c | c
  · right; intro i; fin_cases i <;> assumption
  · exact (k ![2, 0, 1] c (neg a) (neg b) (fun v w r => by have := hR v w r; simp; linear_combination this)
      fun v hv e => h0 v hv (by simp at e; linear_combination e)).elim
  · exact (k ![1, 0, 2] b (neg a) (neg c) (fun v w r => by have := hR v w r; simp; linear_combination this)
      fun v hv e => h0 v hv (by simp at e; linear_combination e)).elim
  · exact (k ![0, 1, 2] (neg a) b c (fun v w r => by have := hR v w r; simp; linear_combination -this)
      fun v hv e => h0 v hv (by simp at e; linear_combination -e)).elim
  · exact (k ![0, 1, 2] a (neg b) (neg c) (fun v w r => by have := hR v w r; simp; linear_combination this)
      fun v hv e => h0 v hv (by simp at e; linear_combination e)).elim
  · exact (k ![1, 0, 2] (neg b) a c (fun v w r => by have := hR v w r; simp; linear_combination -this)
      fun v hv e => h0 v hv (by simp at e; linear_combination -e)).elim
  · exact (k ![2, 0, 1] (neg c) a b (fun v w r => by have := hR v w r; simp; linear_combination -this)
      fun v hv e => h0 v hv (by simp at e; linear_combination -e)).elim
  · left; intro i; fin_cases i <;> assumption

end RealEmbeddings
