import FourAngles.Family
import FourAngles.Numbers

/-! # The theorem on four contacts (057zzq, sections 1 to 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace FourAngles

variable {p q s t : E} {f g : Fin 3 → E} {m : ℝ}

/-- The contacts do not depend on signs and lengths of `p, q, s, t`. -/
theorem TwoBases.scale (h : TwoBases p q s t f g) (a b c d : ℝ) : TwoBases (a • p) (b • q) (c • s) (d • t) f g :=
  ⟨h.f_ne, h.g_ne, h.f_orth, h.g_orth, h.xy, by rw [real_inner_smul_left, h.pu, mul_zero], by rw [real_inner_smul_left, h.qv, mul_zero],
    by rw [real_inner_smul_left, h.sw, mul_zero], by rw [real_inner_smul_left, h.tz, mul_zero]⟩

theorem lt_one (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (h : Different p q) : ⟪p, q⟫_ℝ < 1 :=
  (inner_lt_one_iff_real_of_norm_eq_one np nq).2 fun e => h 1 (by rw [one_smul, e])

/-- Four vectors of three-space are dependent. -/
theorem dependent (p q s t : E) : ∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a • p + b • q + c • s + d • t = 0 := by
  have : ¬LinearIndependent ℝ ![p, q, s, t] := fun h => by
    have := h.fintype_card_le_finrank; simp at this
  obtain ⟨g, h, i, hi⟩ := Fintype.not_linearIndependent_iff.1 this
  refine ⟨g 0, g 1, g 2, g 3, ?_, by simpa [Fin.sum_univ_four] using h⟩
  fin_cases i <;> simp at hi <;> tauto

theorem self_expand (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (ns : ‖s‖ = 1) (nt : ‖t‖ = 1) (a b c d : ℝ) :
    ⟪a • p + b • q + c • s + d • t, a • p + b • q + c • s + d • t⟫_ℝ = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 +
      2 * (a * b * ⟪p, q⟫_ℝ + c * d * ⟪s, t⟫_ℝ + a * c * ⟪p, s⟫_ℝ + a * d * ⟪p, t⟫_ℝ + b * c * ⟪q, s⟫_ℝ + b * d * ⟪q, t⟫_ℝ) := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_self_one np, inner_self_one nq,
    inner_self_one ns, inner_self_one nt, real_inner_comm p q, real_inner_comm p s, real_inner_comm p t, real_inner_comm q s,
    real_inner_comm q t, real_inner_comm s t]
  ring

/-- All six inner products positive and at least `μ`: impossible. -/
theorem positive_case (hm : IsMu m) (h : TwoBases p q s t f g) (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (ns : ‖s‖ = 1) (nt : ‖t‖ = 1)
    (d1 : ⟪p, q⟫_ℝ < 1) (d2 : ⟪s, t⟫_ℝ < 1) (d3 : ⟪p, s⟫_ℝ < 1) (d4 : ⟪p, t⟫_ℝ < 1) (d5 : ⟪q, s⟫_ℝ < 1) (d6 : ⟪q, t⟫_ℝ < 1)
    (l1 : m ≤ ⟪p, q⟫_ℝ) (l2 : m ≤ ⟪s, t⟫_ℝ) (l3 : m ≤ ⟪p, s⟫_ℝ) (l4 : m ≤ ⟪p, t⟫_ℝ) (l5 : m ≤ ⟪q, s⟫_ℝ) (l6 : m ≤ ⟪q, t⟫_ℝ) : False := by
  refine Six.false hm (A := ⟪p, q⟫_ℝ) (B := ⟪s, t⟫_ℝ) (X₁ := ⟪p, s⟫_ℝ) (X₂ := ⟪p, t⟫_ℝ) (X₃ := ⟪q, s⟫_ℝ) (X₄ := ⟪q, t⟫_ℝ)
    ⟨⟨l1, l2, l3, l4, l5, l6⟩, ⟨d1, d2, d3, d4, d5, d6⟩, fun l l0 l1 a b c d => family h np nq ns nt l0 l1 a b c d, ?_⟩
  obtain ⟨a, b, c, d, h0, hz⟩ := dependent p q s t
  refine ⟨a, b, c, d, ?_, by rw [← self_expand np nq ns nt, hz, inner_zero_left]⟩
  rcases h0 with h | h | h | h <;> have := sq_pos_of_ne_zero h <;> positivity

/-- In a triple of rays whose overlaps are at least `μ` the product of the three inner products is positive. -/
theorem triple_pos (hm : IsMu m) (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (ns : ‖s‖ = 1) (h1 : m ≤ |⟪p, q⟫_ℝ|) (h2 : m ≤ |⟪p, s⟫_ℝ|)
    (h3 : m ≤ |⟪q, s⟫_ℝ|) : 0 < ⟪p, q⟫_ℝ * ⟪p, s⟫_ℝ * ⟪q, s⟫_ℝ := by
  have g := gram p q s np nq ns
  obtain ⟨b1, -⟩ := hm.bounds
  have k : ∀ x : ℝ, m ≤ |x| → 0.579 ^ 2 < x ^ 2 := fun x hx => by
    rw [← sq_abs x]; exact pow_lt_pow_left₀ (b1.trans_le hx) (by norm_num) (by norm_num)
  have k1 := k _ h1; have k2 := k _ h2; have k3 := k _ h3
  by_contra hn
  linarith

theorem sign_of {x : ℝ} : ∃ e : ℝ, |e| = 1 ∧ e * x = |x| := by
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨1, by simp, by rw [h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [h]; ring⟩

/-- **The theorem of 057zzq.**  Two bases `(x,u,v)`, `(y,w,z)` with `x ⟂ y`; four different unit rays with `p ⟂ u`, `q ⟂ v`, `s ⟂ w`,
`t ⟂ z`.  Then some pair among them has absolute inner product strictly below `μ`. -/
theorem four_angles (hm : IsMu m) (h : TwoBases p q s t f g) (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (ns : ‖s‖ = 1) (nt : ‖t‖ = 1)
    (pq : Different p q) (ps : Different p s) (pt : Different p t) (qs : Different q s) (qt : Different q t) (st : Different s t) :
    |⟪p, q⟫_ℝ| < m ∨ |⟪p, s⟫_ℝ| < m ∨ |⟪p, t⟫_ℝ| < m ∨ |⟪q, s⟫_ℝ| < m ∨ |⟪q, t⟫_ℝ| < m ∨ |⟪s, t⟫_ℝ| < m := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  have lt : ∀ {a b : E}, ‖a‖ = 1 → ‖b‖ = 1 → Different a b → |⟪a, b⟫_ℝ| < 1 := fun {a b} na nb hd => by
    refine abs_lt.2 ⟨?_, lt_one na nb hd⟩
    have := lt_one (q := -b) na (by rwa [norm_neg]) fun r e => hd (-r) (by rw [neg_smul, ← e, neg_neg])
    rw [inner_neg_right] at this; linarith
  obtain ⟨e, he, e'⟩ := sign_of (x := ⟪p, q⟫_ℝ)
  obtain ⟨i, hi, i'⟩ := sign_of (x := ⟪p, s⟫_ℝ)
  obtain ⟨j, hj, j'⟩ := sign_of (x := ⟪p, t⟫_ℝ)
  have m0 := hm.1
  -- the sign of the other three products
  have key : ∀ {a b : E} {α β : ℝ}, ‖a‖ = 1 → ‖b‖ = 1 → |α| = 1 → |β| = 1 → α * ⟪p, a⟫_ℝ = |⟪p, a⟫_ℝ| → β * ⟪p, b⟫_ℝ = |⟪p, b⟫_ℝ| →
      m ≤ |⟪p, a⟫_ℝ| → m ≤ |⟪p, b⟫_ℝ| → m ≤ |⟪a, b⟫_ℝ| → ⟪α • a, β • b⟫_ℝ = |⟪a, b⟫_ℝ| := by
    intro a b α β na nb hα hβ ea eb ha hb hab
    have T := triple_pos hm np na nb ha hb hab
    have P : 0 < α * β * ⟪a, b⟫_ℝ := by
      have h1 : 0 < |⟪p, a⟫_ℝ| := m0.trans_le ha
      have h2 : 0 < |⟪p, b⟫_ℝ| := m0.trans_le hb
      have h3 : 0 < (⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ) ^ 2 := by
        have := mul_pos h1 h2
        rw [← abs_mul] at this; exact sq_pos_of_pos this |>.trans_eq (sq_abs _)
      have h4 : (α * β * ⟪a, b⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ) ^ 2 =
          (α * ⟪p, a⟫_ℝ) * (β * ⟪p, b⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ * ⟪a, b⟫_ℝ) := by ring
      have h5 := mul_pos (mul_pos h1 h2) T
      rw [← ea, ← eb, ← h4] at h5
      exact pos_of_mul_pos_left h5 h3.le
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← abs_of_pos P, abs_mul, abs_mul, hα, hβ]; ring
  have nn : ∀ {a : E} {α : ℝ}, ‖a‖ = 1 → |α| = 1 → ‖α • a‖ = 1 := fun na hα => by rw [norm_smul, Real.norm_eq_abs, hα, na, one_mul]
  have a1 := key nq ns he hi e' i' h1 h2 h4
  have a2 := key nq nt he hj e' j' h1 h3 h5
  have a3 := key ns nt hi hj i' j' h2 h3 h6
  have H := h.scale 1 e i j
  rw [one_smul] at H
  refine positive_case hm H np (nn nq he) (nn ns hi) (nn nt hj) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | rw [a1] | rw [a2] | rw [a3] | rw [real_inner_smul_right, e'] | rw [real_inner_smul_right, i'] | rw [real_inner_smul_right, j']
  exacts [lt np nq pq, lt ns nt st, lt np ns ps, lt np nt pt, lt nq ns qs, lt nq nt qt, h1, h6, h2, h3, h4, h5]

/-- **The cap of 30 degrees.**  The four rays do not lie in one open cap of radius 30 degrees.  (They need not be different.) -/
theorem no_cap_thirty (h : TwoBases p q s t f g) (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (ns : ‖s‖ = 1) (nt : ‖t‖ = 1) (e : E) (ne : ‖e‖ = 1) :
    ¬(Real.cos (Real.pi / 6) < |⟪p, e⟫_ℝ| ∧ Real.cos (Real.pi / 6) < |⟪q, e⟫_ℝ| ∧ Real.cos (Real.pi / 6) < |⟪s, e⟫_ℝ| ∧
      Real.cos (Real.pi / 6) < |⟪t, e⟫_ℝ|) := by
  rintro ⟨h1, h2, h3, h4⟩
  have S := sum_squares h np nq ns nt ne
  rw [Real.cos_pi_div_six] at h1 h2 h3 h4
  have k : ∀ x : ℝ, √3 / 2 < |x| → 3 / 4 < x ^ 2 := fun x hx => by
    have := pow_lt_pow_left₀ hx (by positivity) two_ne_zero
    rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at this; linarith
  linarith [k _ h1, k _ h2, k _ h3, k _ h4]

end FourAngles
