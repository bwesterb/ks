import SixCycles.Statement

/-!
# Three coordinates

Vectors as triples of numbers, the cross product, and coordinates along three rays at right angles.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourLoose

/-- Triples of real numbers. -/
abbrev V3 := ℝ × ℝ × ℝ

/-- The usual inner product of triples. -/
def dot3 (p q : V3) : ℝ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

/-- The cross product. -/
def cross3 (p q : V3) : V3 := (p.2.1 * q.2.2 - p.2.2 * q.2.1, p.2.2 * q.1 - p.1 * q.2.2, p.1 * q.2.1 - p.2.1 * q.1)

/-- `z` is a multiple, not zero, of `p`. -/
def Par (z p : V3) : Prop := ∃ c : ℝ, c ≠ 0 ∧ z = c • p

lemma dot3_comm (p q : V3) : dot3 p q = dot3 q p := by unfold dot3; ring
lemma dot3_smul (c : ℝ) (p q : V3) : dot3 (c • p) q = c * dot3 p q := by simp [dot3]; ring
lemma dot3_smul' (c : ℝ) (p q : V3) : dot3 p (c • q) = c * dot3 p q := by simp [dot3]; ring

lemma Par.dot {z w p q : V3} (h : Par z p) (h' : Par w q) : dot3 z w = 0 ↔ dot3 p q = 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := h'
  rw [dot3_smul, dot3_smul']; simp [c0, d0]

lemma Par.change {z p q : V3} (h : Par z p) (s : ℝ) (s0 : s ≠ 0) (e : p = s • q) : Par z q := by
  obtain ⟨c, c0, rfl⟩ := h
  exact ⟨c * s, mul_ne_zero c0 s0, by rw [e, smul_smul]⟩

/-- If `p`, `q` are on different lines, their cross product is not zero. -/
lemma cross_ne {p q : V3} (p0 : p ≠ 0) (h : ∀ r : ℝ, q ≠ r • p) : cross3 p q ≠ 0 := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := q
  intro e
  simp only [cross3, Prod.mk_eq_zero] at e
  obtain ⟨e1, e2, e3⟩ := e
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := fun hc => p0 (by simp [ha, hb, hc])
      refine h (c' / c) ?_
      subst ha hb
      simp only [zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, hc, false_or, sub_zero] at e1 e2
      simp [e1, e2, hc]
    · refine h (b' / b) ?_
      subst ha
      have : a' = 0 := by simpa [hb] using e3
      simp only [this, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]
      constructor <;> field_simp; linarith
  · refine h (a' / a) ?_
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith

/-- **The normal**: a vector at right angles to two others on different lines is a multiple of their cross product. -/
lemma par_cross {z a b p q : V3} (z0 : z ≠ 0) (a0 : a ≠ 0) (ab : ∀ r : ℝ, b ≠ r • a) (ha : Par a p) (hb : Par b q)
    (za : dot3 z a = 0) (zb : dot3 z b = 0) : Par z (cross3 p q) := by
  have n0 := cross_ne a0 ab
  have key : ∀ {z a b : V3}, dot3 z a = 0 → dot3 z b = 0 → dot3 (cross3 a b) (cross3 a b) • z = dot3 z (cross3 a b) • cross3 a b := by
    rintro ⟨z1, z2, z3⟩ ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h1 h2
    simp only [dot3] at h1 h2
    simp only [dot3, cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    have h1' : z1 * a1 = -(z2 * a2 + z3 * a3) := by linarith
    have h2' : z1 * b1 = -(z2 * b2 + z3 * b3) := by linarith
    refine ⟨?_, ?_, ?_⟩
    · linear_combination ((a1*b2-a2*b1)*b2 - (a3*b1-a1*b3)*b3) * h1 + (-(a1*b2-a2*b1)*a2 + (a3*b1-a1*b3)*a3) * h2
    · linear_combination ((a2*b3-a3*b2)*b3 - (a1*b2-a2*b1)*b1) * h1 + (-(a2*b3-a3*b2)*a3 + (a1*b2-a2*b1)*a1) * h2
    · linear_combination ((a3*b1-a1*b3)*b1 - (a2*b3-a3*b2)*b2) * h1 + (-(a3*b1-a1*b3)*a1 + (a2*b3-a3*b2)*a2) * h2
  have pos : ∀ {v : V3}, v ≠ 0 → dot3 v v ≠ 0 := by
    rintro ⟨a, b, c⟩ h e
    simp only [dot3] at e
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have h3 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    exact h (by simp [h1, h2, h3])
  have k := key za zb
  have nn := pos n0
  have c0 : dot3 z (cross3 a b) ≠ 0 := fun e => by
    rw [e, zero_smul] at k
    exact z0 ((smul_eq_zero.1 k).resolve_left nn)
  have hz : Par z (cross3 a b) := ⟨(dot3 (cross3 a b) (cross3 a b))⁻¹ * dot3 z (cross3 a b), mul_ne_zero (inv_ne_zero nn) c0, by
    rw [← smul_smul, ← k, smul_smul, inv_mul_cancel₀ nn, one_smul]⟩
  obtain ⟨c, hc, rfl⟩ := ha
  obtain ⟨d, hd, rfl⟩ := hb
  refine hz.change (c * d) (mul_ne_zero hc hd) ?_
  simp only [cross3, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **Coordinates** along three nonzero vectors at right angles. -/
lemma frame {a b c : E} (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) :
    ∃ L : E ≃ₗ[ℝ] V3, (∀ p q, ⟪p, q⟫_ℝ = dot3 (L p) (L q)) ∧ Par (L a) (1, 0, 0) ∧ Par (L b) (0, 1, 0) ∧ Par (L c) (0, 0, 1) := by
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  have na := norm_ne_zero_iff.2 a0
  have nb := norm_ne_zero_iff.2 b0
  have nc := norm_ne_zero_iff.2 c0
  let v : Fin 3 → E := ![‖a‖⁻¹ • a, ‖b‖⁻¹ • b, ‖c‖⁻¹ • c]
  have on : Orthonormal ℝ v := by
    constructor
    · intro i
      fin_cases i <;> simp [v, norm_smul, na, nb, nc]
    · intro i j ij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | simp [v, inner_smul_left, inner_smul_right, ab, ac, bc, ba, ca, cb]
  have card : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
  let B : OrthonormalBasis (Fin 3) ℝ E := (basisOfOrthonormalOfCardEqFinrank on card).toOrthonormalBasis (by simpa using on)
  have hB : ∀ i, B i = v i := fun i => by simp [B]
  let L : E →ₗ[ℝ] V3 := (innerₛₗ ℝ (v 0)).prod ((innerₛₗ ℝ (v 1)).prod (innerₛₗ ℝ (v 2)))
  have hL : ∀ p, L p = (⟪v 0, p⟫_ℝ, ⟪v 1, p⟫_ℝ, ⟪v 2, p⟫_ℝ) := fun p => rfl
  have hi : ∀ p q, ⟪p, q⟫_ℝ = dot3 (L p) (L q) := fun p q => by
    rw [← B.sum_inner_mul_inner p q, Fin.sum_univ_three, hL, hL]
    simp only [dot3, hB]
    rw [real_inner_comm p, real_inner_comm p, real_inner_comm p]
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have := hi p p
    rw [hp] at this
    simpa [dot3] using this
  have fr : Module.finrank ℝ E = Module.finrank ℝ V3 := by simp
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq L inj fr, hi, ?_, ?_, ?_⟩
  · refine ⟨‖a‖, na, ?_⟩
    change L a = _
    rw [hL]
    simp [v, inner_smul_left, ba, ca, real_inner_self_eq_norm_sq]
    field_simp
  · refine ⟨‖b‖, nb, ?_⟩
    change L b = _
    rw [hL]
    simp [v, inner_smul_left, ab, cb, real_inner_self_eq_norm_sq]
    field_simp
  · refine ⟨‖c‖, nc, ?_⟩
    change L c = _
    rw [hL]
    simp [v, inner_smul_left, ac, bc, real_inner_self_eq_norm_sq]
    field_simp

end FourLoose
