import ExtremeEights.Statement

/-!
# 056bp34, sections 1, 2 and 4: supports, the quadratic, and the product over the signs of both roots

READ THIS.  `slot_equation`, `slot_roots`: three single targets `p, q, r` leave at most two positions of a further base.  `product_test`: a product of two slots, with a square root in each, is not zero if one
integer has a nonzero residue; so no root is computed.  `same_target`, `apart_targets`, `available_old`, `old_two`: the remarks on supports, for any graph without four-cycles.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree Finset

namespace ExtremeEights

/-! ### Section 2 -/

/-- Three orthogonal vectors, `y` at a right angle to `q` and `z` to `r`: `(x·q)(x·r) = (x·x)(q·r)`. -/
theorem slot_equation {x y z q r : E} (x0 : x ≠ 0) (y0 : y ≠ 0) (z0 : z ≠ 0) (xy : ⟪x, y⟫_ℝ = 0) (xz : ⟪x, z⟫_ℝ = 0) (yz : ⟪y, z⟫_ℝ = 0) (yq : ⟪y, q⟫_ℝ = 0) (zr : ⟪z, r⟫_ℝ = 0) :
    ⟪x, q⟫_ℝ * ⟪x, r⟫_ℝ - ⟪x, x⟫_ℝ * ⟪q, r⟫_ℝ = 0 := by
  let f : Fin 3 → E := ![x, y, z]
  have f0 : ∀ i, f i ≠ 0 := fun i => by fin_cases i; exacts [x0, y0, z0]
  have fo : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0 := fun i j ij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl ij
    · exact xy
    · exact xz
    · exact (real_inner_comm _ _).trans xy
    · exact absurd rfl ij
    · exact yz
    · exact (real_inner_comm _ _).trans xz
    · exact (real_inner_comm _ _).trans yz
    · exact absurd rfl ij
  have on : Orthonormal ℝ fun i => ‖f i‖⁻¹ • f i := by
    refine ⟨fun i => ?_, fun i j ij => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (f0 i))]
    · change ⟪_, _⟫_ℝ = 0; rw [real_inner_smul_left, real_inner_smul_right, fo i j ij, mul_zero, mul_zero]
  let b := OrthonormalBasis.mk on (on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hb : ∀ i, b i = ‖f i‖⁻¹ • f i := fun i => by simp only [b, OrthonormalBasis.coe_mk]
  have s := b.sum_inner_mul_inner q r
  rw [Fin.sum_univ_three, hb, hb, hb] at s
  have e0 : f 0 = x := rfl
  have e1 : f 1 = y := rfl
  have e2 : f 2 = z := rfl
  rw [e0, e1, e2] at s
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm y q, yq, zr, mul_zero, zero_mul, add_zero] at s
  rw [← s, real_inner_self_eq_norm_sq, real_inner_comm x q]
  have := norm_ne_zero_iff.2 x0
  field_simp; ring

/-- `x = v` is impossible. -/
theorem slot_not_v {v q r : E} (v0 : v ≠ 0) (vq : ⟪v, q⟫_ℝ = 0) (qr : ⟪q, r⟫_ℝ ≠ 0) : ⟪v, q⟫_ℝ * ⟪v, r⟫_ℝ - ⟪v, v⟫_ℝ * ⟪q, r⟫_ℝ ≠ 0 := by
  rw [vq, zero_mul, zero_sub, neg_ne_zero]; exact mul_ne_zero (fun h => v0 (inner_self_eq_zero.1 h)) qr

/-- **The two positions**: `x = s v + w`, with `v` at right angles to `q` and `w`, satisfies `a s² + b s + c = 0`; so `d = b² - 4ac ≥ 0` and `2a x = -b v + 2a w ± √d v`. -/
theorem slot_roots {v w q r : E} (v0 : v ≠ 0) (vq : ⟪v, q⟫_ℝ = 0) (vw : ⟪v, w⟫_ℝ = 0) (qr : ⟪q, r⟫_ℝ ≠ 0) {s a b c : ℝ} (ha : a = -(⟪v, v⟫_ℝ * ⟪q, r⟫_ℝ)) (hb : b = ⟪w, q⟫_ℝ * ⟪v, r⟫_ℝ)
    (hc : c = ⟪w, q⟫_ℝ * ⟪w, r⟫_ℝ - ⟪w, w⟫_ℝ * ⟪q, r⟫_ℝ) (h : ⟪s • v + w, q⟫_ℝ * ⟪s • v + w, r⟫_ℝ - ⟪s • v + w, s • v + w⟫_ℝ * ⟪q, r⟫_ℝ = 0) :
    a ≠ 0 ∧ a * s ^ 2 + b * s + c = 0 ∧ 0 ≤ b ^ 2 - 4 * a * c ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (2 * a) • (s • v + w) = (-b) • v + (2 * a) • w + (e * √(b ^ 2 - 4 * a * c)) • v := by
  have wv : ⟪w, v⟫_ℝ = 0 := (real_inner_comm _ _).trans vw
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, vq, vw, wv] at h
  have q0 : a * s ^ 2 + b * s + c = 0 := by rw [ha, hb, hc]; linear_combination h
  have d : b ^ 2 - 4 * a * c = (2 * a * s + b) ^ 2 := by linear_combination -4 * a * q0
  refine ⟨by rw [ha]; exact neg_ne_zero.2 (mul_ne_zero (fun h => v0 (inner_self_eq_zero.1 h)) qr), q0, by rw [d]; positivity, ?_⟩
  rw [d, Real.sqrt_sq_eq_abs]
  rcases abs_cases (2 * a * s + b) with ⟨k, -⟩ | ⟨k, -⟩
  · exact ⟨1, Or.inl rfl, by rw [k]; module⟩
  · exact ⟨-1, Or.inr rfl, by rw [k]; module⟩

/-- `K² - u L²` is the product over the signs of both roots. -/
theorem product_signs {a b c d u v s t : ℝ} (hs : s ^ 2 = u) (ht : t ^ 2 = v) :
    (a + b * s + c * t + d * s * t) * (a - b * s + c * t - d * s * t) * (a + b * s - c * t - d * s * t) * (a - b * s - c * t + d * s * t) =
      (a ^ 2 + u * b ^ 2 - v * (c ^ 2 + u * d ^ 2)) ^ 2 - u * (2 * (a * b - v * c * d)) ^ 2 := by
  subst hs ht; ring

/-- **The product test**: a nonzero residue of `K² - u L²` modulo any `P` rules out the contact for all signs of the roots of `u` and `v` (also if a root is rational, or the two are dependent). -/
theorem product_test (P : ℕ) {a b c d u v : ℤ} (h : (((a ^ 2 + u * b ^ 2 - v * (c ^ 2 + u * d ^ 2)) ^ 2 - u * (2 * (a * b - v * c * d)) ^ 2 : ℤ) : ZMod P) ≠ 0) {s t : ℝ} (hs : s ^ 2 = u) (ht : t ^ 2 = v) :
    (a + b * s + c * t + d * s * t : ℝ) ≠ 0 := fun z => h (by
  have := product_signs (a := a) (b := b) (c := c) (d := d) hs ht
  rw [z, zero_mul, zero_mul, zero_mul] at this
  have : ((a ^ 2 + u * b ^ 2 - v * (c ^ 2 + u * d ^ 2)) ^ 2 - u * (2 * (a * b - v * c * d)) ^ 2 : ℤ) = 0 := by exact_mod_cast this.symm
  rw [this, Int.cast_zero])

/-! ### Section 1: supports -/

variable {V : Type*} {G : SimpleGraph V}

/-- Two slots with one target: the target is the third slot. -/
theorem same_target (sq : NoSquare G) {x y z q : V} (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) (hx : G.Adj x q) (hy : G.Adj y q) : q = z := sq x y q z xy.ne hx hy xz yz

/-- Two slots `x`, `y` with targets `p`, `q` at a right angle: a target is a slot. -/
theorem apart_targets (sq : NoSquare G) {x y p q : V} (xy : G.Adj x y) (hx : G.Adj x p) (hy : G.Adj y q) (pq : G.Adj p q) : p = y ∨ q = x := by
  by_contra n; push Not at n
  exact n.2 (sq p y q x n.1 pq hy hx.symm xy.symm)

/-- An available slot in a base that has a selected ray is selected. -/
theorem available_old {c : Set V} {T : Finset V} (cl : G.IsNClique 3 T) (hit : ∃ v ∈ T, v ∈ c) {a : V} (ha : a ∈ T) (av : Available G c a) : a ∈ c := by
  obtain ⟨v, hv, k⟩ := hit
  by_contra n
  exact av v k (cl.isClique ha hv fun e => n (e ▸ k))

/-- **A base with an old ray has at most two available places** (section 4), so it is always among the bases that the search treats. -/
theorem old_two {c : Set V} {T F : Finset V} (cl : G.IsNClique 3 T) (hit : ∃ v ∈ T, v ∈ c) (cF : G.IsNClique 3 F) {a : V} (ha : a ∈ T) (aF : a ∈ F) : (places G c F).card ≤ 2 := by
  by_contra n
  have e : places G c F = F := eq_of_subset_of_card_le (filter_subset _ _) (by rw [cF.card_eq]; omega)
  have all : ∀ b ∈ F, Available G c b := fun b hb => by rw [← e] at hb; exact (mem_filter.1 hb).2
  have ac := available_old cl hit ha (all a aF)
  obtain ⟨b, hb, ba⟩ := exists_mem_ne (by rw [cF.card_eq]; norm_num) a
  exact all b hb a ac (cF.isClique hb aF ba)

end ExtremeEights
