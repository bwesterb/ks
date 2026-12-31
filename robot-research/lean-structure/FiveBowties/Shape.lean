import FiveBowties.Statement
import LinkedWings.Cores

/-! # The projection identity (1), and five directions in coordinates (sections 1, 3 and 5) -/

open scoped InnerProductSpace
open TriangleRules LinkedWings LinearRelations OneOffPlanes

namespace FiveBowties

/-- Identity (1): the projections of `a` and `b` on the plane at a right angle to `c` are at a right angle. -/
def Proj (a b c : E) : Prop := ⟪a, b⟫_ℝ * ⟪c, c⟫_ℝ = ⟪a, c⟫_ℝ * ⟪c, b⟫_ℝ

theorem Proj.symm {a b c : E} (h : Proj a b c) : Proj b a c := by
  unfold Proj at *; rw [real_inner_comm a b, real_inner_comm c b, real_inner_comm a c]; linarith

/-- **(1)**: `c, u, v` a base, `a` at a right angle to `u` and `b` to `v`. -/
theorem proj_of_base {a b c u v : E} (c0 : c ≠ 0) (u0 : u ≠ 0) (v0 : v ≠ 0) (cu : ⟪c, u⟫_ℝ = 0) (cv : ⟪c, v⟫_ℝ = 0) (uv : ⟪u, v⟫_ℝ = 0)
    (ca : Differ c a) (cb : Differ c b) (au : ⟪a, u⟫_ℝ = 0) (bv : ⟪b, v⟫_ℝ = 0) : Proj a b c := by
  obtain ⟨r, hr⟩ := parallel c0 ca u0 (cr_left c a) (cr_right c a) (sw cu) (sw au)
  obtain ⟨s, hs⟩ := parallel c0 cb v0 (cr_left c b) (cr_right c b) (sw cv) (sw bv)
  have := binet c a c b
  rw [hr, hs, real_inner_smul_left, real_inner_smul_right, uv] at this
  unfold Proj; linarith

/-- `u`, `v`, `g` in one plane, `g` at a right angle to `q`: the projection of `q` on that plane (it is at a right angle to `g`) is on the shorter arc between the
lines `u` and `v`, not on the border.  With the signs of `u`, `v` chosen so that both products with `q` are positive: `⟪u, v⟫ > 0`, and `⟪u, g⟫`, `⟪v, g⟫` have
different signs. -/
def Between (u v q g : E) : Prop := 0 < ⟪u, v⟫_ℝ * (⟪u, q⟫_ℝ * ⟪v, q⟫_ℝ) ∧ ⟪u, v⟫_ℝ * (⟪u, g⟫_ℝ * ⟪v, g⟫_ℝ) < 0

/-- **The calculation** with `t > 0` and `z₁ > 0`; the quadratic formula for `z₃`, `z₄` of section 3 is not used (section 5). -/
theorem no_five_pos {t z1 z2 t3 z3 t4 z4 : ℝ} (h1 : 0 < z1) (p3 : 0 < t3) (q3 : t3 < t) (p4 : 0 < t4) (q4 : t4 < t)
    (a4 : z1 * (1 + t4 ^ 2) = z4) (a3 : z4 * (1 + t3 ^ 2) = z3 * (1 + t3 * t4)) (a1 : (z2 - z1) * (z3 - z1) + t * t3 * (1 + z1 ^ 2) = 0)
    (a2 : (1 + t3 * t4 + z3 * z4) * (1 + t ^ 2 + z2 ^ 2) = (1 + t * t3 + z2 * z3) * (1 + t * t4 + z2 * z4)) : False := by
  have ht : 0 < t := p3.trans q3
  have z41 : z1 < z4 := by rw [← a4]; nlinarith [mul_pos h1 (pow_pos p4 2)]
  have z31 : z1 < z3 := by
    have h : z1 * (1 + t3 * t4) < z3 * (1 + t3 * t4) := by
      rw [← a3, ← a4, mul_assoc]
      exact mul_lt_mul_of_pos_left (by nlinarith [sq_nonneg (t3 - t4), mul_pos p3 p4, mul_pos (pow_pos p3 2) (pow_pos p4 2)]) h1
    exact lt_of_mul_lt_mul_right h (by positivity)
  have z21 : z2 < z1 := by
    by_contra h; push Not at h
    have k1 : 0 ≤ (z2 - z1) * (z3 - z1) := mul_nonneg (by linarith) (by linarith)
    have k2 : 0 < t * t3 * (1 + z1 ^ 2) := by positivity
    linarith
  -- the two vectors that span the plane at a right angle to `p₂`
  have f : 0 < (t - t3) * (t - t4) := mul_pos (by linarith) (by linarith)
  have g : ∀ {τ z : ℝ}, 0 < τ → τ < t → z1 < z → 0 < (1 + t ^ 2) * z - (1 + t * τ) * z2 := fun {τ z} h h' hz => by
    have k1 : (1 + t * τ) * z2 < (1 + t * τ) * z := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have k2 : (1 + t * τ) * z < (1 + t ^ 2) * z := mul_lt_mul_of_pos_right (by nlinarith) (by linarith)
    linarith
  have g3 := g p3 q3 z31; have g4 := g p4 q4 z41
  have : (1 + t ^ 2 + z2 ^ 2) * ((t - t3) * (t - t4)) + ((1 + t ^ 2) * z3 - (1 + t * t3) * z2) * ((1 + t ^ 2) * z4 - (1 + t * t4) * z2) = 0 := by
    linear_combination (1 + t ^ 2) * a2
  have k : 0 < 1 + t ^ 2 + z2 ^ 2 := by positivity
  linarith [mul_pos k f, mul_pos g3 g4]

/-- The same without signs, by reflections. -/
theorem no_five {t z1 z2 t3 z3 t4 z4 : ℝ} (h1 : z1 ≠ 0) (p3 : 0 < t3 * (t - t3)) (p4 : 0 < t4 * (t - t4))
    (a4 : z1 * (1 + t4 ^ 2) = z4) (a3 : z4 * (1 + t3 ^ 2) = z3 * (1 + t3 * t4)) (a1 : (z2 - z1) * (z3 - z1) + t * t3 * (1 + z1 ^ 2) = 0)
    (a2 : (1 + t3 * t4 + z3 * z4) * (1 + t ^ 2 + z2 ^ 2) = (1 + t * t3 + z2 * z3) * (1 + t * t4 + z2 * z4)) : False := by
  have pos : ∀ {z1 z2 z3 z4 : ℝ}, 0 < z1 → z1 * (1 + t4 ^ 2) = z4 →
      z4 * (1 + t3 ^ 2) = z3 * (1 + t3 * t4) → (z2 - z1) * (z3 - z1) + t * t3 * (1 + z1 ^ 2) = 0 →
      (1 + t3 * t4 + z3 * z4) * (1 + t ^ 2 + z2 ^ 2) = (1 + t * t3 + z2 * z3) * (1 + t * t4 + z2 * z4) → False := by
    intro z1 z2 z3 z4 h1 a4 a3 a1 a2
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos p3 with ⟨u3, v3⟩ | ⟨u3, v3⟩ <;>
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos p4 with ⟨u4, v4⟩ | ⟨u4, v4⟩
    · exact no_five_pos h1 u3 (by linarith) u4 (by linarith) a4 a3 a1 a2
    · linarith
    · linarith
    · exact no_five_pos (t := -t) (t3 := -t3) (t4 := -t4) (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) h1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linear_combination a2)
  rcases lt_or_gt_of_ne h1 with h1 | h1
  · exact pos (z1 := -z1) (z2 := -z2) (z3 := -z3) (z4 := -z4) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact pos h1 a4 a3 a1 a2

/-- An orthonormal frame on two vectors at a right angle. -/
theorem frame_two {u p : E} (u0 : u ≠ 0) (p0 : p ≠ 0) (h : ⟪u, p⟫_ℝ = 0) :
    ∃ (B : OrthonormalBasis (Fin 3) ℝ E) (r s : ℝ), r ≠ 0 ∧ s ≠ 0 ∧ u = r • B 0 ∧ p = s • B 1 := by
  have ind : Indep u p := by
    intro s t e
    have h1 := congrArg (fun q => ⟪u, q⟫_ℝ) e; have h2 := congrArg (fun q => ⟪p, q⟫_ℝ) e
    simp only [inner_add_right, real_inner_smul_right, h, sw h, mul_zero, add_zero, zero_add, inner_zero_right] at h1 h2
    exact ⟨(mul_eq_zero.1 h1).resolve_right (inner_self_ne_zero.2 u0), (mul_eq_zero.1 h2).resolve_right (inner_self_ne_zero.2 p0)⟩
  obtain ⟨B, a, b, c, ha, hc, hB⟩ := adapted (U := fun s t => s • u + t • p) ⟨u, p, ind, fun _ _ => rfl⟩
  have o := orthonormal_iff_ite.1 B.orthonormal
  have e1 := hB 1 0; have e2 := hB 0 1
  simp only [mul_one, mul_zero, add_zero, zero_add, zero_smul, one_smul] at e1 e2
  have b0 : b = 0 := by
    have k := o 0 1
    rw [← e1, ← e2] at k
    simp only [real_inner_smul_left, inner_add_right, real_inner_smul_right, h, mul_zero, add_zero] at k
    have k : a * (b * ⟪u, u⟫_ℝ) = 0 := by rw [mul_left_comm, k]; simp
    exact (mul_eq_zero.1 ((mul_eq_zero.1 k).resolve_left ha)).resolve_right (inner_self_ne_zero.2 u0)
  rw [b0, zero_smul, zero_add] at e2
  exact ⟨B, a⁻¹, c⁻¹, inv_ne_zero ha, inv_ne_zero hc, by rw [← e1, smul_smul, inv_mul_cancel₀ ha, one_smul],
    by rw [← e2, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

/-- The product in coordinates. -/
theorem inner3 (B : OrthonormalBasis (Fin 3) ℝ E) (v w : E) :
    ⟪v, w⟫_ℝ = ⟪B 0, v⟫_ℝ * ⟪B 0, w⟫_ℝ + ⟪B 1, v⟫_ℝ * ⟪B 1, w⟫_ℝ + ⟪B 2, v⟫_ℝ * ⟪B 2, w⟫_ℝ := by
  rw [← B.sum_inner_mul_inner v w, Fin.sum_univ_three, real_inner_comm v (B 0), real_inner_comm v (B 1), real_inner_comm v (B 2)]

theorem on_axis {B : OrthonormalBasis (Fin 3) ℝ E} {w : E} {i : Fin 3} (h : ∀ j, j ≠ i → ⟪B j, w⟫_ℝ = 0) : w = ⟪B i, w⟫_ℝ • B i := by
  conv_lhs => rw [← B.sum_repr w]
  simp only [B.repr_apply_apply]
  exact Finset.sum_eq_single i (fun j _ hj => by rw [h j hj, zero_smul]) (by simp)

/-- **Section 3 and the end of section 5, for five rays.**  `u` and `v` are the directions of the projections of `p₁` and `p₂` on the plane at a right angle to
`p₀`; the projections of `p₃` and `p₄` are strictly between them on the shorter arc. -/
theorem no_five_rays {p0 p1 p2 p3 p4 u v α β g3 g4 : E} (u0 : u ≠ 0) (α0 : α ≠ 0) (β0 : β ≠ 0) (g30 : g3 ≠ 0) (g40 : g4 ≠ 0)
    (h01 : ⟪p0, p1⟫_ℝ ≠ 0) (d1 : Differ p0 p1) (d2 : Differ p0 p2)
    (pu : ⟪p0, u⟫_ℝ = 0) (pα : ⟪p0, α⟫_ℝ = 0) (uα : ⟪u, α⟫_ℝ = 0) (pv : ⟪p0, v⟫_ℝ = 0) (pβ : ⟪p0, β⟫_ℝ = 0) (vβ : ⟪v, β⟫_ℝ = 0)
    (p1α : ⟪p1, α⟫_ℝ = 0) (p2β : ⟪p2, β⟫_ℝ = 0) (pg3 : ⟪p0, g3⟫_ℝ = 0) (pg4 : ⟪p0, g4⟫_ℝ = 0) (qg3 : ⟪p3, g3⟫_ℝ = 0) (qg4 : ⟪p4, g4⟫_ℝ = 0)
    (q3 : Between u v p3 g3) (q4 : Between u v p4 g4) (r4 : Proj p0 p1 p4) (r3 : Proj p4 p0 p3) (r1 : Proj p2 p3 p1) (r2 : Proj p3 p4 p2) : False := by
  have p00 : p0 ≠ 0 := by rintro rfl; simp at h01
  obtain ⟨B, r, s, r0, s0, eu, ep⟩ := frame_two u0 p00 (sw pu)
  have o := orthonormal_iff_ite.1 B.orthonormal
  have u1 : ⟪B 0, u⟫_ℝ = r := by rw [eu, real_inner_smul_right, o]; simp
  have u2 : ⟪B 1, u⟫_ℝ = 0 := by rw [eu, real_inner_smul_right, o]; simp
  have u3 : ⟪B 2, u⟫_ℝ = 0 := by rw [eu, real_inner_smul_right, o]; simp
  have c1 : ⟪B 0, p0⟫_ℝ = 0 := by rw [ep, real_inner_smul_right, o]; simp
  have c2 : ⟪B 1, p0⟫_ℝ = s := by rw [ep, real_inner_smul_right, o]; simp
  have c3 : ⟪B 2, p0⟫_ℝ = 0 := by rw [ep, real_inner_smul_right, o]; simp
  have flat : ∀ {w : E}, ⟪p0, w⟫_ℝ = 0 → ⟪B 1, w⟫_ℝ = 0 := fun {w} h => by
    rw [inner3 B, c1, c2, c3] at h; simpa [s0] using h
  have zero : ∀ {w : E}, ⟪B 0, w⟫_ℝ = 0 → ⟪B 1, w⟫_ℝ = 0 → ⟪B 2, w⟫_ℝ = 0 → w = 0 := fun {w} h0 h1 h2 => by
    have := inner3 B w w; rw [h0, h1, h2] at this
    exact inner_self_eq_zero.1 (by rw [this]; ring)
  have v1 := flat pv; have α1 := flat pα; have β1 := flat pβ; have g31 := flat pg3; have g41 := flat pg4
  have α2 : ⟪B 0, α⟫_ℝ = 0 := by rw [inner3 B, u1, u2, u3] at uα; simpa [r0] using uα
  have α3 : ⟪B 2, α⟫_ℝ ≠ 0 := fun h => α0 (zero α2 α1 h)
  have p13 : ⟪B 2, p1⟫_ℝ = 0 := by rw [inner3 B, α1, α2] at p1α; simpa [α3] using p1α
  -- the first coordinates are not zero
  have up : ∀ {q : E}, Differ p0 q → ⟪B 2, q⟫_ℝ = 0 → ⟪B 0, q⟫_ℝ ≠ 0 := fun {q} hd h h' => by
    refine hd (⟪B 1, q⟫_ℝ / s) ?_
    rw [ep, smul_smul, div_mul_cancel₀ _ s0]
    exact on_axis (i := 1) (by intro j; fin_cases j <;> simp [h, h'])
  have m1 := up d1 p13
  have v0 : ⟪B 0, v⟫_ℝ ≠ 0 := fun h => by
    have := q3.1; rw [inner3 B u v, u1, u2, u3, h] at this; simp at this
  have first : ∀ {q g : E}, Between u v q g → ⟪B 0, q⟫_ℝ ≠ 0 := fun {q g} k h => by
    have := k.1; rw [inner3 B u q, u1, u2, u3, h] at this; simp at this
  have m3 := first q3; have m4 := first q4
  -- names for the coordinates
  obtain ⟨t, ht⟩ : ∃ t, ⟪B 2, v⟫_ℝ = ⟪B 0, v⟫_ℝ * t := ⟨_, (mul_div_cancel₀ _ v0).symm⟩
  have β3 : ⟪B 0, β⟫_ℝ = -(t * ⟪B 2, β⟫_ℝ) := by
    rw [inner3 B, v1, ht] at vβ
    have : ⟪B 0, v⟫_ℝ * (⟪B 0, β⟫_ℝ + t * ⟪B 2, β⟫_ℝ) = 0 := by linear_combination vβ
    linarith [(mul_eq_zero.1 this).resolve_left v0]
  have β2 : ⟪B 2, β⟫_ℝ ≠ 0 := fun h => β0 (zero (by rw [β3, h]; simp) β1 h)
  have p23 : ⟪B 2, p2⟫_ℝ = ⟪B 0, p2⟫_ℝ * t := by
    rw [inner3 B, β1, β3] at p2β
    have : ⟪B 2, β⟫_ℝ * (⟪B 2, p2⟫_ℝ - ⟪B 0, p2⟫_ℝ * t) = 0 := by linear_combination p2β
    linarith [(mul_eq_zero.1 this).resolve_left β2]
  have m2 : ⟪B 0, p2⟫_ℝ ≠ 0 := fun h => up d2 (by rw [p23, h, zero_mul]) h
  obtain ⟨z1, e1⟩ : ∃ t, ⟪B 1, p1⟫_ℝ = ⟪B 0, p1⟫_ℝ * t := ⟨_, (mul_div_cancel₀ _ m1).symm⟩
  obtain ⟨z2, e2⟩ : ∃ t, ⟪B 1, p2⟫_ℝ = ⟪B 0, p2⟫_ℝ * t := ⟨_, (mul_div_cancel₀ _ m2).symm⟩
  obtain ⟨z3, e3⟩ : ∃ t, ⟪B 1, p3⟫_ℝ = ⟪B 0, p3⟫_ℝ * t := ⟨_, (mul_div_cancel₀ _ m3).symm⟩
  obtain ⟨z4, e4⟩ : ∃ t, ⟪B 1, p4⟫_ℝ = ⟪B 0, p4⟫_ℝ * t := ⟨_, (mul_div_cancel₀ _ m4).symm⟩
  obtain ⟨t3, f3⟩ : ∃ t, ⟪B 2, p3⟫_ℝ = ⟪B 0, p3⟫_ℝ * t := ⟨_, (mul_div_cancel₀ _ m3).symm⟩
  obtain ⟨t4, f4⟩ : ∃ t, ⟪B 2, p4⟫_ℝ = ⟪B 0, p4⟫_ℝ * t := ⟨_, (mul_div_cancel₀ _ m4).symm⟩
  have z10 : z1 ≠ 0 := by rintro rfl; apply h01; rw [inner3 B, c1, c2, c3, e1]; simp
  -- strictly between
  have gap : ∀ {q g : E} {τ : ℝ}, g ≠ 0 → ⟪B 1, g⟫_ℝ = 0 → ⟪q, g⟫_ℝ = 0 → ⟪B 0, q⟫_ℝ ≠ 0 → ⟪B 2, q⟫_ℝ = ⟪B 0, q⟫_ℝ * τ → Between u v q g →
      0 < τ * (t - τ) := fun {q g τ} g0 g1 qg hq hτ hb => by
    rw [inner3 B, g1, hτ] at qg
    have k : ⟪B 0, g⟫_ℝ = -(τ * ⟪B 2, g⟫_ℝ) := by
      have : ⟪B 0, q⟫_ℝ * (⟪B 0, g⟫_ℝ + τ * ⟪B 2, g⟫_ℝ) = 0 := by linear_combination qg
      linarith [(mul_eq_zero.1 this).resolve_left hq]
    have := hb.2
    rw [inner3 B u v, inner3 B u g, inner3 B v g, u1, u2, u3, v1, g1, k, ht] at this
    by_contra hn; push Not at hn
    have : 0 ≤ (r * ⟪B 0, v⟫_ℝ * ⟪B 2, g⟫_ℝ) ^ 2 * -(τ * (t - τ)) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have k3 := gap g30 g31 qg3 m3 f3 q3
  have k4 := gap g40 g41 qg4 m4 f4 q4
  unfold Proj at r1 r2 r3 r4
  rw [inner3 B p2 p3, inner3 B p1 p1, inner3 B p2 p1, inner3 B p1 p3, p13, p23, e1, e2, e3, f3] at r1
  rw [inner3 B p3 p4, inner3 B p2 p2, inner3 B p3 p2, inner3 B p2 p4, p23, e2, e3, e4, f3, f4] at r2
  rw [inner3 B p4 p0, inner3 B p3 p3, inner3 B p4 p3, inner3 B p3 p0, c1, c2, c3, e3, e4, f3, f4] at r3
  rw [inner3 B p0 p1, inner3 B p4 p4, inner3 B p0 p4, inner3 B p4 p1, c1, c2, c3, p13, e1, e4, f4] at r4
  refine no_five (t := t) (z1 := z1) (z2 := z2) (t3 := t3) (z3 := z3) (t4 := t4) (z4 := z4) z10 k3 k4 ?_ ?_ ?_ ?_
  · refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero s0 m1) (pow_ne_zero 2 m4)) ?_; linear_combination r4
  · refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero s0 m4) (pow_ne_zero 2 m3)) ?_; linear_combination r3
  · refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero m2 m3) (pow_ne_zero 2 m1)) ?_; linear_combination r1
  · refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero m3 m4) (pow_ne_zero 2 m2)) ?_; linear_combination r2

end FiveBowties
