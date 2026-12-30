import YuOh.Statement

/-!
# The gadget in any dimension

`k` mutually orthogonal rays, each forced to 1 by `p = q = 1` through its own base: `|p·q| ≤ 1/(2k-1)`.
`k = 2` is the bound 1/3 of the eight-ray gadget, in every dimension.
-/

open scoped InnerProductSpace

namespace YuOh

/-- **Forced by one base**, any dimension: in the orthonormal base `b` every ray except `b i₀` is orthogonal
to `p` or to `q`.  Then `(p·b i₀)(q·b i₀) = p·q`. -/
def ForcedProduct : Prop := ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type} [Fintype ι]
  (b : OrthonormalBasis ι ℝ F) (p q : F) (i₀ : ι), (∀ i, i ≠ i₀ → ⟪p, b i⟫_ℝ = 0 ∨ ⟪q, b i⟫_ℝ = 0) →
    ⟪p, b i₀⟫_ℝ * ⟪q, b i₀⟫_ℝ = ⟪p, q⟫_ℝ

/-- **Orthogonal forced rays**, any real inner product space: unit vectors `p`, `q`, orthonormal `c 1, …, c k`
with `(p·c i)(q·c i) = p·q`.  Then `(2k-1) |p·q| ≤ 1`. -/
def ForcedBound : Prop := ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}
  (c : Fin k → F) (p q : F), Orthonormal ℝ c → ‖p‖ = 1 → ‖q‖ = 1 →
    (∀ i, ⟪p, c i⟫_ℝ * ⟪q, c i⟫_ℝ = ⟪p, q⟫_ℝ) → (2 * k - 1) * |⟪p, q⟫_ℝ| ≤ 1

theorem forcedProduct : ForcedProduct := by
  intro F _ _ ι _ b p q i₀ h
  rw [← b.sum_inner_mul_inner p q, Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp),
    real_inner_comm q]
  rcases h i hi with h | h
  · rw [h, zero_mul]
  · rw [(real_inner_comm q (b i)).trans h, mul_zero]

theorem forcedBound : ForcedBound := by
  intro F _ _ k c p q hc hp hq h
  -- the case of a nonnegative product
  have main : ∀ q : F, ‖q‖ = 1 → (∀ i, ⟪p, c i⟫_ℝ * ⟪q, c i⟫_ℝ = ⟪p, q⟫_ℝ) →
      (2 * k - 1) * ⟪p, q⟫_ℝ ≤ 1 := by
    intro q hq h
    have pp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
    have qq : ⟪q, q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
    -- Bessel's inequality for `p + q`, orthogonal to the forced rays
    have hb := hc.sum_inner_products_le (x := p + q) (s := Finset.univ)
    have e : ∀ i, ‖⟪c i, p + q⟫_ℝ‖ ^ 2 = (⟪p, c i⟫_ℝ - ⟪q, c i⟫_ℝ) ^ 2 + 4 * ⟪p, q⟫_ℝ := fun i => by
      rw [Real.norm_eq_abs, sq_abs, inner_add_right, real_inner_comm p, real_inner_comm q, ← h i]; ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, pp, qq, real_inner_comm p q] at hb
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (⟪p, c i⟫_ℝ - ⟪q, c i⟫_ℝ)
    linarith
  rcases abs_choice ⟪p, q⟫_ℝ with ha | ha
  · rw [ha]; exact main q hq h
  · rw [ha, ← inner_neg_right]
    exact main (-q) (by rw [norm_neg, hq]) fun i => by
      rw [inner_neg_left, inner_neg_right, mul_neg, h i]

end YuOh
