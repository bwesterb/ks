import MissedAngles.Two

/-! # Energy of four or five rays in dimension three (088c, section 1) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles

namespace MissedAngles

theorem s5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem s5_bounds : 2.2360679 < √(5 : ℝ) ∧ √(5 : ℝ) < 2.2360680 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem bound3_bounds : 0.69098 < bound3 ∧ bound3 < 0.69099 := by
  obtain ⟨a, b⟩ := s5_bounds; unfold bound3; constructor <;> linarith

/-- The cost of the family `u` at the pole `h`. -/
noncomputable def cost {n : ℕ} (u : Fin n → E) (h : E) : ℝ := ∑ i, (1 - ⟪h, u i⟫_ℝ ^ 2)

/-- **Signs**: rays with all overlaps at least `M ≥ μ` have unit vectors with positive inner products. -/
theorem orient {n : ℕ} {m M : ℝ} (hm : IsMu m) (mM : m ≤ M) (u : Fin n → E) (hu : ∀ i, ‖u i‖ = 1) (h : ∀ i j, M ≤ |⟪u i, u j⟫_ℝ|) :
    ∃ a : Fin n → ℝ, (∀ i, |a i| = 1) ∧ ∀ i j, M ≤ ⟪a i • u i, a j • u j⟫_ℝ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 1, fun i => i.elim0, fun i => i.elim0⟩
  choose a ha1 ha using fun i => sign_of (x := ⟪u ⟨0, hn⟩, u i⟫_ℝ)
  refine ⟨a, ha1, fun i j => ?_⟩
  have pos := triple_pos hm (hu ⟨0, hn⟩) (hu i) (hu j) (mM.trans (h _ _)) (mM.trans (h _ _)) (mM.trans (h _ _))
  rw [real_inner_smul_left, real_inner_smul_right]
  have p1 : 0 < |⟪u ⟨0, hn⟩, u i⟫_ℝ| := (hm.1.trans_le mM).trans_le (h _ _)
  have p2 : 0 < |⟪u ⟨0, hn⟩, u j⟫_ℝ| := (hm.1.trans_le mM).trans_le (h _ _)
  have i2 : a i ^ 2 = 1 := by rw [← sq_abs, ha1, one_pow]
  have j2 : a j ^ 2 = 1 := by rw [← sq_abs, ha1, one_pow]
  have n : 0 ≤ a i * (a j * ⟪u i, u j⟫_ℝ) := by
    have : 0 ≤ (a i * (a j * ⟪u i, u j⟫_ℝ)) * (|⟪u ⟨0, hn⟩, u i⟫_ℝ| * |⟪u ⟨0, hn⟩, u j⟫_ℝ|) := by
      rw [← ha i, ← ha j]
      have : (a i * (a j * ⟪u i, u j⟫_ℝ)) * (a i * ⟪u ⟨0, hn⟩, u i⟫_ℝ * (a j * ⟪u ⟨0, hn⟩, u j⟫_ℝ)) =
        a i ^ 2 * a j ^ 2 * (⟪u ⟨0, hn⟩, u i⟫_ℝ * ⟪u ⟨0, hn⟩, u j⟫_ℝ * ⟪u i, u j⟫_ℝ) := by ring
      rw [this, i2, j2]; linarith
    exact nonneg_of_mul_nonneg_left this (mul_pos p1 p2)
  refine (h i j).trans (le_of_eq ?_)
  rw [← abs_of_nonneg n, abs_mul, abs_mul, ha1, ha1, one_mul, one_mul]

theorem cost_sign {n : ℕ} (u : Fin n → E) (a : Fin n → ℝ) (ha : ∀ i, |a i| = 1) (h : E) : cost (fun i => a i • u i) h = cost u h := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, mul_pow, ← sq_abs (a i), ha, one_pow, one_mul]

/-- **Two orthonormal relations between five vectors of three-space.** -/
theorem two_relations (u : Fin 5 → E) : ∃ c d : Fin 5 → ℝ, ∑ i, c i ^ 2 = 1 ∧ ∑ i, d i ^ 2 = 1 ∧ ∑ i, c i * d i = 0 ∧ ∑ i, c i • u i = 0 ∧ ∑ i, d i • u i = 0 := by
  let L : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] E :=
    { toFun := fun c => ∑ i, c i • u i
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
  have r := L.finrank_range_add_finrank_ker
  have r' := Submodule.finrank_le (LinearMap.range L)
  rw [finrank_euclideanSpace_fin] at r r'
  have k2 : 2 ≤ Module.finrank ℝ (LinearMap.ker L) := by omega
  let b := stdOrthonormalBasis ℝ (LinearMap.ker L)
  let i0 : Fin (Module.finrank ℝ (LinearMap.ker L)) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ (LinearMap.ker L)) := ⟨1, by omega⟩
  have n01 : i0 ≠ i1 := fun h => by simpa [i0, i1] using congrArg Fin.val h
  have o := b.orthonormal
  have sq : ∀ i, ∑ j, (b i : EuclideanSpace ℝ (Fin 5)) j ^ 2 = 1 := by
    intro i
    have := o.1 i
    rw [Submodule.coe_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa using this
  refine ⟨fun i => (b i0 : EuclideanSpace ℝ (Fin 5)) i, fun i => (b i1 : EuclideanSpace ℝ (Fin 5)) i, sq i0, sq i1, ?_, (b i0).2, (b i1).2⟩
  have : ⟪b i0, b i1⟫_ℝ = 0 := o.2 n01
  rw [Submodule.coe_inner, PiLp.inner_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

set_option maxHeartbeats 1000000 in
theorem five_pos (v : Fin 5 → E) (hv : ∀ i, ‖v i‖ = 1) (pos : ∀ i j, bound3 ≤ ⟪v i, v j⟫_ℝ) : ∃ p : E, ‖p‖ = 1 ∧ cost v p < 1 := by
  obtain ⟨m1, m2⟩ := bound3_bounds
  generalize bound3 = m at *
  obtain ⟨c, d, c1, d1, cd, cz, dz⟩ := two_relations v
  have ex : ∀ c : Fin 5 → ℝ, ∑ i, c i • v i = 0 → ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫_ℝ = 0 := by
    intro c hc
    have : ⟪∑ i, c i • v i, ∑ i, c i • v i⟫_ℝ = 0 := by rw [hc, inner_zero_left]
    rw [← this, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have ec := ex c cz; have ed := ex d dz
  -- the entries of the projection are at most 1/2
  have half : ∀ i j, i ≠ j → 2 * |c i * c j + d i * d j| ≤ 1 := by
    intro i j ij
    have bes : ∀ s t : ℝ, (s * (c i) + t * (d i)) ^ 2 + (s * (c j) + t * (d j)) ^ 2 ≤ s ^ 2 + t ^ 2 := by
      intro s t
      have e : ∑ k, (s * c k + t * d k) ^ 2 = s ^ 2 + t ^ 2 := by
        have : ∀ k, (s * c k + t * d k) ^ 2 = s ^ 2 * c k ^ 2 + 2 * s * t * (c k * d k) + t ^ 2 * d k ^ 2 := fun k => by ring
        simp only [this]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, c1, d1, cd]; ring
      rw [← e, ← Finset.sum_pair (f := fun k => (s * c k + t * d k) ^ 2) ij]
      exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
    have p1 := bes (c i + c j) (d i + d j)
    have p2 := bes (c i - c j) (d i - d j)
    generalize c i = ci at *; generalize c j = cj at *; generalize d i = di at *; generalize d j = dj at *
    have q : ∀ x y z w : ℝ, (x * x + y * y + (x * z + y * w)) ^ 2 + (x * z + y * w + (z * z + w * w)) ^ 2 ≤ x * x + y * y + (z * z + w * w) + 2 * (x * z + y * w) →
        x * x + y * y + (z * z + w * w) + 2 * (x * z + y * w) ≤ 2 := by
      intro x y z w h
      by_contra n
      push Not at n
      nlinarith [sq_nonneg ((x * x + y * y + (x * z + y * w)) - (x * z + y * w + (z * z + w * w)))]
    have q1 := q ci di cj dj (by linarith)
    have q2 := q ci di (-cj) (-dj) (by linarith)
    have r1 := sq_nonneg (ci + cj); have r2 := sq_nonneg (di + dj); have r3 := sq_nonneg (ci - cj); have r4 := sq_nonneg (di - dj)
    have : |ci * cj + di * dj| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  -- the excesses add up to at least `2e`
  have sgn : ∀ i j, i ≠ j → -(⟪v i, v j⟫_ℝ - m) ≤ 2 * (c i * c j + d i * d j) * (⟪v i, v j⟫_ℝ - m) := by
    intro i j ij
    have h1 := half i j ij
    have h2 := neg_abs_le (c i * c j + d i * d j)
    have h3 : 0 ≤ ⟪v i, v j⟫_ℝ - m := by linarith [pos i j]
    nlinarith [mul_le_mul_of_nonneg_right (show -1 ≤ 2 * (c i * c j + d i * d j) by linarith) h3]
  have diag : ∀ i, ⟪v i, v i⟫_ℝ = 1 := fun i => inner_self_one (hv i)
  have sy : ∀ i j, ⟪v i, v j⟫_ℝ = ⟪v j, v i⟫_ℝ := fun i j => real_inner_comm _ _
  have g1 := sgn 0 1 (by decide); have g2 := sgn 0 2 (by decide); have g3 := sgn 0 3 (by decide); have g4 := sgn 0 4 (by decide)
  have g5 := sgn 1 2 (by decide); have g6 := sgn 1 3 (by decide); have g7 := sgn 1 4 (by decide)
  have g8 := sgn 2 3 (by decide); have g9 := sgn 2 4 (by decide); have g10 := sgn 3 4 (by decide)
  simp only [Fin.sum_univ_five, diag, sy 1 0, sy 2 0, sy 3 0, sy 4 0, sy 2 1, sy 3 1, sy 4 1, sy 3 2, sy 4 2, sy 4 3] at ec ed c1 d1 cd
  have S0 : 2 * (1 - m) ≤ (⟪v 0, v 1⟫_ℝ - m) + (⟪v 0, v 2⟫_ℝ - m) + (⟪v 0, v 3⟫_ℝ - m) + (⟪v 0, v 4⟫_ℝ - m) + (⟪v 1, v 2⟫_ℝ - m) + (⟪v 1, v 3⟫_ℝ - m)
      + (⟪v 1, v 4⟫_ℝ - m) + (⟪v 2, v 3⟫_ℝ - m) + (⟪v 2, v 4⟫_ℝ - m) + (⟪v 3, v 4⟫_ℝ - m) := by
    have n1 := mul_nonneg (by linarith : 0 ≤ m) (sq_nonneg (c 0 + c 1 + c 2 + c 3 + c 4))
    have n2 := mul_nonneg (by linarith : 0 ≤ m) (sq_nonneg (d 0 + d 1 + d 2 + d 3 + d 4))
    have k : (1 - m) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2)) = (1 - m) * (1 + 1) := by rw [c1, d1]
    linarith
  -- the pole is the direction of the sum
  set w := v 0 + v 1 + v 2 + v 3 + v 4 with hw
  have ww : ⟪w, w⟫_ℝ = 5 + 2 * (⟪v 0, v 1⟫_ℝ + ⟪v 0, v 2⟫_ℝ + ⟪v 0, v 3⟫_ℝ + ⟪v 0, v 4⟫_ℝ + ⟪v 1, v 2⟫_ℝ + ⟪v 1, v 3⟫_ℝ
      + ⟪v 1, v 4⟫_ℝ + ⟪v 2, v 3⟫_ℝ + ⟪v 2, v 4⟫_ℝ + ⟪v 3, v 4⟫_ℝ) := by
    simp only [hw, inner_add_left, inner_add_right, diag, sy 1 0, sy 2 0, sy 3 0, sy 4 0, sy 2 1, sy 3 1, sy 4 1, sy 3 2, sy 4 2, sy 4 3]; ring
  have w0 : w ≠ 0 := by
    intro h
    have : ⟪w, w⟫_ℝ = 0 := by rw [h, inner_zero_left]
    have := pos 0 1; have := pos 0 2; have := pos 0 3; have := pos 0 4; have := pos 1 2; have := pos 1 3; have := pos 1 4
    have := pos 2 3; have := pos 2 4; have := pos 3 4
    linarith
  have nw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 w0
  refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nw], ?_⟩
  have key : ∀ i, ⟪‖w‖⁻¹ • w, v i⟫_ℝ = ‖w‖⁻¹ * ⟪w, v i⟫_ℝ := fun i => real_inner_smul_left _ _ _
  have su : ⟪w, w⟫_ℝ = ⟪w, v 0⟫_ℝ + ⟪w, v 1⟫_ℝ + ⟪w, v 2⟫_ℝ + ⟪w, v 3⟫_ℝ + ⟪w, v 4⟫_ℝ := by
    conv_lhs => rw [hw, inner_add_right, inner_add_right, inner_add_right, inner_add_right]
  have nn : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  unfold cost
  simp only [Fin.sum_univ_five, key]
  have cs : ‖w‖ ^ 2 ≤ 5 * ((‖w‖⁻¹ * ⟪w, v 0⟫_ℝ) ^ 2 + (‖w‖⁻¹ * ⟪w, v 1⟫_ℝ) ^ 2 + (‖w‖⁻¹ * ⟪w, v 2⟫_ℝ) ^ 2 + (‖w‖⁻¹ * ⟪w, v 3⟫_ℝ) ^ 2 + (‖w‖⁻¹ * ⟪w, v 4⟫_ℝ) ^ 2) := by
    have t : ‖w‖ = ‖w‖⁻¹ * ⟪w, v 0⟫_ℝ + ‖w‖⁻¹ * ⟪w, v 1⟫_ℝ + ‖w‖⁻¹ * ⟪w, v 2⟫_ℝ + ‖w‖⁻¹ * ⟪w, v 3⟫_ℝ + ‖w‖⁻¹ * ⟪w, v 4⟫_ℝ := by
      rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← su, nn]; field_simp
    conv_lhs => rw [t]
    generalize ‖w‖⁻¹ * ⟪w, v 0⟫_ℝ = x0; generalize ‖w‖⁻¹ * ⟪w, v 1⟫_ℝ = x1; generalize ‖w‖⁻¹ * ⟪w, v 2⟫_ℝ = x2
    generalize ‖w‖⁻¹ * ⟪w, v 3⟫_ℝ = x3; generalize ‖w‖⁻¹ * ⟪w, v 4⟫_ℝ = x4
    have k : 5 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) - (x0 + x1 + x2 + x3 + x4) ^ 2 = (x0 - x1) ^ 2 + (x0 - x2) ^ 2 + (x0 - x3) ^ 2 + (x0 - x4) ^ 2
      + (x1 - x2) ^ 2 + (x1 - x3) ^ 2 + (x1 - x4) ^ 2 + (x2 - x3) ^ 2 + (x2 - x4) ^ 2 + (x3 - x4) ^ 2 := by ring
    have : 0 ≤ (x0 - x1) ^ 2 + (x0 - x2) ^ 2 + (x0 - x3) ^ 2 + (x0 - x4) ^ 2
      + (x1 - x2) ^ 2 + (x1 - x3) ^ 2 + (x1 - x4) ^ 2 + (x2 - x3) ^ 2 + (x2 - x4) ^ 2 + (x3 - x4) ^ 2 := by positivity
    linarith
  rw [← nn, ww] at cs
  linarith

/-- **Five rays** (with repetitions) with all overlaps at least `m = (5 - √5)/4`: at some pole the total cost is below one. -/
theorem five {μ : ℝ} (hμ : IsMu μ) (u : Fin 5 → E) (hu : ∀ i, ‖u i‖ = 1) (h : ∀ i j, bound3 ≤ |⟪u i, u j⟫_ℝ|) : ∃ p : E, ‖p‖ = 1 ∧ cost u p < 1 := by
  obtain ⟨m1, -⟩ := bound3_bounds
  obtain ⟨-, b2⟩ := hμ.bounds
  obtain ⟨a, a1, pos⟩ := orient hμ (by linarith) u hu h
  simp only [← cost_sign u a a1]
  exact five_pos _ (fun i => by rw [norm_smul, Real.norm_eq_abs, a1, hu, one_mul]) pos

/-- Four rays: the sum of the squares of the excesses is at least `(1 - m)²` (as in 057zzq). -/
theorem excess_squares {m A B X₁ X₂ X₃ X₄ : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (h1 : m ≤ A) (h2 : m ≤ B) (h3 : m ≤ X₁) (h4 : m ≤ X₂) (h5 : m ≤ X₃) (h6 : m ≤ X₄)
    (ker : ∃ a b c d : ℝ, 0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2 * (a * b * A + c * d * B + a * c * X₁ + a * d * X₂ + b * c * X₃ + b * d * X₄) = 0) :
    (1 - m) ^ 2 ≤ (A - m) ^ 2 + (B - m) ^ 2 + (X₁ - m) ^ 2 + (X₂ - m) ^ 2 + (X₃ - m) ^ 2 + (X₄ - m) ^ 2 := by
  obtain ⟨a, b, c, d, n0, hz⟩ := ker
  rw [← sub_nonneg] at h1 h2 h3 h4 h5 h6
  obtain ⟨A, rfl⟩ : ∃ A', A = A' + m := ⟨A - m, by ring⟩
  obtain ⟨B, rfl⟩ : ∃ A', B = A' + m := ⟨B - m, by ring⟩
  obtain ⟨X₁, rfl⟩ : ∃ A', X₁ = A' + m := ⟨X₁ - m, by ring⟩
  obtain ⟨X₂, rfl⟩ : ∃ A', X₂ = A' + m := ⟨X₂ - m, by ring⟩
  obtain ⟨X₃, rfl⟩ : ∃ A', X₃ = A' + m := ⟨X₃ - m, by ring⟩
  obtain ⟨X₄, rfl⟩ : ∃ A', X₄ = A' + m := ⟨X₄ - m, by ring⟩
  simp only [add_sub_cancel_right] at *
  obtain ⟨e, rfl⟩ : ∃ e, m = 1 - e := ⟨1 - m, by ring⟩
  have e0 : 0 ≤ e := by linarith
  simp only [sub_sub_cancel]
  set n := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 with hn
  -- `zᵀ E z ≤ - e |z|²`
  have q1 : 2 * (a * b * A + c * d * B + a * c * X₁ + a * d * X₂ + b * c * X₃ + b * d * X₄) ≤ -(e * n) := by
    have := mul_nonneg m0 (sq_nonneg (a + b + c + d))
    have k : (1 - e) * (a + b + c + d) ^ 2 + e * n
      + 2 * (a * b * A + c * d * B + a * c * X₁ + a * d * X₂ + b * c * X₃ + b * d * X₄) = 0 := by rw [hn] at hz ⊢; linear_combination hz
    linarith
  -- the same with absolute values
  have up : ∀ u v X : ℝ, 0 ≤ X → -(u * v * X) ≤ |u| * |v| * X := fun u v X hX => by
    rw [← abs_mul, ← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) hX
  have q2 := up a b A h1; have q3 := up c d B h2; have q4 := up a c X₁ h3
  have q5 := up a d X₂ h4; have q6 := up b c X₃ h5; have q7 := up b d X₄ h6
  have q8 : e * n ≤ (|a| * |b| - a * b) * A + (|c| * |d| - c * d) * B + (|a| * |c| - a * c) * X₁ + (|a| * |d| - a * d) * X₂
      + (|b| * |c| - b * c) * X₃ + (|b| * |d| - b * d) * X₄ := by linarith
  have q9 : (|a| * |b| - a * b) ^ 2 + (|c| * |d| - c * d) ^ 2 + (|a| * |c| - a * c) ^ 2 + (|a| * |d| - a * d) ^ 2
      + (|b| * |c| - b * c) ^ 2 + (|b| * |d| - b * d) ^ 2 ≤ n ^ 2 := by
    have := sq_nonneg (a * |a| + b * |b| + c * |c| + d * |d|)
    have k : ∀ u : ℝ, (u * |u|) ^ 2 = u ^ 4 := fun u => by linear_combination u ^ 2 * sq_abs u
    simp only [sig_sq]
    have := k a; have := k b; have := k c; have := k d
    rw [hn]; nlinarith
  generalize |a| * |b| - a * b = s1 at *
  generalize |c| * |d| - c * d = s2 at *
  generalize |a| * |c| - a * c = s3 at *
  generalize |a| * |d| - a * d = s4 at *
  generalize |b| * |c| - b * c = s5 at *
  generalize |b| * |d| - b * d = s6 at *
  clear_value n
  have sos : 0 ≤ (n * A - e * s1) ^ 2 + (n * B - e * s2) ^ 2 + (n * X₁ - e * s3) ^ 2 + (n * X₂ - e * s4) ^ 2 + (n * X₃ - e * s5) ^ 2
      + (n * X₄ - e * s6) ^ 2 := by positivity
  have t1 := mul_le_mul_of_nonneg_left q8 (mul_nonneg e0 n0.le)
  have t2 := mul_le_mul_of_nonneg_left q9 (sq_nonneg e)
  have : n ^ 2 * e ^ 2 ≤ n ^ 2 * (A ^ 2 + B ^ 2 + X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2 + X₄ ^ 2) := by
    linear_combination sos + 2 * t1 + t2
  exact le_of_mul_le_mul_left this (by positivity)

/-- The number `L = 1 + √5`. -/
noncomputable def L : ℝ := 1 + √5

set_option maxHeartbeats 2000000 in
/-- **Four unit vectors, the first two closest**: a pole with total cost at most `3 - √5`; at equality the first two vectors are equal and all other inner products are `m`,
and the heights are known. -/
theorem four_ordered (v : Fin 4 → E) (hv : ∀ i, ‖v i‖ = 1) (pos : ∀ i j, bound3 ≤ ⟪v i, v j⟫_ℝ) (big : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≤ ⟪v 0, v 1⟫_ℝ) :
    ∃ p : E, ‖p‖ = 1 ∧ cost v p ≤ 3 - √5 ∧ (cost v p < 3 - √5 ∨ ∀ i, 1 - ⟪p, v i⟫_ℝ ^ 2 = 1 - 5 * L / 18 ∨ 1 - ⟪p, v i⟫_ℝ ^ 2 = 1 - 2 * L / 9) := by
  obtain ⟨m1, m2⟩ := bound3_bounds
  obtain ⟨f1, f2⟩ := s5_bounds
  have f3 := s5
  have diag : ∀ i, ⟪v i, v i⟫_ℝ = 1 := fun i => inner_self_one (hv i)
  have sy : ∀ i j, ⟪v i, v j⟫_ℝ = ⟪v j, v i⟫_ℝ := fun i j => real_inner_comm _ _
  have ker : ∃ a b c d : ℝ, 0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2 * (a * b * ⟪v 0, v 1⟫_ℝ + c * d * ⟪v 2, v 3⟫_ℝ + a * c * ⟪v 0, v 2⟫_ℝ + a * d * ⟪v 0, v 3⟫_ℝ + b * c * ⟪v 1, v 2⟫_ℝ
        + b * d * ⟪v 1, v 3⟫_ℝ) = 0 := by
    obtain ⟨a, b, c, d, h0, hz⟩ := dependent (v 0) (v 1) (v 2) (v 3)
    refine ⟨a, b, c, d, ?_, by rw [← self_expand (hv 0) (hv 1) (hv 2) (hv 3), hz, inner_zero_left]⟩
    rcases h0 with h | h | h | h <;> have := sq_pos_of_ne_zero h <;> positivity
  have sq := excess_squares (by linarith) (by linarith) (pos 0 1) (pos 2 3) (pos 0 2) (pos 0 3) (pos 1 2) (pos 1 3) ker
  have b1 := big 2 3 (by decide); have b2 := big 0 2 (by decide); have b3 := big 0 3 (by decide); have b4 := big 1 2 (by decide); have b5 := big 1 3 (by decide)
  have p1 := pos 0 1; have p2 := pos 2 3; have p3 := pos 0 2; have p4 := pos 0 3; have p5 := pos 1 2; have p6 := pos 1 3
  -- the test vector `(r, r, 1, 1)`, `r = √5/2`
  set r := √5 / 2 with hr
  have r2 : r ^ 2 = 5 / 4 := by rw [hr, div_pow, f3]; norm_num
  set w := r • v 0 + r • v 1 + v 2 + v 3 with hw
  have h0 : ⟪w, v 0⟫_ℝ = r + r * ⟪v 0, v 1⟫_ℝ + ⟪v 0, v 2⟫_ℝ + ⟪v 0, v 3⟫_ℝ := by
    simp only [hw, inner_add_left, real_inner_smul_left, diag, sy 1 0, sy 2 0, sy 3 0]; ring
  have h1 : ⟪w, v 1⟫_ℝ = r + r * ⟪v 0, v 1⟫_ℝ + ⟪v 1, v 2⟫_ℝ + ⟪v 1, v 3⟫_ℝ := by
    simp only [hw, inner_add_left, real_inner_smul_left, diag, sy 2 1, sy 3 1]; ring
  have h2 : ⟪w, v 2⟫_ℝ = r * ⟪v 0, v 2⟫_ℝ + r * ⟪v 1, v 2⟫_ℝ + 1 + ⟪v 2, v 3⟫_ℝ := by
    simp only [hw, inner_add_left, real_inner_smul_left, diag, sy 3 2]
  have h3 : ⟪w, v 3⟫_ℝ = r * ⟪v 0, v 3⟫_ℝ + r * ⟪v 1, v 3⟫_ℝ + ⟪v 2, v 3⟫_ℝ + 1 := by
    simp only [hw, inner_add_left, real_inner_smul_left, diag]
  have su : ⟪w, w⟫_ℝ = r * ⟪w, v 0⟫_ℝ + r * ⟪w, v 1⟫_ℝ + ⟪w, v 2⟫_ℝ + ⟪w, v 3⟫_ℝ := by
    conv_lhs => rw [hw, inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hw]
  have bm : bound3 = (5 - √5) / 4 := rfl
  have rs : √5 = 2 * r := by rw [hr]; ring
  have r1 : 1.118 < r := by rw [hr]; linarith
  have w0 : w ≠ 0 := by
    intro h
    have : ⟪w, v 2⟫_ℝ = 0 := by rw [h, inner_zero_left]
    rw [h2] at this
    have := mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ ⟪v 0, v 2⟫_ℝ); have := mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ ⟪v 1, v 2⟫_ℝ)
    linarith
  have nw : 0 < ‖w‖ := norm_pos_iff.2 w0
  have nn : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nw.ne'], ?_⟩
  have key : ∀ i, ⟪‖w‖⁻¹ • w, v i⟫_ℝ ^ 2 = ⟪w, v i⟫_ℝ ^ 2 / ⟪w, w⟫_ℝ := fun i => by
    rw [real_inner_smul_left, nn, mul_pow, inv_pow]; field_simp
  have ww0 : 0 < ⟪w, w⟫_ℝ := by rw [nn]; positivity
  -- the value of the form
  have val : ⟪w, w⟫_ℝ = 2 * r ^ 2 + 2 + 2 * (r ^ 2 * ⟪v 0, v 1⟫_ℝ + r * (⟪v 0, v 2⟫_ℝ + ⟪v 0, v 3⟫_ℝ + ⟪v 1, v 2⟫_ℝ + ⟪v 1, v 3⟫_ℝ) + ⟪v 2, v 3⟫_ℝ) := by
    rw [su, h0, h1, h2, h3]; ring
  have lm : (1 + 2 * r) * (9 / 2) = 2 * r ^ 2 + 2 + 2 * (r ^ 2 * (bound3 + (1 - bound3)) + r * (4 * bound3) + bound3) := by rw [bm, rs]; ring
  have cs : ⟪w, w⟫_ℝ ^ 2 ≤ 9 / 2 * (⟪w, v 0⟫_ℝ ^ 2 + ⟪w, v 1⟫_ℝ ^ 2 + ⟪w, v 2⟫_ℝ ^ 2 + ⟪w, v 3⟫_ℝ ^ 2) := by
    rw [su]
    generalize ⟪w, v 0⟫_ℝ = x0; generalize ⟪w, v 1⟫_ℝ = x1; generalize ⟪w, v 2⟫_ℝ = x2; generalize ⟪w, v 3⟫_ℝ = x3
    have k : (r ^ 2 + r ^ 2 + 1 + 1) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) - (r * x0 + r * x1 + x2 + x3) ^ 2 = (r * x1 - r * x0) ^ 2 + (r * x2 - x0) ^ 2
      + (r * x3 - x0) ^ 2 + (r * x2 - x1) ^ 2 + (r * x3 - x1) ^ 2 + (x3 - x2) ^ 2 := by ring
    have e : (9 / 2 : ℝ) = r ^ 2 + r ^ 2 + 1 + 1 := by rw [r2]; norm_num
    rw [e]
    have : 0 ≤ (r * x1 - r * x0) ^ 2 + (r * x2 - x0) ^ 2 + (r * x3 - x0) ^ 2 + (r * x2 - x1) ^ 2 + (r * x3 - x1) ^ 2 + (x3 - x2) ^ 2 := by positivity
    linarith
  -- excesses
  generalize hA : ⟪v 0, v 1⟫_ℝ = A at *; generalize hB : ⟪v 2, v 3⟫_ℝ = B at *; generalize h02 : ⟪v 0, v 2⟫_ℝ = X₁ at *; generalize h03 : ⟪v 0, v 3⟫_ℝ = X₂ at *
  generalize h12 : ⟪v 1, v 2⟫_ℝ = X₃ at *; generalize h13 : ⟪v 1, v 3⟫_ℝ = X₄ at *
  have A1 : A ≤ 1 := by rw [← hA]; have := real_inner_le_norm (v 0) (v 1); rwa [hv, hv, one_mul] at this
  generalize hm : bound3 = m at *
  have e0 : 0 < 1 - m := by linarith
  have mono : (A - m) ^ 2 + (B - m) ^ 2 + (X₁ - m) ^ 2 + (X₂ - m) ^ 2 + (X₃ - m) ^ 2 + (X₄ - m) ^ 2 ≤ (A - m) * ((A - m) + (B - m) + (X₁ - m) + (X₂ - m) + (X₃ - m) + (X₄ - m)) := by
    have k : ∀ X, m ≤ X → X ≤ A → (X - m) ^ 2 ≤ (A - m) * (X - m) := fun X h1 h2 => by nlinarith
    have := k B p2 b1; have := k X₁ p3 b2; have := k X₂ p4 b3; have := k X₃ p5 b4; have := k X₄ p6 b5
    linarith
  have L0 : 0 < 1 + 2 * r := by linarith
  by_cases eq : A = 1 ∧ B = m ∧ X₁ = m ∧ X₂ = m ∧ X₃ = m ∧ X₄ = m
  · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := eq
    have v1 : ⟪w, w⟫_ℝ = (1 + 2 * r) * (9 / 2) := by rw [val, lm, q1, q2, q3, q4, q5, q6]; ring
    have l0 : ⟪w, v 0⟫_ℝ = (1 + 2 * r) * r := by rw [h0, q1, q3, q4, bm, rs]; linear_combination -2 * r2
    have l1 : ⟪w, v 1⟫_ℝ = (1 + 2 * r) * r := by rw [h1, q1, q5, q6, bm, rs]; linear_combination -2 * r2
    have l2 : ⟪w, v 2⟫_ℝ = 1 + 2 * r := by rw [h2, q2, q3, q5, bm, rs]; linear_combination -r2
    have l3 : ⟪w, v 3⟫_ℝ = 1 + 2 * r := by rw [h3, q2, q4, q6, bm, rs]; linear_combination -r2
    have g1 : ((1 + 2 * r) * r) ^ 2 / ((1 + 2 * r) * (9 / 2)) = 5 * L / 18 := by
      rw [div_eq_iff (by positivity), L, rs]; linear_combination (1 + 2 * r) ^ 2 * r2
    have g2 : (1 + 2 * r) ^ 2 / ((1 + 2 * r) * (9 / 2)) = 2 * L / 9 := by rw [div_eq_iff (by positivity), L, rs]; ring
    refine ⟨?_, Or.inr fun i => ?_⟩
    · unfold cost
      simp only [Fin.sum_univ_four, key]
      rw [l0, l1, l2, l3, v1, g1, g2, L]; linarith
    · fin_cases i
      · left; change 1 - ⟪‖w‖⁻¹ • w, v 0⟫_ℝ ^ 2 = _; rw [key, l0, v1, g1]
      · left; change 1 - ⟪‖w‖⁻¹ • w, v 1⟫_ℝ ^ 2 = _; rw [key, l1, v1, g1]
      · right; change 1 - ⟪‖w‖⁻¹ • w, v 2⟫_ℝ ^ 2 = _; rw [key, l2, v1, g2]
      · right; change 1 - ⟪‖w‖⁻¹ • w, v 3⟫_ℝ ^ 2 = _; rw [key, l3, v1, g2]
  · suffices k : cost v (‖w‖⁻¹ • w) < 3 - √5 from ⟨k.le, Or.inl k⟩
    have strict : (1 + 2 * r) * (9 / 2) < ⟪w, w⟫_ℝ := by
      rw [val, lm]
      -- the weighted excess is above `r² e`
      have S0 : (1 - m) ^ 2 ≤ (A - m) * ((A - m) + (B - m) + (X₁ - m) + (X₂ - m) + (X₃ - m) + (X₄ - m)) := sq.trans mono
      obtain ⟨e, he⟩ : ∃ e, e = 1 - m := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a, a = A - m := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t, t = (B - m) + (X₁ - m) + (X₂ - m) + (X₃ - m) + (X₄ - m) := ⟨_, rfl⟩
      have t0 : 0 ≤ t := by rw [ht]; linarith
      have ae : a ≤ e := by rw [ha, he]; linarith
      have a0 : 0 ≤ a := by rw [ha]; linarith
      have S0' : e ^ 2 ≤ a * (a + t) := by rw [he, ha, ht]; linarith
      have ne : ¬(a = e ∧ t = 0) := by
        rintro ⟨q1, q2⟩
        exact eq ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have e0' : 0 < e := by rw [he]; exact e0
      have goal : r ^ 2 * e < r ^ 2 * a + t := by
        rw [r2]
        have a1 : 0 < a := by
          rcases a0.lt_or_eq with h | h
          · exact h
          · rw [← h] at S0'; nlinarith
        by_cases q : a = e
        · have : 0 < t := lt_of_le_of_ne t0 fun h => ne ⟨q, h.symm⟩
          rw [q]; linarith
        · have lt : a < e := lt_of_le_of_ne ae q
          -- `a t ≥ e² - a²` and `(e - a)(e + a) > 5/4 a (e - a)`
          have : a * (5 / 4 * e) < a * (5 / 4 * a + t) := by nlinarith [mul_pos (sub_pos.2 lt) e0']
          exact lt_of_mul_lt_mul_left this a1.le
      have w' : t ≤ r * (X₁ + X₂ + X₃ + X₄ - 4 * m) + (B - m) := by
        have := mul_nonneg (by linarith : 0 ≤ r - 1) (by linarith : 0 ≤ X₁ + X₂ + X₃ + X₄ - 4 * m)
        rw [ht]; linarith
      rw [he, ha] at goal
      linarith
    unfold cost
    simp only [Fin.sum_univ_four, key]
    have q : 1 + 2 * r < (⟪w, v 0⟫_ℝ ^ 2 + ⟪w, v 1⟫_ℝ ^ 2 + ⟪w, v 2⟫_ℝ ^ 2 + ⟪w, v 3⟫_ℝ ^ 2) / ⟪w, w⟫_ℝ := by
      rw [lt_div_iff₀ ww0]
      have := mul_lt_mul_of_pos_right strict ww0
      linarith
    rw [rs]
    have : (⟪w, v 0⟫_ℝ ^ 2 + ⟪w, v 1⟫_ℝ ^ 2 + ⟪w, v 2⟫_ℝ ^ 2 + ⟪w, v 3⟫_ℝ ^ 2) / ⟪w, w⟫_ℝ = ⟪w, v 0⟫_ℝ ^ 2 / ⟪w, w⟫_ℝ + ⟪w, v 1⟫_ℝ ^ 2 / ⟪w, w⟫_ℝ
      + ⟪w, v 2⟫_ℝ ^ 2 / ⟪w, w⟫_ℝ + ⟪w, v 3⟫_ℝ ^ 2 / ⟪w, w⟫_ℝ := by rw [add_div, add_div, add_div]
    linarith

/-- **Four rays** (with repetitions), formula (4) of 088c, with the costs at equality. -/
theorem four {μ : ℝ} (hμ : IsMu μ) (u : Fin 4 → E) (hu : ∀ i, ‖u i‖ = 1) (h : ∀ i j, bound3 ≤ |⟪u i, u j⟫_ℝ|) :
    ∃ p : E, ‖p‖ = 1 ∧ cost u p ≤ 3 - √5 ∧ (cost u p < 3 - √5 ∨ ∀ i, 1 - ⟪p, u i⟫_ℝ ^ 2 = 1 - 5 * L / 18 ∨ 1 - ⟪p, u i⟫_ℝ ^ 2 = 1 - 2 * L / 9) := by
  obtain ⟨m1, m2⟩ := bound3_bounds
  obtain ⟨-, b2⟩ := hμ.bounds
  obtain ⟨a, a1, pos⟩ := orient hμ (by linarith) u hu h
  have hv : ∀ i, ‖a i • u i‖ = 1 := fun i => by rw [norm_smul, Real.norm_eq_abs, a1, hu, one_mul]
  -- the largest inner product
  obtain ⟨⟨i, j⟩, hij, best⟩ := Finset.exists_max_image (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ p.2) (fun p => ⟪a p.1 • u p.1, a p.2 • u p.2⟫_ℝ)
    ⟨(0, 1), by decide⟩
  have ij : i ≠ j := (Finset.mem_filter.1 hij).2
  obtain ⟨σ, s0, s1⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := (by decide : ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j) i j ij
  obtain ⟨p, np, hp⟩ := four_ordered (fun k => a (σ k) • u (σ k)) (fun k => hv _) (fun k l => pos _ _) (fun k l kl => by
    simp only [s0, s1]
    exact best (σ k, σ l) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => kl (σ.injective e)⟩))
  have sq : ∀ i, ⟪p, a i • u i⟫_ℝ ^ 2 = ⟪p, u i⟫_ℝ ^ 2 := fun i => by rw [real_inner_smul_right, mul_pow, ← sq_abs (a i), a1, one_pow, one_mul]
  have e : cost (fun k => a (σ k) • u (σ k)) p = cost u p := by
    unfold cost
    simp only [sq]
    exact Equiv.sum_comp σ fun i => 1 - ⟪p, u i⟫_ℝ ^ 2
  rw [e] at hp
  refine ⟨p, np, hp.1, hp.2.imp id fun hp i => ?_⟩
  have := hp (σ.symm i)
  simp only [Equiv.apply_symm_apply, sq] at this
  exact this

end MissedAngles
