import ThreeSquares.General

/-! # When a base fits, in real or complex 3-space

`base_fits`: for unit vectors with inner products `x, y, z`, a base `b` with `b 0 ⟂ w₁`, `b 1 ⟂ w₂`,
`b 2 ⟂ w₃` exists exactly if `|x|² + |y|² + |z|² + 2 |x y z| ≤ 1`. -/

open scoped InnerProductSpace

namespace ThreeSquares.General

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The weight `τ` of the first coordinate, by the intermediate value theorem. -/
theorem exists_tau {K L M : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (h : K + L ≤ M) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ K ^ 2 - τ * (K ^ 2 + M ^ 2 - L ^ 2) + τ ^ 2 * M ^ 2 = 0 := by
  rcases eq_or_lt_of_le (show 0 ≤ M by linarith) with hM | hM
  · have : K = 0 := by linarith
    exact ⟨0, le_rfl, zero_le_one, by rw [this]; ring⟩
  · have t0 : 0 ≤ K / M := by positivity
    have t1 : K / M ≤ 1 := (div_le_one hM).2 (by linarith)
    have c : ContinuousOn (fun τ : ℝ => K ^ 2 - τ * (K ^ 2 + M ^ 2 - L ^ 2) + τ ^ 2 * M ^ 2)
        (Set.Icc 0 (K / M)) := by fun_prop
    have neg : K ^ 2 - K / M * (K ^ 2 + M ^ 2 - L ^ 2) + (K / M) ^ 2 * M ^ 2 ≤ 0 := by
      have e : K ^ 2 - K / M * (K ^ 2 + M ^ 2 - L ^ 2) + (K / M) ^ 2 * M ^ 2
          = K / M * (L ^ 2 - (M - K) ^ 2) := by field_simp; ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos t0 (by nlinarith)
    obtain ⟨τ, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc' t0 c
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨neg, by simp; positivity⟩)
    exact ⟨τ, h1, h2.trans t1, h3⟩

theorem norm_sub_real_mul (z q : 𝕜) (τ : ℝ) :
    ‖z - (τ : 𝕜) * q‖ ^ 2 = ‖z‖ ^ 2 - τ * (‖z‖ ^ 2 + ‖q‖ ^ 2 - ‖z - q‖ ^ 2) + τ ^ 2 * ‖q‖ ^ 2 := by
  simp only [RCLike.norm_sq_eq_def, map_sub, RCLike.re_ofReal_mul, RCLike.im_ofReal_mul]; ring

/-- Two coordinates: `|g| c (c κ + s̄ σ) = z`, `c² + |s|² = 1`. -/
theorem exists_coords {G : ℝ} (hG : 0 < G) (z κ σ : 𝕜) (M : ℝ)
    (hM : M ^ 2 = G ^ 2 * (‖κ‖ ^ 2 + ‖σ‖ ^ 2)) (h : ‖z‖ + ‖z - G * κ‖ ≤ M) :
    ∃ (c : ℝ) (s : 𝕜), c ^ 2 + ‖s‖ ^ 2 = 1 ∧
      (G * c : 𝕜) * (c * κ + (starRingEnd 𝕜) s * σ) = z := by
  obtain ⟨τ, t0, t1, ht⟩ := exists_tau (norm_nonneg z) (norm_nonneg _) h
  have key : ‖z - (τ : 𝕜) * (G * κ)‖ ^ 2 = G ^ 2 * ‖σ‖ ^ 2 * (τ * (1 - τ)) := by
    rw [norm_sub_real_mul]
    have : ‖(G : 𝕜) * κ‖ ^ 2 = G ^ 2 * ‖κ‖ ^ 2 := by
      rw [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
    rw [this]
    linear_combination ht + (τ - τ ^ 2) * hM
  have sc : (√τ) ^ 2 = τ := Real.sq_sqrt t0
  have sc' : ((√τ : ℝ) : 𝕜) * ((√τ : ℝ) : 𝕜) = (τ : 𝕜) := by
    rw [← RCLike.ofReal_mul, ← sq, sc]
  have hG' : (G : 𝕜) ≠ 0 := by exact_mod_cast hG.ne'
  by_cases hs : σ = 0
  · refine ⟨√τ, ((√(1 - τ) : ℝ) : 𝕜), ?_, ?_⟩
    · rw [sc, RCLike.norm_ofReal, sq_abs, Real.sq_sqrt (by linarith)]; ring
    · rw [hs, norm_zero] at key
      have : z - (τ : 𝕜) * (G * κ) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff, key]; ring
      rw [hs]; linear_combination (G * κ : 𝕜) * sc' - this
  · by_cases hτ : τ = 0
    · subst hτ
      have : z = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        simpa using key
      exact ⟨0, 1, by simp, by simp [this]⟩
    · have hc : √τ ≠ 0 := by
        intro h0; rw [h0] at sc; exact hτ (by rw [← sc]; ring)
      have hc' : ((√τ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hc
      refine ⟨√τ, (starRingEnd 𝕜) ((z - (τ : 𝕜) * (G * κ)) / (G * (√τ : ℝ) * σ)), ?_, ?_⟩
      · have ns : ‖σ‖ ≠ 0 := norm_ne_zero_iff.2 hs
        rw [RCLike.norm_conj, norm_div, div_pow, key, norm_mul, norm_mul, RCLike.norm_ofReal,
          RCLike.norm_ofReal, mul_pow, mul_pow, sq_abs, sq_abs, sc]
        field_simp; ring
      · rw [RCLike.conj_conj]
        have : (G * (√τ : ℝ) : 𝕜) * ((z - (τ : 𝕜) * (G * κ)) / (G * (√τ : ℝ) * σ) * σ)
            = z - (τ : 𝕜) * (G * κ) := by field_simp
        rw [mul_add, this]; linear_combination (G * κ : 𝕜) * sc'

section space
variable (d3 : Module.finrank 𝕜 H = 3)
include d3

theorem basis1 {a : H} (na : ‖a‖ = 1) : ∃ f : OrthonormalBasis (Fin 3) 𝕜 H, f 0 = a := by
  have : FiniteDimensional 𝕜 H := Module.finite_of_finrank_eq_succ d3
  have o : Orthonormal 𝕜 (({0} : Set (Fin 3)).domRestrict fun _ => a) := by
    refine ⟨fun _ => na, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_⟩
    rcases hi with rfl; rcases hj with rfl; exact absurd rfl hij
  obtain ⟨f, hf⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (ι := Fin 3)
    (by simpa using d3) o
  exact ⟨f, hf 0 rfl⟩

omit d3 in
theorem unit_of {v : H} (hv : v ≠ 0) : ‖((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ = 1 := by
  have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  simp [norm_smul, this]

/-- From the first vector `a` to the base. -/
theorem fits_of_first {w₂ w₃ a : H} (na : ‖a‖ = 1) (h : ⟪w₂, a⟫_𝕜 * ⟪a, w₃⟫_𝕜 = ⟪w₂, w₃⟫_𝕜) :
    ∃ b : OrthonormalBasis (Fin 3) 𝕜 H, b 0 = a ∧ ⟪b 1, w₂⟫_𝕜 = 0 ∧ ⟪b 2, w₃⟫_𝕜 = 0 := by
  have aa : ⟪a, a⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, na]; simp
  -- the parts orthogonal to `a`
  obtain ⟨g, hg⟩ : ∃ g, g = w₂ - ⟪a, w₂⟫_𝕜 • a := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = w₃ - ⟪a, w₃⟫_𝕜 • a := ⟨_, rfl⟩
  have ag : ⟪a, g⟫_𝕜 = 0 := by rw [hg, inner_sub_right, inner_smul_right, aa]; ring
  have ak : ⟪a, k⟫_𝕜 = 0 := by rw [hk, inner_sub_right, inner_smul_right, aa]; ring
  have ka : ⟪k, a⟫_𝕜 = 0 := inner_eq_zero_symm.1 ak
  have gk : ⟪g, k⟫_𝕜 = 0 := by
    have ga : ⟪g, a⟫_𝕜 = 0 := inner_eq_zero_symm.1 ag
    rw [hk, inner_sub_right, inner_smul_right, ga, hg, inner_sub_left, inner_smul_left,
      inner_conj_symm, h]; ring
  have e2 : w₂ = ⟪a, w₂⟫_𝕜 • a + g := by rw [hg]; abel
  have e3 : w₃ = ⟪a, w₃⟫_𝕜 • a + k := by rw [hk]; abel
  suffices ∃ b : OrthonormalBasis (Fin 3) 𝕜 H, b 0 = a ∧ ⟪b 1, g⟫_𝕜 = 0 ∧ ⟪b 2, k⟫_𝕜 = 0 by
    obtain ⟨b, b0, b1, b2⟩ := this
    refine ⟨b, b0, ?_, ?_⟩
    · rw [e2, inner_add_right, inner_smul_right, b1, ← b0, b.orthonormal.2 (by decide)]; ring
    · rw [e3, inner_add_right, inner_smul_right, b2, ← b0, b.orthonormal.2 (by decide)]; ring
  by_cases k0 : k = 0
  · by_cases g0 : g = 0
    · obtain ⟨b, b0⟩ := basis1 d3 na
      exact ⟨b, b0, by rw [g0, inner_zero_right], by rw [k0, inner_zero_right]⟩
    · obtain ⟨b, b0, b1⟩ := basis2 d3 na (unit_of (𝕜 := 𝕜) g0) (by rw [inner_smul_right, ag, mul_zero])
      have on := b.orthonormal
      obtain ⟨f, f0, f1, f2⟩ := basis3 d3 (on.1 0) (on.1 2) (on.1 1) (on.2 (by decide))
        (on.2 (by decide)) (on.2 (by decide))
      refine ⟨f, f0.trans b0, ?_, by rw [k0, inner_zero_right]⟩
      have h21 : ⟪b 2, b 1⟫_𝕜 = 0 := on.2 (by decide)
      rw [b1, inner_smul_right, mul_eq_zero] at h21
      rw [f1]
      refine h21.resolve_left ?_
      have : ‖g‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 g0)
      exact_mod_cast this
  · obtain ⟨b, b0, b1⟩ := basis2 d3 na (unit_of (𝕜 := 𝕜) k0) (by rw [inner_smul_right, ak, mul_zero])
    refine ⟨b, b0, ?_, ?_⟩
    · rw [b1, inner_smul_left, inner_eq_zero_symm.1 gk, mul_zero]
    · have h21 : ⟪b 2, b 1⟫_𝕜 = 0 := b.orthonormal.2 (by decide)
      rw [b1, inner_smul_right, mul_eq_zero] at h21
      refine h21.resolve_left ?_
      have : ‖k‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 k0)
      exact_mod_cast this

/-- **When a base fits**, real or complex. -/
theorem base_fits {w₁ w₂ w₃ : H} (n1 : ‖w₁‖ = 1) (n2 : ‖w₂‖ = 1) (n3 : ‖w₃‖ = 1) :
    (∃ b : OrthonormalBasis (Fin 3) 𝕜 H, ⟪b 0, w₁⟫_𝕜 = 0 ∧ ⟪b 1, w₂⟫_𝕜 = 0 ∧ ⟪b 2, w₃⟫_𝕜 = 0) ↔
    ‖⟪w₁, w₂⟫_𝕜‖ ^ 2 + ‖⟪w₁, w₃⟫_𝕜‖ ^ 2 + ‖⟪w₂, w₃⟫_𝕜‖ ^ 2
      + 2 * (‖⟪w₁, w₂⟫_𝕜‖ * ‖⟪w₁, w₃⟫_𝕜‖ * ‖⟪w₂, w₃⟫_𝕜‖) ≤ 1 := by
  constructor
  · rintro ⟨b, h1, h2, h3⟩
    exact three_squares_sharp b n1 n2 n3 h1 h2 h3
  · intro h
    suffices ∃ a : H, ‖a‖ = 1 ∧ ⟪a, w₁⟫_𝕜 = 0 ∧ ⟪w₂, a⟫_𝕜 * ⟪a, w₃⟫_𝕜 = ⟪w₂, w₃⟫_𝕜 by
      obtain ⟨a, na, a1, ha⟩ := this
      obtain ⟨b, b0, b1, b2⟩ := fits_of_first d3 na ha
      exact ⟨b, by rw [b0]; exact a1, b1, b2⟩
    have w11 : ⟪w₁, w₁⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, n1]; simp
    obtain ⟨g, hg⟩ : ∃ g, g = w₂ - ⟪w₁, w₂⟫_𝕜 • w₁ := ⟨_, rfl⟩
    have wg : ⟪w₁, g⟫_𝕜 = 0 := by rw [hg, inner_sub_right, inner_smul_right, w11]; ring
    have e2 : w₂ = ⟪w₁, w₂⟫_𝕜 • w₁ + g := by rw [hg]; abel
    have X := norm_nonneg ⟪w₁, w₂⟫_𝕜
    have Y := norm_nonneg ⟪w₁, w₃⟫_𝕜
    have Z := norm_nonneg ⟪w₂, w₃⟫_𝕜
    by_cases g0 : g = 0
    · -- `w₂` is on the line of `w₁`
      rw [g0, add_zero] at e2
      have x1 : ‖⟪w₁, w₂⟫_𝕜‖ = 1 := by
        have := congrArg norm e2
        rw [norm_smul, n1, n2, mul_one] at this; exact this.symm
      have z0 : ⟪w₂, w₃⟫_𝕜 = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        rw [x1] at h
        nlinarith [mul_nonneg Y Z, sq_nonneg ‖⟪w₁, w₃⟫_𝕜‖, sq_nonneg ‖⟪w₂, w₃⟫_𝕜‖]
      obtain ⟨b, b0⟩ := basis1 d3 n1
      have h01 : ⟪b 0, b 1⟫_𝕜 = 0 := b.orthonormal.2 (by decide)
      rw [b0] at h01
      refine ⟨b 1, b.orthonormal.1 1, inner_eq_zero_symm.1 h01, ?_⟩
      rw [z0, e2, inner_smul_left, h01]; ring
    · have G0 : 0 < ‖g‖ := norm_pos_iff.2 g0
      obtain ⟨b, b0, b1⟩ := basis2 d3 n1 (unit_of (𝕜 := 𝕜) g0)
        (by rw [inner_smul_right, wg, mul_zero])
      have on := b.orthonormal
      have eg : g = (‖g‖ : 𝕜) • b 1 := by
        rw [b1, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ G0.ne', RCLike.ofReal_one, one_smul]
      have i01 : ⟪b 0, b 1⟫_𝕜 = 0 := on.2 (by decide)
      have i02 : ⟪b 0, b 2⟫_𝕜 = 0 := on.2 (by decide)
      have i12 : ⟪b 1, b 2⟫_𝕜 = 0 := on.2 (by decide)
      have i10 := inner_eq_zero_symm.1 i01
      have i20 := inner_eq_zero_symm.1 i02
      have i21 := inner_eq_zero_symm.1 i12
      have ii : ∀ i, ⟪b i, b i⟫_𝕜 = 1 := fun i => by
        rw [inner_self_eq_norm_sq_to_K, on.1]; simp
      -- coordinates of `w₂` and `w₃`
      have p2 := parts b n2
      have p3 := parts b n3
      have x1 : ⟪b 1, w₂⟫_𝕜 = ‖g‖ := by
        rw [e2, inner_add_right, inner_smul_right, ← b0, i10, eg, inner_smul_right, ii]
        rw [← eg]; ring
      have x2 : ⟪b 2, w₂⟫_𝕜 = 0 := by
        rw [e2, inner_add_right, inner_smul_right, ← b0, i20, eg, inner_smul_right, i21]; ring
      have x1' : ⟪w₂, b 1⟫_𝕜 = ‖g‖ := by rw [← inner_conj_symm, x1, RCLike.conj_ofReal]
      have x2' : ⟪w₂, b 2⟫_𝕜 = 0 := inner_eq_zero_symm.1 x2
      rw [x1, x2, b0, RCLike.norm_ofReal, sq_abs, norm_zero] at p2
      rw [b0] at p3
      have ez := expand3 b w₂ w₃
      rw [x1', x2', b0, zero_mul, add_zero] at ez
      have L : ‖⟪w₂, w₃⟫_𝕜 - ‖g‖ * ⟪b 1, w₃⟫_𝕜‖ = ‖⟪w₁, w₂⟫_𝕜‖ * ‖⟪w₁, w₃⟫_𝕜‖ := by
        rw [ez, add_sub_cancel_right, norm_mul, norm_inner_symm w₂]
      obtain ⟨c, s, hcs, hz⟩ := exists_coords G0 ⟪w₂, w₃⟫_𝕜 ⟪b 1, w₃⟫_𝕜 ⟪b 2, w₃⟫_𝕜
        (√((1 - ‖⟪w₁, w₂⟫_𝕜‖ ^ 2) * (1 - ‖⟪w₁, w₃⟫_𝕜‖ ^ 2)))
        (by
          rw [Real.sq_sqrt (mul_nonneg (by nlinarith) (by nlinarith [sq_nonneg ‖⟪b 1, w₃⟫_𝕜‖, sq_nonneg ‖⟪b 2, w₃⟫_𝕜‖]))]
          rw [show 1 - ‖⟪w₁, w₂⟫_𝕜‖ ^ 2 = ‖g‖ ^ 2 by linarith,
            show 1 - ‖⟪w₁, w₃⟫_𝕜‖ ^ 2 = ‖⟪b 1, w₃⟫_𝕜‖ ^ 2 + ‖⟪b 2, w₃⟫_𝕜‖ ^ 2 by linarith])
        (by rw [L]; exact Real.le_sqrt_of_sq_le (by nlinarith))
      refine ⟨(c : 𝕜) • b 1 + s • b 2, ?_, ?_, ?_⟩
      · have : ((‖(c : 𝕜) • b 1 + s • b 2‖ ^ 2 : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by
          rw [← hcs]; push_cast
          rw [← inner_self_eq_norm_sq_to_K]
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, ii, i12, i21,
            RCLike.conj_ofReal]
          rw [← RCLike.mul_conj s]; ring
        have : ‖(c : 𝕜) • b 1 + s • b 2‖ ^ 2 = 1 := by exact_mod_cast this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
      · rw [← b0, inner_add_left, inner_smul_left, inner_smul_left, i10, i20]; ring
      · rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_right, inner_smul_left,
          inner_smul_left, x1', x2', RCLike.conj_ofReal]
        linear_combination hz

end space

end ThreeSquares.General

open ThreeSquares.General
#print axioms many_squares
#print axioms dim_squares
#print axioms dim_squares_sharp
#print axioms three_squares_defect
#print axioms three_squares_sharp
#print axioms path_exact
#print axioms path_rule
#print axioms base_fits_abs
#print axioms noRaysK
#print axioms eleven_complex
#print axioms whole_complex
#print axioms base_fits
