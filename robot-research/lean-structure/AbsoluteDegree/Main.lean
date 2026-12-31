import AbsoluteDegree.Place
import SmallDegreeZeros.Main

/-! Main theorems of `AbsoluteDegree`. -/

open Classical TriangleRules Filter Topology
open scoped InnerProductSpace
open BowTies (IsRays)

namespace AbsoluteDegree

/-- The rays at the parameter `b`. -/
noncomputable def at' {V : Type} {N : ℕ} (Φ : V → Fin 3 → MvPolynomial (Fin N) ℚ) (b : Fin N → ℝ)
    (v : V) : E := WithLp.toLp 2 fun c => MvPolynomial.aeval b (Φ v c)

theorem inner_coord (u v : E) : ⟪u, v⟫_ℝ = ∑ c, u c * v c := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun c _ => by simp [mul_comm]

/-- Different lines: strict Cauchy-Schwarz. -/
theorem parallel_iff {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (∃ r : ℝ, v = r • u) ↔ ⟪u, v⟫_ℝ ^ 2 - ‖u‖ ^ 2 * ‖v‖ ^ 2 = 0 := by
  have h1 := norm_pos_iff.2 hu
  have h2 := norm_pos_iff.2 hv
  constructor
  · rintro ⟨r, rfl⟩
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      sq_abs]; ring
  · intro h
    have h3 : |⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)| = 1 := by
      rw [abs_div, abs_of_pos (mul_pos h1 h2), div_eq_one_iff_eq (mul_pos h1 h2).ne',
        ← abs_of_pos (mul_pos h1 h2)]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by rw [mul_pow]; linarith)
    obtain ⟨-, r, -, hr⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff u v).1 h3
    exact ⟨r, hr⟩

/-- **From a chart to placements of small degree.** -/
theorem placements {V : Type} [Fintype V] {x : V → E} (hx : IsRays x) {e : Fin 3 → V} {N : ℕ}
    {R : E ≃ₗᵢ[ℝ] E} {s : V → ℝ} {Φ : V → Fin 3 → MvPolynomial (Fin N) ℚ} {a : Fin N → ℝ}
    (hQ : QuadraticChart x e N R s Φ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : V → E, Placement x e y ∧ (∀ v, ‖y v - s v • R (x v)‖ < ε) ∧ CoordDegreeLE y (3 ^ N) := by
  have ha : ∀ v, at' Φ a v = s v • R (x v) := fun v => by
    ext c; simpa [at'] using hQ.value v c
  have hcont : ∀ v, Continuous fun b => at' Φ b v := fun v =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => SmallDegreeZeros.continuous_aeval _)
  have hinner : ∀ v w, ⟪at' Φ a v, at' Φ a w⟫_ℝ = s v * s w * ⟪x v, x w⟫_ℝ := by
    intro v w
    rw [ha, ha, inner_smul_left, inner_smul_right, R.inner_map_map]; simp [mul_assoc]
  have ane : ∀ v, at' Φ a v ≠ 0 := fun v => by
    rw [ha]; exact smul_ne_zero (hQ.scale v) (R.map_ne_zero_iff.2 (hx.ne_zero v))
  have apar : ∀ v w, v ≠ w →
      ⟪at' Φ a v, at' Φ a w⟫_ℝ ^ 2 - ‖at' Φ a v‖ ^ 2 * ‖at' Φ a w‖ ^ 2 ≠ 0 := by
    intro v w hvw h
    obtain ⟨r, hr⟩ := (parallel_iff (ane v) (ane w)).2 h
    rw [ha, ha, smul_smul, ← R.map_smul, ← R.map_smul] at hr
    have h1 := R.injective hr
    refine hx.not_parallel v w hvw ((s w)⁻¹ * (r * s v)) ?_
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (hQ.scale w), one_smul]
  -- what persists near `a`
  have near : ∀ᶠ b in 𝓝 a, (∀ v, ‖at' Φ b v - s v • R (x v)‖ < ε) ∧ (∀ v, at' Φ b v ≠ 0) ∧
      (∀ v w, v ≠ w → ⟪at' Φ b v, at' Φ b w⟫_ℝ ^ 2 - ‖at' Φ b v‖ ^ 2 * ‖at' Φ b w‖ ^ 2 ≠ 0) ∧
      ∀ v w, ⟪x v, x w⟫_ℝ ≠ 0 → ⟪at' Φ b v, at' Φ b w⟫_ℝ ≠ 0 := by
    refine ((eventually_all.2 fun v => ?_).and ((eventually_all.2 fun v => ?_).and
      ((eventually_all.2 fun v => eventually_all.2 fun w => ?_).and
      (eventually_all.2 fun v => eventually_all.2 fun w => ?_))))
    · have h1 : Continuous fun b => ‖at' Φ b v - s v • R (x v)‖ :=
        ((hcont v).sub continuous_const).norm
      exact h1.continuousAt.eventually_lt continuousAt_const (by rw [ha]; simpa using hε)
    · exact (hcont v).continuousAt.eventually_ne (ane v)
    · by_cases hvw : v = w
      · exact Eventually.of_forall fun b h => absurd hvw h
      · have h1 : Continuous fun b => ⟪at' Φ b v, at' Φ b w⟫_ℝ ^ 2 -
            ‖at' Φ b v‖ ^ 2 * ‖at' Φ b w‖ ^ 2 :=
          (((hcont v).inner (hcont w)).pow 2).sub (((hcont v).norm.pow 2).mul ((hcont w).norm.pow 2))
        filter_upwards [h1.continuousAt.eventually_ne (apar v w hvw)] with b hb _ using hb
    · by_cases h : ⟪x v, x w⟫_ℝ = 0
      · exact Eventually.of_forall fun b h' => absurd h h'
      · have h1 := ((hcont v).inner (𝕜 := ℝ) (hcont w)).continuousAt (x := a)
        have h2 : ⟪at' Φ a v, at' Φ a w⟫_ℝ ≠ 0 := by
          rw [hinner]; exact mul_ne_zero (mul_ne_zero (hQ.scale v) (hQ.scale w)) h
        filter_upwards [h1.eventually_ne h2] with b hb _ using hb
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 near
  -- the quadratic equations
  let p : V × V → MvPolynomial (Fin N) ℚ := fun q =>
    if (orthGraph x).Adj q.1 q.2 then ∑ c, Φ q.1 c * Φ q.2 c else 0
  have hp : ∀ q, (p q).totalDegree ≤ 2 := by
    intro q
    by_cases h : (orthGraph x).Adj q.1 q.2
    · simp only [p, if_pos h]; exact hQ.quadratic _ _ h
    · simp only [p, if_neg h]; simp
  have pval : ∀ b v w, (orthGraph x).Adj v w →
      MvPolynomial.aeval b (p (v, w)) = ⟪at' Φ b v, at' Φ b w⟫_ℝ := by
    intro b v w h
    simp only [p, if_pos h]
    rw [inner_coord, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_mul]; rfl
  have hz : SmallDegreeZeros.CommonZero p a := by
    rintro ⟨v, w⟩
    by_cases h : (orthGraph x).Adj v w
    · rw [pval a v w h, hinner, h.2, mul_zero]
    · simp only [p, if_neg h]; simp
  obtain ⟨b, hb, hclose, hdeg⟩ := SmallDegreeZeros.approx (by norm_num : 1 ≤ 2) p hp a hz hδ
  obtain ⟨n1, n2, n3, n4⟩ := hnear ((dist_pi_lt_iff hδ).2 fun i => by
    rw [Real.dist_eq]; exact hclose i)
  refine ⟨at' Φ b, ⟨⟨n2, fun v w hvw r hr => n3 v w hvw
    ((parallel_iff (n2 v) (n2 w)).1 ⟨r, hr⟩)⟩, ?_, fun k c => ?_⟩, n1, ?_⟩
  · ext v w
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      by_contra h0
      exact n4 v w h0 h.2
    · intro h
      exact ⟨h.1, by rw [← pval b v w h]; exact hb (v, w)⟩
  · show MvPolynomial.aeval b (Φ (e k) c) = _
    rw [hQ.axes]; split_ifs <;> simp
  · refine ⟨IntermediateField.adjoin ℚ (Set.range b), hdeg.1, hdeg.2, fun v c => ?_⟩
    show MvPolynomial.aeval b (Φ v c) ∈ _
    have h1 : MvPolynomial.aeval b (Φ v c) ∈ Algebra.adjoin ℚ (Set.range b) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin ℚ _ h1

theorem CoordDegreeLE.mono {V : Type} {y : V → E} {M M' : ℕ} (h : CoordDegreeLE y M) (hM : M ≤ M') :
    CoordDegreeLE y M' := by
  obtain ⟨K, h1, h2, h3⟩ := h; exact ⟨K, h1, h2.trans hM, h3⟩

/-- **The theorem of 074b.** -/
theorem degree_theorem : DegreeTheorem := by
  intro V _ x hx hn
  obtain ⟨e, N, R, s, Φ, a, he, hQ, hN⟩ := variables_theorem x hx hn
  refine ⟨e, R, s, he, hQ.scale, fun ε hε => ?_⟩
  obtain ⟨y, h1, h2, h3⟩ := placements ⟨hx.ks.ne_zero, hx.ks.not_parallel⟩ hQ hε
  exact ⟨y, h1, h2, h3.mono (Nat.pow_le_pow_right (by norm_num) hN)⟩

/-- The same with the number `3 ^ 37` of the text. -/
theorem degree_37 {V : Type} [Fintype V] (x : V → E) (hx : OneCut.RayCritical x)
    (hn : Fintype.card V ≤ 31) :
    ∃ (e : Fin 3 → V) (R : E ≃ₗᵢ[ℝ] E) (s : V → ℝ), Frame (orthGraph x) e ∧ (∀ v, s v ≠ 0) ∧
      ∀ ε > 0, ∃ y : V → E, Placement x e y ∧ (∀ v, ‖y v - s v • R (x v)‖ < ε) ∧
        CoordDegreeLE y (3 ^ 37) := by
  obtain ⟨e, R, s, he, hs, h⟩ := degree_theorem x hx hn
  refine ⟨e, R, s, he, hs, fun ε hε => ?_⟩
  obtain ⟨y, h1, h2, h3⟩ := h ε hε
  exact ⟨y, h1, h2, h3.mono (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-- A placement of a KS system is a KS system. -/
theorem Placement.isKS {V : Type} {x y : V → E} {e : Fin 3 → V} (hx : IsKS x)
    (h : Placement x e y) : IsKS y := by
  have key : ∀ v w, v ≠ w → (⟪y v, y w⟫_ℝ = 0 ↔ ⟪x v, x w⟫_ℝ = 0) := by
    intro v w hvw
    have h1 : (orthGraph y).Adj v w ↔ (orthGraph x).Adj v w := by rw [h.graph]
    simpa [orthGraph_adj, hvw] using h1
  refine ⟨h.rays.ne_zero, h.rays.not_parallel, fun c hc => ?_⟩
  obtain ⟨u, v, w, uv, uw, vw, h1, h2, h3, h4⟩ := hx.uncolourable c
    fun v hv w hw hvw h0 => hc v hv w hw hvw ((key v w hvw).2 h0)
  exact ⟨u, v, w, uv, uw, vw, (key _ _ uv).2 h1, (key _ _ uw).2 h2, (key _ _ vw).2 h3, h4⟩

theorem cosine_theorem : CosineTheorem := by
  intro V y M ⟨K, h1, h2, h3⟩
  have hle : IntermediateField.adjoin ℚ {r : ℝ | ∃ v w, r = ThreeSquares.cosSq (y v) (y w)} ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨v, w, rfl⟩
    have hin : ∀ v w, ⟪y v, y w⟫_ℝ ∈ K := fun v w => by
      rw [inner_coord]; exact sum_mem fun c _ => mul_mem (h3 v c) (h3 w c)
    show ThreeSquares.cosSq (y v) (y w) ∈ K
    unfold ThreeSquares.cosSq
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact div_mem (pow_mem (hin v w) 2) (mul_mem (hin v v) (hin w w))
  let i := (IntermediateField.inclusion hle).toLinearMap
  have hi : Function.Injective i := (IntermediateField.inclusion hle).injective
  exact ⟨FiniteDimensional.of_injective i hi, (LinearMap.finrank_le_finrank_of_injective hi).trans h2⟩

theorem isolated_theorem : IsolatedTheorem := by
  intro V _ x hx hn ⟨δ, hδ, hiso⟩
  obtain ⟨e, R, s, he, hs, h⟩ := degree_theorem x hx hn
  obtain ⟨b, hb, hbs⟩ : ∃ b > 0, ∀ v, b ≤ δ * |s v| := by
    have h1 : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ v, b ≤ δ * |s v| := eventually_all.2 fun v =>
      (eventually_le_nhds (mul_pos hδ (abs_pos.2 (hs v)))).filter_mono nhdsWithin_le_nhds
    obtain ⟨b, hb⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨b, hb.2, hb.1⟩
  obtain ⟨y, h1, h2, h3⟩ := h b hb
  -- `y` moved back next to `x`
  let z : V → E := fun v => (s v)⁻¹ • R.symm (y v)
  have hzy : ∀ v, y v = s v • R (z v) := fun v => by
    simp only [z, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]
    rw [mul_inv_cancel₀ (hs v), one_smul]
  have zin : ∀ v w, ⟪y v, y w⟫_ℝ = s v * s w * ⟪z v, z w⟫_ℝ := fun v w => by
    rw [hzy v, hzy w, inner_smul_left, inner_smul_right, R.inner_map_map]; simp [mul_assoc]
  have zrays : IsRays z := by
    refine ⟨fun v hv => h1.rays.ne_zero v (by rw [hzy, hv]; simp), fun v w hvw r hr => ?_⟩
    refine h1.rays.not_parallel v w hvw (s w * r * (s v)⁻¹) ?_
    rw [hzy w, hr, hzy v, map_smul, smul_smul, smul_smul, inv_mul_cancel_right₀ (hs v)]
  have zgraph : orthGraph z = orthGraph x := by
    rw [← h1.graph]
    ext v w
    rw [orthGraph_adj, orthGraph_adj, zin]
    simp [hs v, hs w]
  obtain ⟨U, r, hU⟩ := hiso z zrays zgraph fun v => by
    have h4 : y v - s v • R (x v) = s v • R (z v - x v) := by
      rw [hzy v, map_sub, smul_sub]
    have h5 := h2 v
    rw [h4, norm_smul, R.norm_map, Real.norm_eq_abs] at h5
    have h6 := abs_pos.2 (hs v)
    have h7 := hbs v
    by_contra h8
    push Not at h8
    nlinarith
  have hy : (fun v => (s v * r v) • (U.trans R) (x v)) = y := by
    funext v
    rw [hzy v, (hU v).2, map_smul, smul_smul]; rfl
  refine ⟨e, U.trans R, fun v => s v * r v, he, fun v => mul_ne_zero (hs v) (hU v).1, ?_, ?_⟩
  · rw [hy]; exact h1
  · rw [hy]; exact h3

end AbsoluteDegree
