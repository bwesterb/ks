import SphericalMixtures.Average

/-! # The inequality of 084b, section 1, and why it is strict

The strict step without faces of polytopes: choose a pole `u` at which the sets of usable colourings of all pieces together are maximal.  By compactness they stay usable near `u`, so there the sets
do not change; every other direction is an affine combination of three directions near `u`, so no direction uses any other colouring. -/

open scoped InnerProductSpace Topology
open TriangleRules ThreeSquares Finset Filter
open SevenAndThree (RealRays)

namespace SphericalMixtures

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

open Classical in
/-- **A usable colouring stays usable nearby**, as long as distributions exist. -/
theorem usable_near {p : ℝ → V → ℝ} (cont : ∀ v, Tendsto (fun t => p t v) (𝓝 0) (𝓝 (p 0 v))) (hp : ∀ t, Mixture G (p t)) {c : Finset V} (hc : c ∈ usable G (p 0)) :
    ∀ᶠ t in 𝓝 0, c ∈ usable G (p t) := by
  by_contra hn
  obtain ⟨t, ht, hout⟩ := exists_seq_forall_of_frequently (not_eventually.1 hn)
  obtain ⟨μ, hμ, hpos⟩ := hc
  choose ν hν using fun n => hp (t n)
  have mem : ∀ n, ν n ∈ stdSimplex ℝ (Finset V) := fun n => ⟨(hν n).nonneg, (hν n).total⟩
  obtain ⟨ν', hν', φ, hφ, lim⟩ := (isCompact_stdSimplex ℝ (Finset V)).tendsto_subseq mem
  have lim' : ∀ d, Tendsto (fun n => ν (φ n) d) atTop (𝓝 (ν' d)) := fun d => (tendsto_pi_nhds.1 lim) d
  have tt : Tendsto (fun n => t (φ n)) atTop (𝓝 0) := ht.comp hφ.tendsto_atTop
  have mix' : Mix G ν' (p 0) := by
    refine ⟨hν'.1, fun d hd => ?_, hν'.2, fun v => ?_⟩
    · by_contra hcol
      have : ∀ n, ν (φ n) d = 0 := fun n => by_contra fun h => hcol ((hν _).support d h)
      exact hd (tendsto_nhds_unique (lim' d) (by simp only [this]; exact tendsto_const_nhds))
    · refine tendsto_nhds_unique ((cont v).comp tt) ?_
      have := tendsto_finsetSum univ fun d (_ : d ∈ (univ : Finset (Finset V))) => (lim' d).mul_const (ind d v)
      refine this.congr fun n => ((hν (φ n)).marginal v).symm
  have big : ∀ d, ∀ᶠ n in atTop, ν' d / 2 ≤ ν (φ n) d := fun d => by
    rcases (hν'.1 d).eq_or_lt with h | h
    · exact Eventually.of_forall fun n => by rw [← h]; simpa using (hν _).nonneg d
    · exact ((lim' d).eventually (lt_mem_nhds (half_lt_self h))).mono fun n hn => hn.le
  obtain ⟨n, hn⟩ := (eventually_all.2 big).exists
  refine hout (φ n) ⟨fun d => ν (φ n) d - ν' d / 2 + μ d / 2, ⟨fun d => ?_, fun d hd => ?_, ?_, fun v => ?_⟩, ?_⟩
  · have := hn d; have := hμ.nonneg d; linarith
  · by_contra hcol
    have h1 : ν (φ n) d = 0 := by_contra fun h => hcol ((hν _).support d h)
    have h2 : ν' d = 0 := by_contra fun h => hcol (mix'.support d h)
    have h3 : μ d = 0 := by_contra fun h => hcol (hμ.support d h)
    exact hd (by rw [h1, h2, h3]; norm_num)
  · rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div, (hν _).total, mix'.total, hμ.total]; norm_num
  · have e : ∀ d, (ν (φ n) d - ν' d / 2 + μ d / 2) * ind d v = ν (φ n) d * ind d v - ν' d * ind d v / 2 + μ d * ind d v / 2 := fun d => by ring
    simp only [e]
    rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div, ← (hν _).marginal, ← mix'.marginal, ← hμ.marginal]; ring
  · have := hn c; dsimp only; linarith

open Classical in
/-- **Affine combinations use no further colourings.** -/
theorem usable_affine {p q : V → ℝ} (hp : Mixture G p) (hq : Mixture G q) {α : Type} [Fintype α] {β : α → ℝ} {r : α → V → ℝ} (h1 : ∑ j, β j = 1)
    (hr : ∀ j, Mixture G (r j) ∧ usable G (r j) ⊆ usable G p) (e : ∀ v, q v = ∑ j, β j * r j v) : usable G q ⊆ usable G p := by
  rintro c ⟨ν, hν, hc⟩
  obtain ⟨μ, hμ, hf⟩ := full hp
  choose ρ hρ using fun j => (hr j).1
  by_contra hn
  let γ : Finset V → ℝ := fun d => ∑ j, β j * ρ j d
  have γ0 : ∀ d, d ∉ usable G p → γ d = 0 := fun d hd => sum_eq_zero fun j _ => by
    rw [by_contra fun h => hd ((hr j).2 (usable_of_ne (hρ j) h)), mul_zero]
  have γ1 : ∑ d, γ d = 1 := by simp only [γ]; rw [sum_comm]; simp only [← mul_sum, (hρ _).total, mul_one, h1]
  have γm : ∀ v, ∑ d, γ d * ind d v = q v := fun v => by
    simp only [γ, sum_mul]; rw [sum_comm, e]
    refine sum_congr rfl fun j _ => ?_
    rw [(hρ j).marginal v, mul_sum]; exact sum_congr rfl fun d _ => by ring
  -- a small step
  have : ∀ d, ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ ≤ ε → 0 ≤ μ d - δ * γ d := fun d => by
    by_cases hd : d ∈ usable G p
    · have := (hf d).1 hd
      refine ⟨μ d / (|γ d| + 1), by positivity, fun δ h0 hδ => ?_⟩
      have a1 : δ * γ d ≤ δ * (|γ d| + 1) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) h0.le
      have a2 := (le_div_iff₀ (by positivity : 0 < |γ d| + 1)).1 hδ
      linarith
    · exact ⟨1, one_pos, fun δ _ _ => by rw [γ0 d hd, mul_zero, sub_zero]; exact hμ.nonneg d⟩
  choose ε εpos hε using this
  obtain ⟨d₀, -, hmin⟩ := exists_min_image (univ : Finset (Finset V)) ε ⟨c, mem_univ c⟩
  have δpos := εpos d₀
  refine hn ⟨fun d => μ d - ε d₀ * γ d + ε d₀ * ν d, ⟨fun d => ?_, fun d hd => ?_, ?_, fun v => ?_⟩, ?_⟩
  · exact add_nonneg (hε d _ δpos (hmin d (mem_univ d))) (mul_nonneg δpos.le (hν.nonneg d))
  · by_contra hcol
    have h1 : μ d = 0 := by_contra fun h => hcol (hμ.support d h)
    have h2 : ν d = 0 := by_contra fun h => hcol (hν.support d h)
    have h3 : γ d = 0 := γ0 d fun h => hcol (usable_colouring h)
    exact hd (by rw [h1, h2, h3]; ring)
  · rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hμ.total, γ1, hν.total]; ring
  · have e' : ∀ d, (μ d - ε d₀ * γ d + ε d₀ * ν d) * ind d v = μ d * ind d v - ε d₀ * (γ d * ind d v) + ε d₀ * (ν d * ind d v) := fun d => by ring
    simp only [e']
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, γm, ← hμ.marginal, ← hν.marginal]; ring
  · have h1 : γ c = 0 := γ0 c hn
    have h2 := hμ.nonneg c
    have h3 := mul_pos δpos hc
    simp only [h1]; linarith

end

section
variable {V ι : Type} [Fintype V] [Fintype ι] {piece : V → ι} {x : V → E} {s : ι → ℝ}

open Classical in
/-- **One pole is enough**: some unit vector `u` has all colourings that any direction uses, in every piece. -/
theorem exists_pole (hw : ∀ i, PieceWorks x piece i (s i)) : ∃ u : E, ‖u‖ = 1 ∧ ∀ w : E, w ≠ 0 → ∀ i,
    usable (orthGraph (part x piece i)) (noisy (part x piece i) (s i) w) ⊆ usable (orthGraph (part x piece i)) (noisy (part x piece i) (s i) u) := by
  let F : {u : E // ‖u‖ = 1} → ∀ i, Set (Finset {v // piece v = i}) := fun u i => usable (orthGraph (part x piece i)) (noisy (part x piece i) (s i) u)
  obtain ⟨u₁, h₁⟩ : ∃ u : E, ‖u‖ = 1 := exists_norm_eq E zero_le_one
  obtain ⟨_, ⟨⟨⟨u, hu⟩, rfl⟩, hmax⟩⟩ := (Set.toFinite (Set.range F)).exists_maximal ⟨_, ⟨u₁, h₁⟩, rfl⟩
  have ne : ∀ {w : E}, ‖w‖ = 1 → w ≠ 0 := fun h => norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  refine ⟨u, hu, fun w hw0 i => ?_⟩
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  obtain ⟨b, c, t, hb, hct, ew⟩ := exists_circle hu (w := ‖w‖⁻¹ • w) (by simp [norm_smul, hn])
  have scale : noisy (part x piece i) (s i) w = noisy (part x piece i) (s i) (‖w‖⁻¹ • w) := by
    ext v; unfold noisy; rw [cosSq_smul (inv_ne_zero hn)]
  rw [scale, ew]
  -- the path on the circle
  let γ : ℝ → E := fun θ => Real.cos θ • b 0 + Real.sin θ • b 1
  have γ1 : ∀ θ, Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq
  have γn : ∀ θ, ‖γ θ‖ = 1 := fun θ => by
    have : ⟪γ θ, γ θ⟫_ℝ = 1 := by
      rw [inner_co b]; simp [γ, inner_add_right, inner_smul_right, b.inner_eq_ite]; linear_combination γ1 θ
    rw [real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (γ θ)]
  have γ0 : γ 0 = u := by simp [γ, hb]
  have near : ∀ᶠ θ in 𝓝 0, ∀ j, usable (orthGraph (part x piece j)) (noisy (part x piece j) (s j) u) ⊆ usable (orthGraph (part x piece j)) (noisy (part x piece j) (s j) (γ θ)) := by
    refine eventually_all.2 fun j => ?_
    have : ∀ d : Finset {v // piece v = j}, ∀ᶠ θ in 𝓝 0, d ∈ usable (orthGraph (part x piece j)) (noisy (part x piece j) (s j) u) →
        d ∈ usable (orthGraph (part x piece j)) (noisy (part x piece j) (s j) (γ θ)) := fun d => by
      by_cases hd : d ∈ usable (orthGraph (part x piece j)) (noisy (part x piece j) (s j) u)
      · rw [← γ0] at hd
        refine (usable_near (p := fun θ => noisy (part x piece j) (s j) (γ θ)) (fun v => ?_) (fun θ => (hw j).2.2 _ (ne (γn θ))) hd).mono fun _ h _ => h
        have : Continuous fun θ => noisy (part x piece j) (s j) (γ θ) v := by
          simp only [noisy, γ, cosSq_circle b (γ1 _)]; fun_prop
        exact this.tendsto 0
      · exact Eventually.of_forall fun _ h => absurd h hd
    exact (eventually_all.2 this).mono fun θ h d => h d
  have eqn : ∀ᶠ θ in 𝓝 0, usable (orthGraph (part x piece i)) (noisy (part x piece i) (s i) (γ θ)) ⊆ usable (orthGraph (part x piece i)) (noisy (part x piece i) (s i) u) :=
    near.mono fun θ h => (hmax (y := F ⟨γ θ, γn θ⟩) ⟨_, rfl⟩ h) i
  obtain ⟨ε, εpos, hε⟩ := Metric.eventually_nhds_iff.1 eqn
  -- a small angle
  set δ := min (ε / 2) 1
  have δpos : 0 < δ := lt_min (by linarith) one_pos
  have δε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have δ1 : δ ≤ 1 := min_le_right _ _
  have S0 : Real.sin δ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi δpos (by linarith [Real.pi_gt_three])).ne'
  have C0 : Real.cos δ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).ne'
  have works := fun {w : E} (h : w ≠ 0) => (hw i).2.2 w h
  obtain ⟨P, hP⟩ : ∃ P, P * Real.sin δ ^ 2 = t ^ 2 := ⟨t ^ 2 / Real.sin δ ^ 2, div_mul_cancel₀ _ (pow_ne_zero 2 S0)⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q * (Real.cos δ * Real.sin δ) = c * t := ⟨c * t / (Real.cos δ * Real.sin δ), div_mul_cancel₀ _ (mul_ne_zero C0 S0)⟩
  have hs : c ^ 2 - P * Real.cos δ ^ 2 + P = 1 := by linear_combination hct - P * γ1 δ + hP
  refine usable_affine (α := Fin 3) (β := ![c ^ 2 - P * Real.cos δ ^ 2, (P + Q) / 2, (P - Q) / 2])
    (r := ![noisy (part x piece i) (s i) u, noisy (part x piece i) (s i) (γ δ), noisy (part x piece i) (s i) (γ (-δ))])
    (works (ne hu)) (works (circle_ne b hct)) ?_ ?_ ?_
  · simp only [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linear_combination hs
  · intro j; fin_cases j
    · exact ⟨works (ne hu), subset_rfl⟩
    · exact ⟨works (ne (γn δ)), hε (by simpa [abs_of_pos δpos] using δε)⟩
    · exact ⟨works (ne (γn (-δ))), hε (by simpa [abs_of_pos δpos] using δε)⟩
  · intro v
    have g0 : γ 0 = (1 : ℝ) • b 0 + (0 : ℝ) • b 1 := by simp [γ]
    rw [← γ0]
    simp only [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold noisy
    rw [g0]; simp only [γ]
    rw [cosSq_circle b hct, cosSq_circle b (γ1 δ), cosSq_circle b (γ1 (-δ)), cosSq_circle b (by norm_num)]
    rw [Real.cos_neg, Real.sin_neg]
    generalize co b (part x piece i v) 0 = A; generalize co b (part x piece i v) 1 = B
    linear_combination -(1 - s i) / 3 * hs - s i * B ^ 2 * hP - 2 * s i * A * B * hQ

open Classical in
/-- **084b, section 1, for a list of the crossings.** -/
theorem coupling_list [DecidableEq V] {κ : Type} [Fintype κ] {a b : κ → V} (L : Lists x piece a b) (hx : RealRays x) (hb : BasesInside x piece) (hu : Uncolourable x)
    (hw : ∀ i, PieceWorks x piece i (s i)) :
    45 ≤ ∑ k, (5 - 2 * (s (piece (a k)) * s (piece (b k)))) ∧ ((∃ k, 0 < s (piece (a k)) * s (piece (b k))) → 45 < ∑ k, (5 - 2 * (s (piece (a k)) * s (piece (b k))))) := by
  let m : E → ∀ i, {v // piece v = i} → ℝ := fun u i => noisy (part x piece i) (s i) u
  have hm : ∀ u, u ≠ 0 → ∀ i, Mixture (orthGraph (part x piece i)) (m u i) := fun u hu i => (hw i).2.2 u hu
  have test : ∀ u, u ≠ 0 → 1 ≤ ∑ k, at' (m u) (a k) * at' (m u) (b k) := fun u h => one_le_mean L hb hu (hm u h)
  have av : ∀ B : Axes, ∑ j, weight j * ∑ k, at' (m (dirs B j)) (a k) * at' (m (dirs B j)) (b k) = (∑ k, (5 - 2 * (s (piece (a k)) * s (piece (b k))))) / 45 := fun B => by
    simp only [mul_sum]; rw [sum_comm, sum_div]
    refine sum_congr rfl fun k _ => ?_
    have := average_mul B (hx.1 (a k)) (hx.1 (b k)) (L.adj k).2 (s (piece (a k))) (s (piece (b k)))
    calc _ = _ := this
      _ = _ := by ring
  have ge : 45 ≤ ∑ k, (5 - 2 * (s (piece (a k)) * s (piece (b k)))) := by
    obtain ⟨u, h⟩ : ∃ u : E, ‖u‖ = 1 := exists_norm_eq E zero_le_one
    obtain ⟨B, -⟩ := exists_axes h
    have : ∑ j, weight j * 1 ≤ ∑ j, weight j * ∑ k, at' (m (dirs B j)) (a k) * at' (m (dirs B j)) (b k) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (test _ (dirs_ne B j)) (weight_pos j).le
    rw [av, ← sum_mul, weight_sum] at this; linarith
  refine ⟨ge, fun ⟨k₀, hk₀⟩ => lt_of_le_of_ne ge fun eq => ?_⟩
  obtain ⟨u, hu1, pole⟩ := exists_pole hw
  obtain ⟨B, hB⟩ := exists_axes hu1
  have u0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  -- the average at the pole is one
  have one : ∑ k, at' (m u) (a k) * at' (m u) (b k) = 1 := by
    have h := av B
    rw [← eq, div_self (by norm_num), ← weight_sum] at h
    have z : ∑ j, weight j * (∑ k, at' (m (dirs B j)) (a k) * at' (m (dirs B j)) (b k) - 1) = 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib]; rw [h, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (weight_pos j).le (sub_nonneg.2 (test _ (dirs_ne B j)))).1 z 0 (mem_univ _)
    have := (mul_eq_zero.1 this).resolve_left (weight_pos 0).ne'
    rw [dirs_zero, hB] at this; linarith
  -- so it is one for the uniform point
  have uni : ∑ k, at' (fun i (_ : {v // piece v = i}) => (1 / 3 : ℝ)) (a k) * at' (piece := piece) (fun i _ => (1 / 3 : ℝ)) (b k) = 1 := by
    refine mean_eq_one L hb hu (hm u u0) one fun i => ?_
    choose μ hμ using fun j : Fin 3 => hm (B j) (B.orthonormal.ne_zero j) i
    have key := Mix.average (w := fun _ : Fin 3 => (1 / 3 : ℝ)) (fun _ => by norm_num) (by simp) hμ
    refine ⟨fun c => ∑ j, 1 / 3 * μ j c, ?_, fun c hc => ?_⟩
    · convert key using 1
      ext v; exact (average_axes B (hx.1 v) (s i)).symm
    · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hc
      exact pole (B j) (B.orthonormal.ne_zero j) i (usable_of_ne (hμ j) (right_ne_zero_of_mul hj))
  simp only [at', sum_const, card_univ, nsmul_eq_mul] at uni
  have nine : (Fintype.card κ : ℝ) = 9 := by linarith
  have : ∑ k, (5 - 2 * (s (piece (a k)) * s (piece (b k)))) < ∑ _k : κ, (5 : ℝ) :=
    sum_lt_sum (fun k _ => by have := mul_nonneg (hw (piece (a k))).1 (hw (piece (b k))).1; linarith) ⟨k₀, mem_univ _, by linarith⟩
  rw [sum_const, card_univ, nsmul_eq_mul, nine] at this; linarith

omit [Fintype ι] in
theorem mem_crossings {e : Sym2 V} : e ∈ crossings x piece ↔ e ∈ (orthGraph x).edgeSet ∧ ¬(e.map piece).IsDiag := by
  classical
  unfold crossings; simp

/-- The crossings as a list with orientations. -/
noncomputable def endA (e : crossings x piece) : V := (Quot.out e.1).1
noncomputable def endB (e : crossings x piece) : V := (Quot.out e.1).2

omit [Fintype ι] in
theorem ends (e : crossings x piece) : s(endA e, endB e) = e.1 := Quot.out_eq e.1

omit [Fintype ι] in
theorem lists : Lists x piece (endA (x := x) (piece := piece)) endB where
  adj e := by
    have := (mem_crossings.1 e.2).1
    rwa [← ends e] at this
  ne e := by
    have := (mem_crossings.1 e.2).2
    rwa [← ends e, Sym2.map_mk, Sym2.mk_isDiag_iff] at this
  all v w h1 h2 := by
    have hm : s(v, w) ∈ crossings x piece := mem_crossings.2 ⟨h1, by rwa [Sym2.map_mk, Sym2.mk_isDiag_iff]⟩
    refine ⟨⟨_, hm⟩, ?_⟩
    simpa [Sym2.eq_iff] using ends ⟨_, hm⟩

theorem coupling : Coupling := by
  classical
  intro V ι _ _ x piece s hx hb hu hw
  have := coupling_list (lists (x := x) (piece := piece)) hx hb hu hw
  have e : ∀ k : crossings x piece, pairProduct piece s k.1 = s (piece (endA k)) * s (piece (endB k)) := fun k => by rw [← ends k]; rfl
  have e' : ∑ e ∈ crossings x piece, (5 - 2 * pairProduct piece s e) = ∑ k : crossings x piece, (5 - 2 * (s (piece (endA k)) * s (piece (endB k)))) := by
    rw [← sum_coe_sort]; exact sum_congr rfl fun k _ => by rw [e]
  rw [e']
  refine ⟨this.1, fun ⟨k, hk, h⟩ => this.2 ⟨⟨k, hk⟩, by rwa [← e]⟩⟩

end

end SphericalMixtures
