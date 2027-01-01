import HoleLimits.Statement
import HoleLimits.Prob

/-!
# The cost of a ray, by its degree (062d §2, 062e §1)
-/

open MeasureTheory Finset TriangleRules FrameCover SeventyTwo
open scoped InnerProductSpace ENNReal
namespace HoleLimits

/-- `2 U(45°)` -/
noncomputable def ka : ℝ := 0.048044674420
/-- `3 U(30°)` -/
noncomputable def kb : ℝ := 0.054845757597
/-- `5 U(36°)` -/
noncomputable def kc : ℝ := 0.105239533465

variable {U : ℝ → ℝ}

/-- The line through the bounds at 45° and 30°, in the gap `s`. -/
theorem LossTable.line (T : LossTable U) {s : ℝ} (hs : 0 < s)
    (h : s ≤ Real.pi / 6 ∨ s = Real.pi / 4 ∨ Real.pi / 3 ≤ s) :
    U s ≤ (kb - ka) + (3 * ka - 2 * kb) * (s / (Real.pi / 2)) := by
  have hp := Real.pi_pos
  obtain ⟨t, rfl⟩ : ∃ t, s = t * Real.pi := ⟨s / Real.pi, by field_simp⟩
  have ht : 0 < t := by
    by_contra h'; push Not at h'; nlinarith
  have e : t * Real.pi / (Real.pi / 2) = 2 * t := by field_simp
  rw [e]
  have h1 := T.at60; have h2 := T.at45; have h3 := T.at45'; have h4 := T.at30; have h5 := T.at30'
  unfold ka kb
  rcases h with h | h | h
  · have t6 : t ≤ 1 / 6 := by
      by_contra h'; push Not at h'; nlinarith
    rcases eq_or_lt_of_le t6 with rfl | t6
    · rw [show 1 / 6 * Real.pi = Real.pi / 6 by ring]; linarith
    have c := T.concave.slope_anti_adjacent (x := t * Real.pi) (y := Real.pi / 6)
      (z := 481 / 480 * (Real.pi / 6)) (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity))
      (by nlinarith) (by nlinarith)
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)] at c
    have c' : (U (481 / 480 * (Real.pi / 6)) - U (Real.pi / 6)) * (1 / 6 - t) ≤
        (U (Real.pi / 6) - U (t * Real.pi)) * (1 / 2880) := by
      refine le_of_mul_le_mul_right ?_ hp; nlinarith
    nlinarith
  · have : t = 1 / 4 := by
      have : (t - 1 / 4) * Real.pi = 0 := by rw [sub_mul, h]; ring
      linarith [(mul_eq_zero.1 this).resolve_right hp.ne']
    subst this
    rw [show 1 / 4 * Real.pi = Real.pi / 4 by ring]; linarith
  · have t3 : 1 / 3 ≤ t := by
      by_contra h'; push Not at h'; nlinarith
    rcases eq_or_lt_of_le t3 with rfl | t3
    · rw [show 1 / 3 * Real.pi = Real.pi / 3 by ring]; linarith
    have c := T.concave.slope_anti_adjacent (x := Real.pi / 4) (y := Real.pi / 3)
      (z := t * Real.pi) (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity))
      (by linarith) (by nlinarith)
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)] at c
    have c' : (U (t * Real.pi) - U (Real.pi / 3)) * (1 / 12) ≤
        (U (Real.pi / 3) - U (Real.pi / 4)) * (t - 1 / 3) := by
      refine le_of_mul_le_mul_right ?_ hp; nlinarith
    nlinarith

/-- Jensen: `k` gaps of total length at most `S`. -/
theorem LossTable.jensen (T : LossTable U) {ι : Type*} (s : Finset ι) (g : ι → ℝ) {S : ℝ}
    (hs : s.Nonempty) (h0 : ∀ i ∈ s, 0 < g i) (hS : ∑ i ∈ s, g i ≤ S) :
    ∑ i ∈ s, U (g i) ≤ s.card * U (S / s.card) := by
  have hk : (0 : ℝ) < s.card := by exact_mod_cast card_pos.2 hs
  have h := T.concave.le_map_sum (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := g)
    (fun _ _ => by positivity) (by simp [hk.ne']) (fun i hi => Set.mem_Ici.2 (h0 i hi).le)
  simp only [smul_eq_mul, ← mul_sum] at h
  have pos : 0 ≤ ∑ i ∈ s, g i := sum_nonneg fun i hi => (h0 i hi).le
  have h2 : U ((s.card : ℝ)⁻¹ * ∑ i ∈ s, g i) ≤ U (S / s.card) := by
    refine T.mono (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (div_nonneg (pos.trans hS) hk.le)) ?_
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hS (by positivity)
  have := h.trans h2
  rwa [inv_mul_le_iff₀ hk] at this

/-- The bound by the degree: `p = c - a - b` extra for degree five outside the bases. -/
noncomputable def cost (d : ℕ) (ex : Prop) [Decidable ex] : ℝ :=
  (6 - d) * ka + (d - 4) * kb + if ex then kc - ka - kb else 0

variable {V : Type} [Fintype V] {x : V → E}

open Classical in
/-- The frames in which `v` is erased: some perpendicular ray with the same label has a score that
is not larger. -/
noncomputable def Er (x : V → E) (v : V) : Set (Fin 3 → E) :=
  {e | ∃ w, (orthGraph x).Adj v w ∧ Beats (coo e (x w)) (coo e (x v))}

theorem ex_axis {u : E} (hu : u ≠ 0) : ∃ f g h, Axis u f g h := by
  obtain ⟨bs, hbs⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E)
    (ι := Fin 3) (by simp) (v := fun _ => nz u) (s := {2}) (by
      refine ⟨fun _ => nz_norm hu, fun i j h => absurd (Subtype.ext (i.2.trans j.2.symm)) h⟩)
  refine ⟨bs 0, bs 1, bs 2, ?_, ‖u‖, norm_ne_zero_iff.2 hu, ?_⟩
  · have : ![bs 0, bs 1, bs 2] = bs := by ext i; fin_cases i <;> rfl
    rw [this]; exact bs.orthonormal
  · rw [hbs 2 rfl, nz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_smul]

/-- A vector perpendicular to the axis points at some angle. -/
theorem ex_angle {u f g h y : E} (H : Axis u f g h) (hy : y ≠ 0) (o : ⟪u, y⟫_ℝ = 0) :
    ∃ β r : ℝ, r ≠ 0 ∧ y = r • pt f g β := by
  have h0 := H.perp o
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  set a := ⟪y, f⟫_ℝ with ha
  set b := ⟪y, g⟫_ℝ with hb
  have n1 : a * a + b * b = ‖y‖ ^ 2 := by
    have := H.expand y y; rw [h0, real_inner_self_eq_norm_sq] at this; linarith
  have hz : ‖(⟨a, b⟩ : ℂ)‖ = ‖y‖ := by
    rw [Complex.norm_def, Complex.normSq_mk, n1, Real.sqrt_sq (norm_nonneg _)]
  have hz0 : (⟨a, b⟩ : ℂ) ≠ 0 := by intro h; rw [h] at hz; exact hn (by rw [← hz]; simp)
  refine ⟨Complex.arg ⟨a, b⟩, ‖y‖, hn, ?_⟩
  refine ext_inner_right ℝ fun w => ?_
  rw [H.expand y w, h0, pt, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, Complex.cos_arg hz0, Complex.sin_arg, hz, real_inner_comm f w,
    real_inner_comm g w]
  simp only [← ha, ← hb]
  field_simp; ring

theorem pt_pi (f g : E) (β : ℝ) (k : ℤ) : ∃ s : ℝ, s ≠ 0 ∧ pt f g (β + k * Real.pi) = s • pt f g β := by
  have h : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨(-1) ^ k, h, ?_⟩
  unfold pt
  rw [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, smul_add, smul_smul, smul_smul]

open Classical in
/-- **The chance to erase a ray**, by its degree. -/
theorem cost_le {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) (T : LossTable U) (hx : Rays x) (v : V) :
    μ (Er x v) ≤ ENNReal.ofReal (cost (deg x v) (deg x v = 5 ∧ ¬Covered x v)) := by
  set G := orthGraph x
  have hcard : (G.neighborFinset v).card = deg x v := SimpleGraph.card_neighborFinset_eq_degree _ _
  obtain ⟨f, g, h, H⟩ := ex_axis (hx.ne_zero v)
  obtain ⟨ff, gg, hh, fg, fh, gh⟩ := H.facts
  have ex : ∀ w ∈ G.neighborFinset v, ∃ β r : ℝ, r ≠ 0 ∧ x w = r • pt f g β := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact ex_angle H (hx.ne_zero w) hw.2
  choose! β r hr hβ using ex
  set N := G.neighborFinset v with hN
  set Φ := (N.image β).image (fun β : ℝ => (β : Cir)) with hΦ
  let γ : V → Cir := fun w => (β w : Cir)
  have hΦ' : Φ = N.image γ := by rw [hΦ, image_image]; rfl
  have inj : Set.InjOn γ N := by
    intro w hw w' hw' he
    by_contra hne
    have h1 : ((β w' - β w : ℝ) : Cir) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]; exact he.symm
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff Real.pi).1 h1
    rw [zsmul_eq_mul] at hk
    obtain ⟨s, hs, hs'⟩ := pt_pi f g (β w) k
    rw [show β w + k * Real.pi = β w' by linarith] at hs'
    refine hx.not_parallel w w' hne (r w' * s * (r w)⁻¹) ?_
    rw [hβ w' hw', hβ w hw, hs', smul_smul, smul_smul]
    congr 1; have := hr w hw; field_simp
  have cΦ : Φ.card = deg x v := by rw [hΦ', card_image_of_injOn inj, hcard]
  have hEr : Er x v = ErB (x v) f g (N.image β) := by
    have key : ∀ e w, w ∈ N → (Beats (coo e (x w)) (coo e (x v)) ↔
        Beats (coo e (pt f g (β w))) (coo e (x v))) := by
      intro e w hw
      rw [← beats_smul (y := coo e (pt f g (β w))) (hr w hw)]
      have : coo e (x w) = fun i => r w * coo e (pt f g (β w)) i := by
        ext i; unfold coo; rw [← real_inner_smul_left, ← hβ w hw]
      rw [this]
    ext e; simp only [Er, ErB, Set.mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨w, hw, hb⟩
      have hw' : w ∈ N := (SimpleGraph.mem_neighborFinset _ _ _).2 hw
      exact ⟨_, ⟨w, hw', rfl⟩, (key e w hw').1 hb⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, hb⟩
      exact ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).1 hw, (key e w hw).2 hb⟩
  obtain ⟨gp, hgp⟩ := exists_gaps Φ
  have h1 := erase_le hμ H (N.image β) (gp := gp) fun φ hφ => ⟨(hgp φ hφ).1, (hgp φ hφ).2.2.2⟩
  rw [← hEr] at h1
  have h2 : ∑ φ ∈ Φ, ENNReal.ofReal (Q (gp φ)) ≤ ENNReal.ofReal (∑ φ ∈ Φ, U (gp φ)) := by
    have hU : ∀ φ ∈ Φ, 0 ≤ U (gp φ) := fun φ hφ => by
      have a := T.mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hgp φ hφ).1.le) (hgp φ hφ).1.le
      have b := T.bound 0 le_rfl
      have c : Q 0 = 0 := by
        have h0 : ∫ p, min 0 (ell fun i => p i) ∂TenBases.ballMeasure = 0 := by
          rw [integral_eq_zero_of_ae]
          filter_upwards [ae_gen] with p hp using min_eq_left (ell_nonneg hp)
        rw [Q_eq, h0, zero_div]
      linarith
    rw [ENNReal.ofReal_sum_of_nonneg hU]
    exact sum_le_sum fun φ hφ => ENNReal.ofReal_le_ofReal (T.bound _ (hgp φ hφ).1.le)
  refine h1.trans (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  have hp := Real.pi_pos
  have pr : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * U (Real.pi / 2 / k) ≤ (3 - k) * ka + (k - 2) * kb := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have := T.line (s := Real.pi / 2 / k) (by positivity) (by
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | h3
      · right; right; push_cast; linarith
      · right; left; push_cast; ring
      · left
        rw [div_le_iff₀ hk0]
        have : (3 : ℝ) ≤ k := by exact_mod_cast h3
        nlinarith)
    have := mul_le_mul_of_nonneg_left this hk0.le
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have kpos : 0 < kc - ka - kb := by unfold kc ka kb; norm_num
  by_cases hc : Covered x v
  · -- the two mates cut the circle into halves
    obtain ⟨w, u, vw, vu, wu⟩ := hc
    have hw : w ∈ N := (SimpleGraph.mem_neighborFinset _ _ _).2 vw
    have hu : u ∈ N := (SimpleGraph.mem_neighborFinset _ _ _).2 vu
    have o : Real.cos (β u - β w) = 0 := by
      have := wu.2
      rw [hβ w hw, hβ u hu, real_inner_smul_left, real_inner_smul_right] at this
      have := (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hr w hw))).resolve_left (hr u hu)
      unfold pt at this
      rw [inner_add_left, inner_add_right, inner_add_right] at this
      simp only [real_inner_smul_left, real_inner_smul_right, ff, gg, fg, real_inner_comm f g] at this
      rw [Real.cos_sub]; linarith
    have hcir : ((Real.pi / 2 : ℝ) : Cir) = γ u - γ w := by
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 o
      have : ((β u - β w - Real.pi / 2 : ℝ) : Cir) = 0 :=
        (AddCircle.coe_eq_zero_iff Real.pi).2 ⟨k, by rw [hk, zsmul_eq_mul]; ring⟩
      rw [AddCircle.coe_sub, AddCircle.coe_sub, sub_eq_zero] at this; exact this.symm
    have mw : γ w ∈ Φ := by rw [hΦ']; exact mem_image_of_mem _ hw
    have mu : γ u ∈ Φ := by rw [hΦ']; exact mem_image_of_mem _ hu
    set Φ1 := Φ.filter fun φ => rep (φ - γ w) ≤ Real.pi / 2 with h1
    set Φ2 := Φ.filter fun φ => ¬rep (φ - γ w) ≤ Real.pi / 2 with h2
    have hcd : Φ1.card + Φ2.card = deg x v := by
      rw [← cΦ]; exact card_filter_add_card_filter_not _
    have ne1 : γ u ∈ Φ1 := mem_filter.2 ⟨mu, by
      rw [← hcir]
      have := eq_of_coe (a := rep ((Real.pi / 2 : ℝ) : Cir)) (b := Real.pi / 2) (coe_rep _) (by
        have := rep_mem ((Real.pi / 2 : ℝ) : Cir); rw [abs_lt]; constructor <;> linarith)
      rw [this]⟩
    have ne2 : γ w ∈ Φ2 := mem_filter.2 ⟨mw, by
      rw [sub_self]
      intro hle
      have m := rep_mem (0 : Cir)
      have := eq_of_coe (a := rep (0 : Cir)) (b := 0) (by rw [coe_rep]; rfl) (by
        rw [abs_lt]; constructor <;> linarith)
      linarith⟩
    have s1 : ∑ φ ∈ Φ1, gp φ ≤ Real.pi / 2 := by
      have := sum_arc (g := gp) (fun φ hφ => (hgp φ hφ).2.2.1) (filter_subset _ _ : Φ1 ⊆ Φ)
        (z := γ w) mw (a := 0) (b := Real.pi / 2) le_rfl (by positivity) (by rw [sub_self]; rfl)
        fun φ hφ => ⟨(rep_mem _).1, (mem_filter.1 hφ).2⟩
      linarith
    have s2 : ∑ φ ∈ Φ2, gp φ ≤ Real.pi / 2 := by
      have := sum_arc (g := gp) (fun φ hφ => (hgp φ hφ).2.2.1) (filter_subset _ _ : Φ2 ⊆ Φ)
        (z := γ w) mu (a := Real.pi / 2) (b := Real.pi) (by positivity) (by linarith) hcir
        fun φ hφ => ⟨not_le.1 (mem_filter.1 hφ).2, (rep_mem _).2⟩
      linarith
    have j1 := T.jensen Φ1 gp ⟨_, ne1⟩ (fun φ hφ => (hgp φ (mem_filter.1 hφ).1).1) s1
    have j2 := T.jensen Φ2 gp ⟨_, ne2⟩ (fun φ hφ => (hgp φ (mem_filter.1 hφ).1).1) s2
    have p1 := pr Φ1.card (card_pos.2 ⟨_, ne1⟩)
    have p2 := pr Φ2.card (card_pos.2 ⟨_, ne2⟩)
    have hsum : ∑ φ ∈ Φ1, U (gp φ) + ∑ φ ∈ Φ2, U (gp φ) = ∑ φ ∈ Φ, U (gp φ) :=
      sum_filter_add_sum_filter_not _ _ _
    unfold cost
    rw [if_neg (fun h => h.2 ⟨w, u, vw, vu, wu⟩), ← hcd]
    push_cast; linarith
  · rcases Φ.eq_empty_or_nonempty with h0 | hne
    · have : deg x v = 0 := by rw [← cΦ, h0, card_empty]
      rw [h0, sum_empty]; unfold cost
      rw [this, if_neg (by norm_num)]; unfold ka kb; norm_num
    · obtain ⟨φ₀, h0⟩ := id hne
      have s1 : ∑ φ ∈ Φ, gp φ ≤ Real.pi := by
        have := sum_arc (g := gp) (fun φ hφ => (hgp φ hφ).2.2.1) (Finset.Subset.refl Φ)
          (z := φ₀) h0 (a := 0) (b := Real.pi) le_rfl hp.le (by rw [sub_self]; rfl)
          fun φ hφ => rep_mem _
        linarith
      have j1 := T.jensen Φ gp hne (fun φ hφ => (hgp φ hφ).1) s1
      rw [cΦ] at j1
      have hd : 1 ≤ deg x v := by rw [← cΦ]; exact card_pos.2 hne
      generalize deg x v = d at j1 hd ⊢
      refine j1.trans ?_
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
      unfold cost
      by_cases h5 : d = 5
      · subst h5
        rw [if_pos ⟨rfl, hc⟩]
        have := T.at36
        unfold kc ka kb; push_cast; linarith
      · rw [if_neg (fun h => h5 h.1)]
        have := T.line (s := Real.pi / d) (by positivity) (by
          rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ 6 ≤ d) with rfl | rfl | rfl | rfl | h3
          · right; right; push_cast; linarith
          · right; right; push_cast; linarith
          · right; right; push_cast; linarith
          · right; left; push_cast; ring
          · left
            have : (6 : ℝ) ≤ d := by exact_mod_cast h3
            exact div_le_div_of_nonneg_left hp.le (by norm_num) this)
        have := mul_le_mul_of_nonneg_left this hd0.le
        refine this.trans (le_of_eq ?_)
        field_simp; ring

end HoleLimits
