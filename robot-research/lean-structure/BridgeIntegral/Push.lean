import BridgeIntegral.Reduce

/-!
# The law of the slope `u` for a random spin, and of `(p, q)` for a random axis
-/

open MeasureTheory Set TriangleRules FrameCover GapIntegrals
open scoped InnerProductSpace ENNReal
namespace BridgeIntegral

theorem window' {f : ℝ → ℝ≥0∞} {T : ℝ} (hT : 0 < T) (p : ∀ θ, ∀ k : ℤ, f (θ + k * T) = f θ) (a b : ℝ) :
    ∫⁻ θ in Ioc a (a + T), f θ = ∫⁻ θ in Ioc b (b + T), f θ := by
  refine (isAddFundamentalDomain_Ioc hT a).setLIntegral_eq (isAddFundamentalDomain_Ioc hT b) f fun g θ => ?_
  obtain ⟨g, k, rfl⟩ := g
  change f ((k • T) + θ) = _
  rw [zsmul_eq_mul, add_comm]; exact p θ k

/-- Substitution `τ = tan θ`. -/
theorem tan_sub (G : ℝ → ℝ≥0∞) : ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2), G (Real.tan θ) = ∫⁻ τ, ENNReal.ofReal (1 / (1 + τ ^ 2)) * G τ := by
  have im : Real.arctan '' univ = Ioo (-(Real.pi / 2)) (Real.pi / 2) := by rw [image_univ]; exact Real.range_arctan
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ (fun x _ => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    Real.arctan_strictMono.injective.injOn, setLIntegral_univ]
  refine lintegral_congr fun τ => ?_
  rw [Real.tan_arctan, abs_of_pos (by positivity)]

/-- Affine substitution. -/
theorem affine (G : ℝ → ℝ≥0∞) {c k : ℝ} (hk : k ≠ 0) :
    ∫⁻ τ, ENNReal.ofReal (1 / (1 + τ ^ 2)) * G (c + k * τ) = ∫⁻ u, ENNReal.ofReal (1 / |k| / (1 + ((u - c) / k) ^ 2)) * G u := by
  have im : (fun τ : ℝ => c + k * τ) '' univ = univ := by
    rw [image_univ]; refine range_eq_univ.2 fun u => ⟨(u - c) / k, ?_⟩; change c + k * ((u - c) / k) = u; field_simp; ring
  have inj : InjOn (fun τ : ℝ => c + k * τ) univ := fun a _ b _ h => mul_left_cancel₀ hk (by simpa using h)
  have d : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (fun τ : ℝ => c + k * τ) k univ x := fun x _ => by
    have h : HasDerivAt (fun τ : ℝ => c + k * τ) (k * 1) x := ((hasDerivAt_id x).const_mul k).const_add c
    rw [mul_one] at h; exact h.hasDerivWithinAt
  rw [← setLIntegral_univ (fun u => ENNReal.ofReal (1 / |k| / (1 + ((u - c) / k) ^ 2)) * G u), ← im,
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ d inj, setLIntegral_univ]
  refine lintegral_congr fun τ => ?_
  have : |k| ≠ 0 := abs_ne_zero.2 hk
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg k)]
  congr 2
  rw [show (c + k * τ - c) / k = τ by field_simp; ring]
  field_simp

/-- The density of `u`; `a`, `b`, `c` the absolute coordinates of the axis. -/
noncomputable def Dn (a b c u : ℝ) : ℝ := (1 - c ^ 2) * b / (b ^ 2 + ((1 - c ^ 2) * u - a * c) ^ 2)

/-- **The law of the slope**: `e 2 = x` fixed, `y` turning in the plane at a right angle to it. -/
theorem slope {e : Fin 3 → E} (he : Orthonormal ℝ e) {ς : ℝ} (eς : ς ^ 2 = 1) (hς : co (e 2) 0 * co (e 2) 2 = ς * |co (e 2) 0 * co (e 2) 2|)
    (h1 : co (e 2) 1 ≠ 0) (G : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioc 0 Real.pi, G (-(ς * co (tu θ e 0) 0 / co (tu θ e 0) 2)) =
      ∫⁻ u, ENNReal.ofReal (Dn |co (e 2) 0| |co (e 2) 1| |co (e 2) 2| u) * G u := by
  have T := Real.pi_pos
  have S : co (e 2) 0 ^ 2 + co (e 2) 1 ^ 2 + co (e 2) 2 ^ 2 = 1 := by
    have := inner_sum ax_on (e 2) (e 2)
    rw [real_inner_self_eq_norm_sq, he.1 2] at this; unfold co; linarith
  have b0 : 0 < co (e 2) 1 ^ 2 := by positivity
  obtain ⟨α, hα⟩ := polar he (ax_on.1 2)
  obtain ⟨β, hβ⟩ := polar he (ax_on.1 0)
  have D := inner_sum (tu_on 0 he) (ax 0) (ax 2)
  rw [ax_on.2 (by decide : (0 : Fin 3) ≠ 2), tu_two, (hα 0).1, (hα 0).2, (hβ 0).1, (hβ 0).2] at D
  have c0 : ∀ θ i, co (tu θ e 0) i = ⟪ax i, tu θ e 0⟫_ℝ := fun θ i => real_inner_comm _ _
  have c2 : ∀ i, ⟪ax i, e 2⟫_ℝ = co (e 2) i := fun i => real_inner_comm _ _
  have a0 : ∀ θ, co (tu θ e 0) 0 = √(1 - co (e 2) 0 ^ 2) * Real.cos (θ - β) := fun θ => by rw [c0, (hβ θ).1, c2]
  have a2 : ∀ θ, co (tu θ e 0) 2 = √(1 - co (e 2) 2 ^ 2) * Real.cos (θ - α) := fun θ => by rw [c0, (hα θ).1, c2]
  rw [c2, c2] at D
  generalize co (e 2) 0 = a at *
  generalize co (e 2) 1 = b at *
  generalize co (e 2) 2 = c at *
  have r1 : 0 < 1 - a ^ 2 := by nlinarith [sq_nonneg c]
  have r2 : 0 < 1 - c ^ 2 := by nlinarith [sq_nonneg a]
  have q1 := Real.sq_sqrt r1.le
  have q2 := Real.sq_sqrt r2.le
  have p1 := Real.sqrt_pos.2 r1
  have p2 := Real.sqrt_pos.2 r2
  generalize √(1 - a ^ 2) = r at *
  generalize √(1 - c ^ 2) = w at *
  -- the angle between the two projections
  have C : r * w * Real.cos (α - β) = -(a * c) := by
    have : Real.cos (α - β) = Real.cos (0 - α) * Real.cos (0 - β) + Real.sin (0 - α) * Real.sin (0 - β) := by
      rw [← Real.cos_sub, ← Real.cos_neg]; congr 1; ring
    rw [this]; linarith
  have Sn : (r * w * Real.sin (α - β)) ^ 2 = b ^ 2 := by
    have := Real.sin_sq_add_cos_sq (α - β)
    have z : (r * w * Real.sin (α - β)) ^ 2 = r ^ 2 * w ^ 2 - (r * w * Real.cos (α - β)) ^ 2 := by linear_combination r ^ 2 * w ^ 2 * this
    rw [z, C, q1, q2]; linear_combination -S
  obtain ⟨k, kd⟩ : ∃ k, k = ς * (r * Real.sin (α - β)) / w := ⟨_, rfl⟩
  have hk2 : k ^ 2 = b ^ 2 / (1 - c ^ 2) ^ 2 := by
    rw [kd, div_pow, mul_pow, eς, one_mul, ← Sn, ← q2]; field_simp
  have hk : k ≠ 0 := fun h => by
    rw [h] at hk2; have : 0 < b ^ 2 / (1 - c ^ 2) ^ 2 := by positivity
    rw [← hk2] at this; norm_num at this
  have ak : |k| = |b| / (1 - c ^ 2) := by
    refine (sq_eq_sq₀ (abs_nonneg _) (by positivity)).1 ?_
    rw [sq_abs, div_pow, sq_abs]; exact hk2
  have val : ∀ θ, Real.cos (θ - α) ≠ 0 → -(ς * co (tu θ e 0) 0 / co (tu θ e 0) 2) = |a| * |c| / (1 - c ^ 2) + k * Real.tan (θ - α) := fun θ h => by
    rw [a0, a2, show θ - β = (θ - α) + (α - β) by ring, Real.cos_add, Real.tan_eq_sin_div_cos, ← q2]
    have : |a| * |c| = -(ς * (r * w * Real.cos (α - β))) := by rw [C, ← abs_mul]; linear_combination -|a * c| * eς - ς * hς
    rw [this, kd]; field_simp; ring
  let H : ℝ → ℝ≥0∞ := fun θ => G (|a| * |c| / (1 - c ^ 2) + k * Real.tan (θ - α))
  have e1 : ∫⁻ θ in Ioc 0 Real.pi, G (-(ς * co (tu θ e 0) 0 / co (tu θ e 0) 2)) = ∫⁻ θ in Ioc 0 Real.pi, H θ := by
    refine lintegral_congr_ae (Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) ?_)
    have : (Ax (α + Real.pi / 2))ᶜ ∈ ae (volume : Measure ℝ) := compl_mem_ae_iff.2 (ax_null _)
    filter_upwards [this] with θ hθ
    have : Real.cos (θ - α) ≠ 0 := fun h => by
      obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 h
      exact hθ ⟨2 * n, by push_cast; linarith⟩
    simp only [H]; rw [val θ this]
  have per : ∀ θ, ∀ n : ℤ, H (θ + n * Real.pi) = H θ := fun θ n => by
    simp only [H]; rw [show θ + n * Real.pi - α = (θ - α) + n * Real.pi by ring, Real.tan_add_int_mul_pi]
  have e2 := window' T per 0 (α - Real.pi / 2)
  rw [zero_add] at e2
  have e3 : ∫⁻ θ in Ioc (α - Real.pi / 2) (α - Real.pi / 2 + Real.pi), H θ =
      ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2), G (|a| * |c| / (1 - c ^ 2) + k * Real.tan θ) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    have := shift H (-(Real.pi / 2)) (Real.pi / 2) α
    rw [show -(Real.pi / 2) + α = α - Real.pi / 2 by ring, show Real.pi / 2 + α = α - Real.pi / 2 + Real.pi by ring] at this
    rw [this]; refine lintegral_congr fun θ => ?_
    simp only [H]; rw [add_sub_cancel_right]
  rw [e1, e2, e3, tan_sub (fun τ => G (|a| * |c| / (1 - c ^ 2) + k * τ)), affine G hk]
  refine lintegral_congr fun u => ?_
  congr 2
  have b1 : 0 < |b| := abs_pos.2 fun h => by rw [h] at b0; norm_num at b0
  have kk : ((u - |a| * |c| / (1 - c ^ 2)) / k) ^ 2 = ((1 - c ^ 2) * u - |a| * |c|) ^ 2 / |b| ^ 2 := by
    rw [div_pow, hk2, sq_abs]
    have : b ^ 2 ≠ 0 := b0.ne'
    field_simp
  unfold Dn
  rw [kk, ak, sq_abs c]
  have : |b| ^ 2 + ((1 - c ^ 2) * u - |a| * |c|) ^ 2 ≠ 0 := by positivity
  field_simp

/-- **The law of `(p, q)`**: density proportional to `1/R³`. -/
theorem plane {K : ℝ → ℝ → ℝ≥0∞} (mK : Measurable fun z : ℝ × ℝ => K z.1 z.2) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ φ in Ioo 0 (Real.pi / 2), K (ha t φ / t) (hb t φ / t) =
      ∫⁻ p in Ioi (0 : ℝ), ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (1 / R p q ^ 3) * K p q := by
  have T := Real.pi_pos
  have mR : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (1 / R z.1 z.2 ^ 3) := by unfold R; fun_prop
  -- radius
  let f : ℝ → ℝ := fun r => 1 / √(1 + r ^ 2)
  have sp : ∀ r : ℝ, 0 < √(1 + r ^ 2) := fun r => Real.sqrt_pos.2 (by positivity)
  have ss : ∀ r : ℝ, √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := fun r => Real.sq_sqrt (by positivity)
  have im : f '' Ioi 0 = Ioo 0 1 := by
    ext t; constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨one_div_pos.2 (sp r), (div_lt_one (sp r)).2 ?_⟩
      have := ss r; have := sp r; have hr : 0 < r := hr; nlinarith
    · intro ht
      have t1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      refine ⟨√(1 - t ^ 2) / t, div_pos (Real.sqrt_pos.2 t1) ht.1, ?_⟩
      have : 1 + (√(1 - t ^ 2) / t) ^ 2 = (1 / t) ^ 2 := by
        have := ht.1.ne'; rw [div_pow, Real.sq_sqrt t1.le]; field_simp; ring
      simp only [f]; rw [this, Real.sqrt_sq (by have := ht.1; positivity), one_div_one_div]
  have inj : InjOn f (Ioi 0) := fun a ha b hb h => by
    have h' : √(1 + a ^ 2) = √(1 + b ^ 2) := by simpa [f] using h
    have := ss a; rw [h', ss b] at this
    exact (pow_left_inj₀ (le_of_lt ha) (le_of_lt hb) two_ne_zero).1 (by linarith)
  have der : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-(r / √(1 + r ^ 2) ^ 3)) (Ioi 0) r := fun r _ => by
    have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by simpa using (hasDerivAt_pow 2 r).const_add 1
    have h2 := (h1.sqrt (by positivity)).inv (sp r).ne'
    have h3 : HasDerivAt f (-(r / √(1 + r ^ 2) ^ 3)) r := by
      convert h2 using 1
      · funext x; simp [f]
      · have := (sp r).ne'; field_simp
    exact h3.hasDerivWithinAt
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi der inj]
  -- the plane
  let J : ℝ × ℝ → ℝ≥0∞ := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator fun z => ENNReal.ofReal (1 / R z.1 z.2 ^ 3) * K z.1 z.2
  have mJ : Measurable J := (mR.mul mK).indicator (measurableSet_Ioi.prod measurableSet_Ioi)
  have rhs : ∫⁻ p in Ioi (0 : ℝ), ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (1 / R p q ^ 3) * K p q = ∫⁻ z, J z := by
    rw [lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi), Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (lintegral_prod _ (mR.mul mK).aemeasurable).symm
  rw [rhs, ← lintegral_comp_polarCoord_symm J, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by
    refine Measurable.aemeasurable ?_
    exact (measurable_fst.ennreal_ofReal).smul (mJ.comp continuous_polarCoord_symm.measurable))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  have ft : √(1 - f r ^ 2) / f r = r := by
    have : 1 - f r ^ 2 = (r / √(1 + r ^ 2)) ^ 2 := by
      have := ss r; have := (sp r).ne'; simp only [f]; rw [div_pow, div_pow]; field_simp; linarith
    have h := sp r
    rw [this, Real.sqrt_sq (by positivity)]; simp only [f]; field_simp
  have h1 : ∀ φ, ha (f r) φ / f r = r * Real.cos φ := fun φ => by unfold ha; rw [mul_div_right_comm, ft]
  have h2 : ∀ φ, hb (f r) φ / f r = r * Real.sin φ := fun φ => by unfold hb; rw [mul_div_right_comm, ft]
  simp only [h1, h2, smul_eq_mul, polarCoord_symm_apply]
  have sub : Ioo 0 (Real.pi / 2) ⊆ Ioo (-Real.pi) Real.pi := Ioo_subset_Ioo (by linarith) (by linarith)
  have cut : ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * J (r * Real.cos φ, r * Real.sin φ) =
      ∫⁻ φ in Ioo 0 (Real.pi / 2), ENNReal.ofReal r * J (r * Real.cos φ, r * Real.sin φ) := by
    rw [← inter_eq_left.2 sub, ← setLIntegral_indicator measurableSet_Ioo]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    by_cases m : φ ∈ Ioo 0 (Real.pi / 2)
    · rw [indicator_of_mem m]
    · rw [indicator_of_notMem m]
      have : (r * Real.cos φ, r * Real.sin φ) ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun h => m (by
        have c : 0 < Real.cos φ := (mul_pos_iff_of_pos_left hr).1 h.1
        have s : 0 < Real.sin φ := (mul_pos_iff_of_pos_left hr).1 h.2
        constructor
        · by_contra k
          exact absurd s (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 k) hφ.1.le))
        · by_contra k
          exact absurd c (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 k) (by linarith [hφ.2]))))
      simp only [J]; rw [indicator_of_notMem this, mul_zero]
  rw [cut, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have c := Real.cos_pos_of_mem_Ioo (x := φ) ⟨by linarith [hφ.1], hφ.2⟩
  have s := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2])
  have mem : (r * Real.cos φ, r * Real.sin φ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mul_pos hr c, mul_pos hr s⟩
  simp only [J]
  rw [indicator_of_mem mem, ← mul_assoc, ← ENNReal.ofReal_mul hr.le]
  congr 2
  have RR : R (r * Real.cos φ) (r * Real.sin φ) = √(1 + r ^ 2) := by
    unfold R; congr 1; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
  rw [RR, abs_neg, abs_of_pos (by have := sp r; positivity)]; ring

end BridgeIntegral
