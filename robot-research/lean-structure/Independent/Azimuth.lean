import Independent.Sharp

/-!
# The share of a polygon with given directions of the sides (note 001, "From the graph to five angles")

`a, b, c` an orthonormal frame, `n` lines in the plane of `b, c` at the angles `ψ 0 ≤ ψ 1 ≤ … ≤ ψ (n-1)`, `ψ n = ψ 0 + π`.
The directions nearer to `a` than to all these lines have at least the share `1 - ∑ ft (gap)`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Independent

open TriangleRules (E)
open StarBases Polygon CapRule
open TenBases (ballMeasure)

/-- `arcsin (sin(t/2)/√2)`. -/
noncomputable def th (t : ℝ) : ℝ := Real.arcsin (Real.sin (t / 2) / √2)

/-- The function `f` of note 001: `f(t) = (2/π) arcsin(sin(t/2)/√2)`. -/
noncomputable def ft (t : ℝ) : ℝ := 2 / Real.pi * th t

/-- `|cos s|/√(1+cos² s)`. -/
noncomputable def gg (s : ℝ) : ℝ := |Real.cos s| / √(1 + Real.cos s ^ 2)

lemma gg_cont : Continuous gg := by
  unfold gg
  exact Continuous.div (by fun_prop) (by fun_prop) fun s => (Real.sqrt_pos.2 (by positivity)).ne'

lemma gg_nonneg (s : ℝ) : 0 ≤ gg s := by unfold gg; positivity

lemma gg_lt_one (s : ℝ) : gg s < 1 := by
  unfold gg
  rw [div_lt_one (by positivity), Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith

lemma gg_mono {s t : ℝ} (h : |Real.cos s| ≤ |Real.cos t|) : gg s ≤ gg t := by
  have h2 := sq_le_sq.2 h
  unfold gg
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), sq_abs, sq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma gg_pi (s : ℝ) : gg (s + Real.pi) = gg s := by unfold gg; rw [Real.cos_add_pi]; simp

lemma gg_neg (s : ℝ) : gg (-s) = gg s := by unfold gg; rw [Real.cos_neg]

lemma lt_of_gg {s t : ℝ} (h : gg s < t) : (1 - t ^ 2) * Real.cos s ^ 2 < t ^ 2 := by
  have p : 0 < √(1 + Real.cos s ^ 2) := by positivity
  have t0 := (gg_nonneg s).trans_lt h
  unfold gg at h
  rw [div_lt_iff₀ p] at h
  have := (sq_lt_sq₀ (abs_nonneg _) (by positivity)).2 h
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at this
  linarith

/-- `∫ gg` from 0. -/
lemma int_gg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ Real.pi / 2) :
    ∫ s in (0:ℝ)..w, gg s = Real.arcsin (Real.sin w / √2) := by
  have r0 : 0 < √2 := by positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have d : ∀ s ∈ uIcc 0 w, HasDerivAt (fun s => Real.arcsin (Real.sin s / √2)) (gg s) s := by
    intro s hs
    rw [uIcc_of_le h0] at hs
    have c0 : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
    have b : |Real.sin s / √2| < 1 := by
      rw [abs_div, abs_of_pos r0, div_lt_one r0]
      exact (Real.abs_sin_le_one s).trans_lt (by rw [Real.lt_sqrt] <;> norm_num)
    have h := HasDerivAt.comp (h₂ := Real.arcsin) s
      (Real.hasDerivAt_arcsin (by linarith [(abs_lt.1 b).1]) (abs_lt.1 b).2.ne) ((Real.hasDerivAt_sin s).div_const √2)
    refine HasDerivAt.congr_deriv h ?_
    unfold gg
    rw [abs_of_nonneg c0, div_pow, r2, show 1 - Real.sin s ^ 2 / 2 = (1 + Real.cos s ^ 2) / 2 by
      rw [Real.sin_sq]; ring, Real.sqrt_div (by positivity)]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (gg_cont.intervalIntegrable _ _)]
  simp

lemma abs_cos_le {s y : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ y) (h2 : y ≤ Real.pi - s) : |Real.cos y| ≤ |Real.cos s| := by
  have h := Real.pi_pos
  have c := Real.cos_nonneg_of_mem_Icc (x := s) ⟨by linarith, by linarith⟩
  rw [abs_of_nonneg c, abs_le]
  constructor
  · rw [neg_le, ← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1

/-- **The share of the polygon.** -/
theorem sh_polygon {a b c : E} (h : Frame a b c) {n : ℕ} (hn : 0 < n) (ψ : ℕ → ℝ)
    (mono : ∀ j < n, ψ j ≤ ψ (j + 1)) (hψ : ψ n = ψ 0 + Real.pi) :
    1 - ∑ j ∈ Finset.range n, ft (ψ (j + 1) - ψ j) ≤
      sh {p | ∀ k < n, (Real.cos (ψ k) * ⟪p, b⟫_ℝ + Real.sin (ψ k) * ⟪p, c⟫_ℝ) ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
  have hπ := Real.pi_pos
  have ne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.2 hn⟩
  let M : ℝ → ℝ := fun θ => (Finset.range n).sup' ne fun k => gg (θ - ψ k)
  have cM : Continuous M := Continuous.finset_sup'_apply ne fun k _ => gg_cont.comp (by fun_prop)
  have M1 : ∀ θ, M θ < 1 := fun θ => (Finset.sup'_lt_iff ne).2 fun k _ => gg_lt_one _
  have M0 : ∀ θ, 0 ≤ M θ := fun θ => (gg_nonneg _).trans (Finset.le_sup' (fun k => gg (θ - ψ k)) (Finset.mem_range.2 hn))
  have pM : Function.Periodic M Real.pi := by
    intro θ; simp only [M]; congr 1; funext k; rw [add_sub_right_comm, gg_pi]
  -- monotone chain
  have ord : ∀ i j, i ≤ j → j ≤ n → ψ i ≤ ψ j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans (mono j (by omega))
  -- the integral over one gap
  have gap1 : ∀ j < n, ∫ θ in ψ j..ψ (j + 1), M θ ≤ 2 * th (ψ (j + 1) - ψ j) := by
    intro j hj
    have m := mono j hj
    set w := (ψ (j + 1) - ψ j) / 2 with hw
    have w0 : 0 ≤ w := by linarith
    have a0 := ord 0 j (Nat.zero_le _) hj.le
    have a1 := ord (j + 1) n hj le_rfl
    have w1 : w ≤ Real.pi / 2 := by linarith
    have i := fun u v => cM.intervalIntegrable (μ := volume) u v
    have L : ∫ θ in ψ j..(ψ j + w), M θ ≤ ∫ s in (0:ℝ)..w, gg s := by
      have e : ∫ θ in ψ j..(ψ j + w), gg (θ - ψ j) = ∫ s in (0:ℝ)..w, gg s := by
        rw [intervalIntegral.integral_comp_sub_right (fun s => gg s)]; congr 1 <;> ring
      rw [← e]
      refine intervalIntegral.integral_mono_on (by linarith) (i _ _)
        ((gg_cont.comp (by fun_prop : Continuous fun θ => θ - ψ j)).intervalIntegrable _ _) fun θ hθ => ?_
      refine Finset.sup'_le _ _ fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      rcases le_or_gt k j with hkj | hkj
      · have := ord 0 k (Nat.zero_le _) hk.le
        have := ord k j hkj hj.le
        exact gg_mono (abs_cos_le (by linarith [hθ.1]) (by linarith) (by linarith [hθ.2]))
      · have := ord (j + 1) k hkj hk.le
        have := ord k n hk.le le_rfl
        rw [← gg_neg]
        exact gg_mono (abs_cos_le (by linarith [hθ.1]) (by linarith [hθ.2]) (by linarith [hθ.1]))
    have R : ∫ θ in (ψ j + w)..ψ (j + 1), M θ ≤ ∫ s in (0:ℝ)..w, gg s := by
      have e : ∫ θ in (ψ j + w)..ψ (j + 1), gg (ψ (j + 1) - θ) = ∫ s in (0:ℝ)..w, gg s := by
        rw [intervalIntegral.integral_comp_sub_left (fun s => gg s)]; congr 1 <;> linarith
      rw [← e]
      refine intervalIntegral.integral_mono_on (by linarith) (i _ _)
        ((gg_cont.comp (by fun_prop : Continuous fun θ => ψ (j + 1) - θ)).intervalIntegrable _ _) fun θ hθ => ?_
      refine Finset.sup'_le _ _ fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      rcases le_or_gt k j with hkj | hkj
      · have := ord 0 k (Nat.zero_le _) hk.le
        have := ord k j hkj hj.le
        exact gg_mono (abs_cos_le (by linarith [hθ.2]) (by linarith [hθ.1]) (by linarith [hθ.2]))
      · have := ord (j + 1) k hkj hk.le
        have := ord k n hk.le le_rfl
        rw [← gg_neg]
        exact gg_mono (abs_cos_le (by linarith [hθ.2]) (by linarith [hθ.2]) (by linarith [hθ.1]))
    rw [← intervalIntegral.integral_add_adjacent_intervals (i (ψ j) (ψ j + w)) (i _ _)]
    rw [int_gg w0 w1] at L R
    unfold th; linarith
  have tot : ∫ θ in ψ 0..ψ 0 + Real.pi, M θ ≤ ∑ j ∈ Finset.range n, 2 * th (ψ (j + 1) - ψ j) := by
    rw [← hψ, ← intervalIntegral.sum_integral_adjacent_intervals fun k _ => cM.intervalIntegrable _ _]
    exact Finset.sum_le_sum fun j hj => gap1 j (Finset.mem_range.1 hj)
  have two : ∫ θ in -Real.pi..Real.pi, M θ = 2 * ∫ θ in ψ 0..ψ 0 + Real.pi, M θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (cM.intervalIntegrable (-Real.pi) 0) (cM.intervalIntegrable _ _)]
    have e1 := pM.intervalIntegral_add_eq (-Real.pi) (ψ 0)
    have e2 := pM.intervalIntegral_add_eq 0 (ψ 0)
    rw [neg_add_cancel] at e1; rw [zero_add] at e2
    rw [e1, e2]; ring
  -- the upper half of the polygon
  let P : Set (ℝ × ℝ) := {q | M q.2 < q.1}
  have mP : MeasurableSet P := measurableSet_lt (cM.measurable.comp measurable_snd) measurable_fst
  set A := {p : E | 0 < ⟪p, a⟫_ℝ ∧ (ht a p, an b c p) ∈ P} with hA
  have mA : MeasurableSet A :=
    (measurable_side a).inter (((measurable_ht a).prodMk (measurable_an b c)) mP)
  have v : ENNReal.ofReal (∫ θ in -Real.pi..Real.pi, (1 - M θ)) ≤
      volume (P ∩ Ioo (0:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (mP.inter (measurableSet_Ioo.prod measurableSet_Ioo)),
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
        (Filter.Eventually.of_forall fun θ => by simp only [Pi.zero_apply]; linarith [M1 θ]),
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun θ => ?_
    by_cases hθ : θ ∈ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem hθ, ← Real.volume_Ioo]
      exact measure_mono fun t ht' => ⟨ht'.1, ⟨(M0 θ).trans_lt ht'.1, ht'.2⟩, hθ⟩
    · rw [indicator_of_notMem hθ]; exact bot_le
  have shA : 1 / 2 * (1 - ∑ j ∈ Finset.range n, ft (ψ (j + 1) - ψ j)) ≤ sh A := by
    have b1 := ball_cyl h mP
    rw [← hA, sh_eq] at b1
    have b2 : ENNReal.ofReal (1 / 3 * ∫ θ in -Real.pi..Real.pi, (1 - M θ)) ≤ ENNReal.ofReal (4 / 3 * Real.pi * sh A) := by
      rw [b1, ENNReal.ofReal_mul (by norm_num)]; gcongr
    have b3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (sh_nonneg A))).1 b2
    rw [intervalIntegral.integral_sub (by simp) (cM.intervalIntegrable _ _), two, intervalIntegral.integral_const,
      smul_eq_mul] at b3
    have e : ∑ j ∈ Finset.range n, 2 * th (ψ (j + 1) - ψ j) = Real.pi * ∑ j ∈ Finset.range n, ft (ψ (j + 1) - ψ j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      unfold ft; field_simp
    rw [e] at tot
    set S := ∑ j ∈ Finset.range n, ft (ψ (j + 1) - ψ j)
    have : Real.pi * (1 / 2 * (1 - S)) ≤ Real.pi * sh A := by linarith
    exact le_of_mul_le_mul_left this hπ
  -- the polygon contains `A` and `-A`
  set Q := {p : E | ∀ k < n, (Real.cos (ψ k) * ⟪p, b⟫_ℝ + Real.sin (ψ k) * ⟪p, c⟫_ℝ) ^ 2 < ⟪p, a⟫_ℝ ^ 2} with hQ
  have sub : A ⊆ Q := by
    rintro p ⟨h1, h2⟩ k hk
    have p0 : p ≠ 0 := by rintro rfl; simp at h1
    have np := norm_pos_iff.2 p0
    obtain ⟨e1, e2⟩ := polar_an h p0
    have h3 : gg (an b c p - ψ k) < ht a p :=
      (Finset.le_sup' (fun k => gg (an b c p - ψ k)) (Finset.mem_range.2 hk)).trans_lt h2
    have h4 := lt_of_gg h3
    have ea : ⟪p, a⟫_ℝ = ‖p‖ * ht a p := by unfold ht; field_simp
    have t1 : 0 ≤ 1 - ht a p ^ 2 := by
      have := real_inner_le_norm p a
      rw [h.na, mul_one] at this
      have : ht a p ≤ 1 := (div_le_one np).2 this
      have : 0 ≤ ht a p := (gg_nonneg _).trans h3.le
      nlinarith
    rw [e1, e2, show Real.cos (ψ k) * (‖p‖ * √(1 - ht a p ^ 2) * Real.cos (an b c p)) +
      Real.sin (ψ k) * (‖p‖ * √(1 - ht a p ^ 2) * Real.sin (an b c p)) =
      ‖p‖ * √(1 - ht a p ^ 2) * Real.cos (an b c p - ψ k) by rw [Real.cos_sub]; ring, ea, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt t1, mul_assoc]
    exact mul_lt_mul_of_pos_left h4 (by positivity)
  have sub' : A ∪ {p | -p ∈ A} ⊆ Q := by
    rintro p (hp | hp)
    · exact sub hp
    · intro k hk
      have := sub hp k hk
      simp only [inner_neg_left] at this
      linarith [this, show (Real.cos (ψ k) * -⟪p, b⟫_ℝ + Real.sin (ψ k) * -⟪p, c⟫_ℝ) ^ 2 =
        (Real.cos (ψ k) * ⟪p, b⟫_ℝ + Real.sin (ψ k) * ⟪p, c⟫_ℝ) ^ 2 by ring, neg_sq ⟪p, a⟫_ℝ]
  have mA' : MeasurableSet {p : E | -p ∈ A} := measurable_neg mA
  have := sh_mono sub'
  rw [sh_union (disjoint_left.2 fun p h1 h2 => by
    have := h2.1; rw [inner_neg_left] at this; linarith [h1.1]) mA', sh_neg] at this
  linarith

end Independent
