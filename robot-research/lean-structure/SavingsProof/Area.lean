import BlockedCandidates.Main

/-!
# Areas on the sphere as integrals over the azimuth

`band`: a set whose directions have, at the azimuth `u`, a height between `κ + max (φ u) (φ (u - π/2))` and `κ + φ (u - θ)`.  Used for `LL` and `CC`.
`petal`: the same for the set of `JJ`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace SavingsProof

open TriangleRules (E)
open TwoAverages PatternRule Polygon Mates SharedWinner

/-- A primitive of `φ`. -/
noncomputable def Pr (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0:ℝ)..x, φ s

section
variable {φ : ℝ → ℝ} (c : Continuous φ)
include c

lemma pr_sub (x y : ℝ) : ∫ s in x..y, φ s = Pr φ y - Pr φ x := by
  unfold Pr
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 x) (c.intervalIntegrable x y)]; ring

lemma hasDerivAt_pr (x : ℝ) : HasDerivAt (Pr φ) (φ x) x :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt

omit c in
lemma pr_neg (ev : ∀ s, φ (-s) = φ s) (x : ℝ) : Pr φ (-x) = -Pr φ x := by
  unfold Pr
  have := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun s => φ s)
  simp only [ev, neg_zero] at this
  rw [this, intervalIntegral.integral_symm]

/-- The value for one blocker at the angle `θ`. -/
noncomputable def Ps (φ : ℝ → ℝ) (θ : ℝ) : ℝ := 2 * Pr φ (θ / 2) + 2 * Pr φ (Real.pi / 4 - θ / 2) - 2 * Pr φ (Real.pi / 4)

theorem band {a b c' : E} (h : Frame a b c') {A : Set E} (mA : MeasurableSet A) {P : Set (ℝ × ℝ)} (mP : MeasurableSet P)
    (per : ∀ z u, (z, u + Real.pi) ∈ P ↔ (z, u) ∈ P) (char : ∀ p ≠ 0, ∀ α, Az a b c' p α → (p ∈ A ↔ (ht a p, α) ∈ P))
    {θ κ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ Real.pi / 2) (ev : ∀ s, φ (-s) = φ s) (pe : ∀ s, φ (s + Real.pi) = φ s)
    (an : ∀ s t, 0 ≤ s → s ≤ t → t ≤ Real.pi / 2 → φ t ≤ φ s)
    (sec : ∀ z u, 0 ≤ z → z ≤ 1 → (z, u) ∈ P → κ + φ u ≤ z ∧ κ + φ (u - Real.pi / 2) ≤ z ∧ z ≤ κ + φ (u - θ)) :
    Real.pi * dir.real A ≤ Ps φ θ := by
  have hπ := Real.pi_pos
  -- `φ` depends on the distance only
  have ab : ∀ s t, |s| ≤ |t| → |t| ≤ Real.pi / 2 → φ t ≤ φ s := fun s t h1 h2 => by
    have e : ∀ s, φ |s| = φ s := fun s => by rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; exact ev s
    rw [← e s, ← e t]; exact an _ _ (abs_nonneg s) h1 h2
  let D : ℝ → ℝ := fun u => max (φ (u - θ) - max (φ u) (φ (u - Real.pi / 2))) 0
  have cD : Continuous D := by fun_prop
  have H := polar h mA mP per char
  have le : ENNReal.ofReal Real.pi * dir A ≤ ENNReal.ofReal (∫ u in (0:ℝ)..Real.pi, D u) := by
    rw [H, intervalIntegral.integral_of_le hπ.le, ofReal_integral_eq_lintegral_ofReal cD.integrableOn_Ioc (.of_forall fun u => le_max_right _ _)]
    refine lintegral_mono fun u => ?_
    refine (measure_mono (t := Icc (κ + max (φ u) (φ (u - Real.pi / 2))) (κ + φ (u - θ))) fun z hz => ?_).trans ?_
    · obtain ⟨h1, h2, h3⟩ := sec z u hz.1.1 hz.1.2 hz.2
      refine ⟨?_, h3⟩
      rcases max_choice (φ u) (φ (u - Real.pi / 2)) with e | e <;> rw [e] <;> assumption
    · rw [Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ?_
      have := le_max_left (φ (u - θ) - max (φ u) (φ (u - Real.pi / 2))) 0
      simp only [D]; linarith
  have I0 : 0 ≤ ∫ u in (0:ℝ)..Real.pi, D u := intervalIntegral.integral_nonneg hπ.le fun u _ => le_max_right _ _
  have le' := ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal I0] at le'
  refine le'.trans ?_
  have i := fun x y => cD.intervalIntegrable (μ := volume) x y
  have ip := fun (t x y : ℝ) => (show Continuous fun u => φ (u - t) by fun_prop).intervalIntegrable (μ := volume) x y
  have ip0 := fun (x y : ℝ) => c.intervalIntegrable (μ := volume) x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 (θ / 2)) (i (θ / 2) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (i (θ / 2) (Real.pi / 4)) (i (Real.pi / 4) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (i (Real.pi / 4) (θ / 2 + Real.pi / 4)) (i (θ / 2 + Real.pi / 4) Real.pi)]
  have z : ∀ u, φ (u - θ) ≤ max (φ u) (φ (u - Real.pi / 2)) → D u ≤ 0 := fun u hu => max_le (by linarith) le_rfl
  have a1 : ∫ u in (0:ℝ)..(θ / 2), D u ≤ ∫ u in (0:ℝ)..(θ / 2), (0:ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (i _ _) (by simp) fun u hu => z u (le_max_of_le_left (ab _ _ (by
      rw [abs_of_nonneg hu.1, abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]) (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])))
  have a2 : ∫ u in (θ / 2)..(Real.pi / 4), D u ≤ ∫ u in (θ / 2)..(Real.pi / 4), (φ (u - θ) - φ u) :=
    intervalIntegral.integral_mono_on (by linarith) (i _ _) ((ip θ _ _).sub (ip0 _ _)) fun u hu => max_le (by linarith [le_max_left (φ u) (φ (u - Real.pi / 2))])
      (sub_nonneg.2 (ab _ _ (by rw [abs_of_nonneg (by linarith [hu.1] : (0:ℝ) ≤ u), abs_le]; constructor <;> linarith [hu.1])
        (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])))
  have a3 : ∫ u in (Real.pi / 4)..(θ / 2 + Real.pi / 4), D u ≤ ∫ u in (Real.pi / 4)..(θ / 2 + Real.pi / 4), (φ (u - θ) - φ (u - Real.pi / 2)) :=
    intervalIntegral.integral_mono_on (by linarith) (i _ _) ((ip θ _ _).sub (ip _ _ _)) fun u hu =>
      max_le (by linarith [le_max_right (φ u) (φ (u - Real.pi / 2))])
      (sub_nonneg.2 (ab _ _ (by rw [abs_of_nonpos (by linarith [hu.2] : u - Real.pi / 2 ≤ 0), abs_le]; constructor <;> linarith [hu.2])
        (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])))
  have a4 : ∫ u in (θ / 2 + Real.pi / 4)..Real.pi, D u ≤ ∫ u in (θ / 2 + Real.pi / 4)..Real.pi, (0:ℝ) := by
    refine intervalIntegral.integral_mono_on (by linarith) (i _ _) (by simp) fun u hu => z u ?_
    rcases le_total (u - θ) (Real.pi / 2) with h1 | h1
    · refine le_max_of_le_right (ab _ _ ?_ (by rw [abs_le]; constructor <;> linarith [hu.1]))
      rw [abs_of_nonneg (by linarith [hu.1] : 0 ≤ u - θ), abs_le]; constructor <;> linarith [hu.1]
    · refine le_max_of_le_left ?_
      have e : ∀ s, φ s = φ (Real.pi - s) := fun s => by rw [← ev s, ← pe (-s)]; congr 1; ring
      rw [e (u - θ), e u]
      exact an _ _ (by linarith [hu.2]) (by linarith) (by linarith)
  simp only [intervalIntegral.integral_zero] at a1 a4
  rw [intervalIntegral.integral_sub (ip θ _ _) (ip0 _ _), pr_sub c, intervalIntegral.integral_comp_sub_right (fun u => φ u), pr_sub c] at a2
  rw [intervalIntegral.integral_sub (ip θ _ _) (ip _ _ _), intervalIntegral.integral_comp_sub_right (fun u => φ u), pr_sub c,
    intervalIntegral.integral_comp_sub_right (fun u => φ u), pr_sub c] at a3
  have n1 := pr_neg ev (θ / 2)
  have n2 := pr_neg ev (Real.pi / 4 - θ / 2)
  have n3 := pr_neg ev (Real.pi / 4)
  rw [show θ / 2 - θ = -(θ / 2) by ring, n1] at a2
  rw [show θ / 2 + Real.pi / 4 - θ = Real.pi / 4 - θ / 2 by ring, show θ / 2 + Real.pi / 4 - Real.pi / 2 = -(Real.pi / 4 - θ / 2) by ring,
    show Real.pi / 4 - Real.pi / 2 = -(Real.pi / 4) by ring, n2, n3] at a3
  unfold Ps; linarith
end

/-- The set of `JJ`: the height at the azimuth `u` is between `H u` and `|w (u ± θ)|`, and `|cos u| > |sin u|`. -/
theorem petal {a b c' : E} (h : Frame a b c') {A : Set E} (mA : MeasurableSet A) {P : Set (ℝ × ℝ)} (mP : MeasurableSet P)
    (per : ∀ z u, (z, u + Real.pi) ∈ P ↔ (z, u) ∈ P) (char : ∀ p ≠ 0, ∀ α, Az a b c' p α → (p ∈ A ↔ (ht a p, α) ∈ P))
    {θ : ℝ} {w H : ℝ → ℝ} (cw : Continuous w) (cH : Continuous H) (ew : ∀ s, |w (Real.pi - s)| = |w s|) (eH : ∀ s, H (Real.pi - s) = H s)
    (sec : ∀ z u, 0 ≤ z → z ≤ 1 → (z, u) ∈ P → Real.sin u ^ 2 < Real.cos u ^ 2 ∧ H u ≤ z ∧ z ≤ |w (u + θ)| ∧ z ≤ |w (u - θ)|) :
    Real.pi * dir.real A ≤ 2 * ∫ u in (0:ℝ)..(Real.pi / 4), max (|w (u + θ)| - H u) 0 := by
  have hπ := Real.pi_pos
  let D : ℝ → ℝ := fun u => max (|w (u + θ)| - H u) 0
  have cD : Continuous D := by fun_prop
  have D0 : ∀ u, 0 ≤ D u := fun u => le_max_right _ _
  have G := polar h mA mP per char
  set V : ℝ → ℝ≥0∞ := fun u => volume {z | z ∈ Icc 0 1 ∧ (z, u) ∈ P} with hV
  have split : Ioc 0 Real.pi = Ioc 0 (Real.pi / 4) ∪ (Ioo (Real.pi / 4) (3 * Real.pi / 4) ∪ Icc (3 * Real.pi / 4) Real.pi) := by
    ext u; simp only [mem_union, mem_Ioc, mem_Ioo, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : u ≤ Real.pi / 4
      · exact Or.inl ⟨h1, h3⟩
      · by_cases h4 : 3 * Real.pi / 4 ≤ u
        · exact Or.inr (Or.inr ⟨h4, h2⟩)
        · exact Or.inr (Or.inl ⟨not_le.1 h3, not_le.1 h4⟩)
    · rintro (h | h | h) <;> constructor <;> linarith [h.1, h.2]
  have e1 : ∫⁻ u in Ioc 0 (Real.pi / 4), V u ≤ ENNReal.ofReal (∫ u in (0:ℝ)..(Real.pi / 4), D u) := by
    rw [intervalIntegral.integral_of_le (by linarith), ofReal_integral_eq_lintegral_ofReal cD.integrableOn_Ioc (.of_forall D0)]
    refine lintegral_mono fun u => ?_
    refine (measure_mono (t := Icc (H u) |w (u + θ)|) fun z hz => ?_).trans ?_
    · obtain ⟨-, h1, h2, -⟩ := sec z u hz.1.1 hz.1.2 hz.2; exact ⟨h1, h2⟩
    · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have e2 : ∫⁻ u in Ioo (Real.pi / 4) (3 * Real.pi / 4), V u ≤ 0 := by
    refine (setLIntegral_mono measurable_zero fun u hu => ?_).trans (by simp)
    have : {z | z ∈ Icc 0 1 ∧ (z, u) ∈ P} = ∅ := by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hz, hP⟩
      have := (sec z u hz.1 hz.2 hP).1
      have c2 := Real.cos_two_mul' u
      have : Real.cos (2 * u) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hu.1]) (by linarith [hu.2])
      linarith
    simp only [hV, this, measure_empty]; exact le_rfl
  have e3 : ∫⁻ u in Icc (3 * Real.pi / 4) Real.pi, V u ≤ ENNReal.ofReal (∫ u in (0:ℝ)..(Real.pi / 4), D u) := by
    have r : ∫ u in (0:ℝ)..(Real.pi / 4), D u = ∫ u in (3 * Real.pi / 4)..Real.pi, D (Real.pi - u) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u => D u)]; congr 1 <;> ring
    have cD' : Continuous fun u => D (Real.pi - u) := by fun_prop
    rw [r, intervalIntegral.integral_of_le (by linarith), ofReal_integral_eq_lintegral_ofReal cD'.integrableOn_Ioc (.of_forall fun u => D0 _),
      ← setLIntegral_congr (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    refine lintegral_mono fun u => ?_
    refine (measure_mono (t := Icc (H u) |w (u - θ)|) fun z hz => ?_).trans ?_
    · obtain ⟨-, h1, -, h2⟩ := sec z u hz.1.1 hz.1.2 hz.2; exact ⟨h1, h2⟩
    · rw [Real.volume_Icc]; refine ENNReal.ofReal_le_ofReal ?_
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [eH, show Real.pi - u + θ = Real.pi - (u - θ) by ring, ew]
  have I0 : 0 ≤ ∫ u in (0:ℝ)..(Real.pi / 4), D u := intervalIntegral.integral_nonneg (by linarith) fun u _ => D0 u
  have le : ENNReal.ofReal Real.pi * dir A ≤ ENNReal.ofReal (2 * ∫ u in (0:ℝ)..(Real.pi / 4), D u) := by
    rw [G, split]
    refine (lintegral_union_le _ _ _).trans ?_
    refine (add_le_add e1 ((lintegral_union_le _ _ _).trans (add_le_add e2 e3))).trans ?_
    rw [zero_add, ← ENNReal.ofReal_add I0 I0, two_mul]
  have le' := ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal (by positivity)] at le'

end SavingsProof
