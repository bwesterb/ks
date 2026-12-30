import SevenCaps.Transport

/-!
# Intervals on a line and on a circle

A circle of circumference `p` is `AddCircle p`.  A `Chart` unwraps it to `(0, p]`, from any point and in either direction.
`isPiece_interval`: an old interval `[a, b]` and a new one `[c, e]`, a linear map of `[s, s']` onto `[m, m']`, and the unused ends
of `[a, b]` give a piece for the transport lemma.
-/

open MeasureTheory Metric Set

namespace SevenCaps

/-- A linear map of `[s, s']` onto `[m, m']` that moves no point by more than `δ` and spreads by at least `1 / lam`. -/
theorem volume_move {s s' m m' δ lam : ℝ} (hs : s ≤ s') (hlam : 0 ≤ lam)
    (h1 : s < s' → |s - m| ≤ δ) (h2 : s < s' → |s' - m'| ≤ δ) (h3 : s < s' → s' - s ≤ lam * (m' - m))
    {A B : Set ℝ} (hB : ∀ x ∈ A, ∀ y, |x - y| ≤ δ → y ∈ B) :
    volume.real (A ∩ Icc s s') ≤ lam * volume.real (B ∩ Ioo m m') := by
  rcases hs.eq_or_lt with rfl | hlt
  · have : volume.real (A ∩ Icc s s) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine (measureReal_mono inter_subset_right (by simp)).trans ?_
      simp [measureReal_def]
    rw [this]; positivity
  replace h1 := abs_le.1 (h1 hlt)
  replace h2 := abs_le.1 (h2 hlt)
  replace h3 := h3 hlt
  have hm : 0 < m' - m := by
    by_contra hcon
    nlinarith
  have hk : 0 < (m' - m) / (s' - s) := div_pos hm (by linarith)
  set k := (m' - m) / (s' - s) with hkdef
  have hks : k * (s' - s) = m' - m := by rw [hkdef]; field_simp [(sub_pos.2 hlt).ne']
  have hsub : A ∩ Ioo s s' ⊆ (fun x => x + (m - k * s)) ∘ (fun x => k * x) ⁻¹' (B ∩ Ioo m m') := by
    rintro x ⟨hxA, hx1, hx2⟩
    have e : k * x + (m - k * s) = m + k * (x - s) := by ring
    have hx3 : 0 < k * (x - s) := mul_pos hk (by linarith)
    have hx4 : k * (x - s) < m' - m := by rw [← hks]; exact mul_lt_mul_of_pos_left (by linarith) hk
    refine ⟨hB x hxA _ ?_, ?_, ?_⟩
    · simp only [Function.comp]
      rw [e, abs_le]
      have hd : 0 < s' - s := by linarith
      have key : (x - (m + k * (x - s))) * (s' - s) = (s - m) * (s' - x) + (s' - m') * (x - s) := by
        have : k * (x - s) * (s' - s) = (m' - m) * (x - s) := by rw [← hks]; ring
        nlinarith
      constructor
      · have : -δ * (s' - s) ≤ (x - (m + k * (x - s))) * (s' - s) := by
          rw [key]; nlinarith [mul_le_mul_of_nonneg_right h1.1 (show 0 ≤ s' - x by linarith),
            mul_le_mul_of_nonneg_right h2.1 (show 0 ≤ x - s by linarith)]
        exact le_of_mul_le_mul_right this hd
      · have : (x - (m + k * (x - s))) * (s' - s) ≤ δ * (s' - s) := by
          rw [key]; nlinarith [mul_le_mul_of_nonneg_right h1.2 (show 0 ≤ s' - x by linarith),
            mul_le_mul_of_nonneg_right h2.2 (show 0 ≤ x - s by linarith)]
        exact le_of_mul_le_mul_right this hd
    · simp only [Function.comp]; rw [e]; linarith
    · simp only [Function.comp]; rw [e]; linarith
  have hfin : volume (B ∩ Ioo m m') ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt (by simp)).ne
  have hv : volume ((fun x => x + (m - k * s)) ∘ (fun x => k * x) ⁻¹' (B ∩ Ioo m m')) =
      ENNReal.ofReal k⁻¹ * volume (B ∩ Ioo m m') := by
    rw [preimage_comp, Real.volume_preimage_mul_left hk.ne', measure_preimage_add_right,
      abs_of_pos (inv_pos.2 hk)]
  have h4 : volume.real (A ∩ Icc s s') = volume.real (A ∩ Ioo s s') := by
    refine measureReal_congr ?_
    exact Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ A) Ioo_ae_eq_Icc.symm
  rw [h4]
  have h5 : volume.real (A ∩ Ioo s s') ≤ k⁻¹ * volume.real (B ∩ Ioo m m') := by
    have := measureReal_mono hsub (by rw [hv]; exact ENNReal.mul_ne_top (by simp) hfin)
    rw [measureReal_def, measureReal_def, hv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_pos.2 hk).le] at this
    exact this
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  rw [hkdef, inv_div, div_le_iff₀ hm]
  exact h3

variable {p : ℝ} [hp : Fact (0 < p)]

/-- `u` unwinds the line onto the circle, `loc` goes back to `(0, p]`. -/
structure Chart (p : ℝ) [hp : Fact (0 < p)] (u : ℝ → AddCircle p) (loc : AddCircle p → ℝ) : Prop where
  meas : Measurable u
  measLoc : Measurable loc
  mem : ∀ x, loc x ∈ Ioc 0 p
  left : ∀ x, u (loc x) = x
  right : ∀ r ∈ Ioc 0 p, loc (u r) = r
  vol : ∀ A, MeasurableSet A → volume A = volume (u ⁻¹' A ∩ Ioc 0 p)
  dist_le : ∀ r r', dist (u r) (u r') ≤ |r - r'|
  lift : ∀ r y d, dist (u r) y ≤ d → ∃ r', u r' = y ∧ |r - r'| ≤ d
  period : ∀ r, u (r + p) = u r

theorem coe_volume {A : Set (AddCircle p)} (hA : MeasurableSet A) :
    volume A = volume ((fun r : ℝ => (r : AddCircle p)) ⁻¹' A ∩ Ioc 0 p) := by
  have h := AddCircle.measurePreserving_mk p 0
  rw [zero_add] at h
  rw [← h.measure_preimage hA.nullMeasurableSet,
    Measure.restrict_apply (h.measurable hA)]

/-- Every point is the start of a chart, in the positive direction. -/
theorem chart_pos (z : AddCircle p) :
    Chart p (fun r => z + (r : AddCircle p)) fun x => ((AddCircle.equivIoc p 0 (x - z) : Ioc (0 : ℝ) (0 + p)) : ℝ) where
  meas := (measurable_const_add z).comp (AddCircle.measurable_mk')
  measLoc := measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc p 0).measurable.comp (measurable_sub_const z))
  mem x := by
    have := (AddCircle.equivIoc p 0 (x - z)).2
    exact ⟨this.1, by simpa using this.2⟩
  left x := by
    have : (((AddCircle.equivIoc p 0 (x - z) : Ioc (0 : ℝ) (0 + p)) : ℝ) : AddCircle p) = x - z :=
      (AddCircle.equivIoc p 0).symm_apply_apply (x - z)
    simp only [this]; abel
  right r hr := by
    have : (z + (r : AddCircle p)) - z = r := by abel
    simp only [this]
    have hr' : r ∈ Ioc (0 : ℝ) (0 + p) := by rwa [zero_add]
    exact congrArg Subtype.val ((AddCircle.equivIoc p 0).apply_symm_apply ⟨r, hr'⟩)
  vol A hA := by
    rw [← measure_preimage_add volume z A, coe_volume (measurable_const_add z hA)]
    rfl
  dist_le r r' := by
    rw [dist_add_left, dist_eq_norm, ← AddCircle.coe_sub]
    rw [AddCircle.norm_eq]
    have := round_le (p⁻¹ * (r - r')) 0
    have hp0 := hp.out
    have e : ∀ z : ℤ, |r - r' - z * p| = |p⁻¹ * (r - r') - z| * p := fun z => by
      have : r - r' - z * p = (p⁻¹ * (r - r') - z) * p := by field_simp
      rw [this, abs_mul, abs_of_pos hp0]
    rw [e]
    have e0 := e 0
    simp only [Int.cast_zero, zero_mul, sub_zero] at e0 this
    rw [e0]; exact mul_le_mul_of_nonneg_right this hp0.le
  lift r y d h := by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (y - (z + (r : AddCircle p)))
    rw [dist_comm, dist_eq_norm, ← ht] at h
    have h2 : ‖((t : ℝ) : AddCircle p)‖ ≤ d := h
    rw [AddCircle.norm_eq] at h2
    refine ⟨r + (t - round (p⁻¹ * t) * p), ?_, ?_⟩
    · have e : ((round (p⁻¹ * t) * p : ℝ) : AddCircle p) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨round (p⁻¹ * t), by simp⟩
      have ht' : ((t : ℝ) : AddCircle p) = y - (z + (r : AddCircle p)) := ht
      rw [AddCircle.coe_add, AddCircle.coe_sub, e, ht']
      abel
    · rw [abs_sub_comm]; simpa using h2
  period r := by simp

/-- The same in the negative direction. -/
theorem chart_neg (z : AddCircle p) :
    Chart p (fun r => z - (r : AddCircle p)) fun x => ((AddCircle.equivIoc p 0 (z - x) : Ioc (0 : ℝ) (0 + p)) : ℝ) := by
  have h := chart_pos (p := p) (-z)
  have e1 : ∀ r : ℝ, z - (r : AddCircle p) = -(-z + (r : AddCircle p)) := fun r => by abel
  have e2 : ∀ x : AddCircle p, z - x = -x - -z := fun x => by abel
  constructor
  · simp only [e1]; exact h.meas.neg
  · simp only [e2]; exact h.measLoc.comp measurable_neg
  · intro x; simp only [e2]; exact h.mem _
  · intro x; simp only [e1, e2, h.left, neg_neg]
  · intro r hr; simp only [e1, e2, neg_neg]; exact h.right r hr
  · intro A hA
    rw [← Measure.measure_preimage_neg volume A, h.vol _ (measurable_neg hA)]
    simp only [e1]; rfl
  · intro r r'; simp only [e1, dist_neg_neg]; exact h.dist_le r r'
  · intro r y d hd
    simp only [e1] at hd ⊢
    obtain ⟨r', h1, h2⟩ := h.lift r (-y) d (by rwa [← dist_neg_neg, neg_neg])
    exact ⟨r', by rw [h1, neg_neg], h2⟩
  · intro r; simp

namespace Chart

variable {u : ℝ → AddCircle p} {loc : AddCircle p → ℝ} (h : Chart p u loc)
include h

theorem real_volume {A : Set (AddCircle p)} (hA : MeasurableSet A) :
    volume.real A = volume.real (u ⁻¹' A ∩ Ioc 0 p) := by
  rw [measureReal_def, measureReal_def, h.vol A hA]

theorem preimage_loc (X : Set ℝ) : u ⁻¹' (loc ⁻¹' X) ∩ Ioc 0 p = X ∩ Ioc 0 p := by
  ext r
  simp only [mem_inter_iff, mem_preimage]
  exact ⟨fun hr => ⟨by rw [← h.right r hr.2]; exact hr.1, hr.2⟩,
    fun hr => ⟨by rw [h.right r hr.2]; exact hr.1, hr.2⟩⟩

theorem volume_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ p) :
    volume.real (loc ⁻¹' Icc a b) = b - a := by
  rw [h.real_volume (h.measLoc measurableSet_Icc), h.preimage_loc]
  refine le_antisymm ?_ ?_
  · refine (measureReal_mono inter_subset_left (by simp)).trans ?_
    rw [Real.volume_real_Icc_of_le hab]
  · have : Ioc a b ⊆ Icc a b ∩ Ioc 0 p := fun x hx => ⟨⟨hx.1.le, hx.2⟩, ha.trans_lt hx.1, hx.2.trans hb⟩
    have h2 := measureReal_mono (μ := volume) this
      ((measure_mono inter_subset_left).trans_lt (by simp : volume (Icc a b) < ⊤)).ne
    rwa [Real.volume_real_Ioc_of_le hab] at h2

/-- Unused end: the part of the old interval that is kept free, `t = 0` nothing. -/
def freeEnd (loc : AddCircle p → ℝ) (t : ℕ) (a b : ℝ) : Set (AddCircle p) :=
  if t = 0 then ∅ else loc ⁻¹' Icc a b

theorem freeEnd_meas (t : ℕ) (a b : ℝ) : MeasurableSet (freeEnd loc t a b) := by
  unfold freeEnd
  split_ifs
  exacts [.empty, h.measLoc measurableSet_Icc]

/-- The trimmed unused end (half open). -/
def trimEnd (loc : AddCircle p → ℝ) (t : ℕ) (a b : ℝ) : Set (AddCircle p) :=
  if t = 0 then ∅ else loc ⁻¹' Ioc a b

theorem trimEnd_meas (t : ℕ) (a b : ℝ) : MeasurableSet (trimEnd loc t a b) := by
  unfold trimEnd
  split_ifs
  exacts [.empty, h.measLoc measurableSet_Ioc]

theorem volume_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ p) :
    volume.real (loc ⁻¹' Ioc a b) = b - a := by
  rw [h.real_volume (h.measLoc measurableSet_Ioc), h.preimage_loc,
    inter_eq_left.2 (show Ioc a b ⊆ Ioc 0 p from fun x hx => ⟨ha.trans_lt hx.1, hx.2.trans hb⟩), Real.volume_real_Ioc_of_le hab]

/-- **An interval as a piece.**  Old interval `[a, b]`, new one `[c, e]`; `[s, s']` goes onto `[m, m']`; the ends
`[a, m]` and `[m', b]` stay free (if `t`, `t'` are not 0) and are trimmed to `[a + x, m - δ]` and `[m' + δ, b - x']`. -/
theorem isPiece_interval {a b c e s s' m m' x x' δ lam g g' : ℝ} {t t' : ℕ} (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : b ≤ p) 
    (h1 : a ≤ m) (h2 : m ≤ m') (h3 : m' ≤ b) (h4 : c ≤ s) (h5 : s ≤ s') (h6 : s' ≤ e)
    (h7 : s < s' → |s - m| ≤ δ) (h8 : s < s' → |s' - m'| ≤ δ) (h9 : s < s' → s' - s ≤ lam * (m' - m))
    (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (hg : if t = 0 then g = 0 else 0 ≤ g ∧ g = m - δ - (a + x))
    (hg' : if t' = 0 then g' = 0 else 0 ≤ g' ∧ g' = b - x' - (m' + δ)) :
    IsPiece volume δ lam (loc ⁻¹' Icc a b) (loc ⁻¹' Icc c e)
      (freeEnd loc t a m ∪ freeEnd loc t' m' b)
      (trimEnd loc t (a + x) (m - δ) ∪ trimEnd loc t' (m' + δ) (b - x'))
      ((b - a) + ((e - c) - (s' - s) - (g + g')) / lam) where
  measH := h.measLoc measurableSet_Icc
  measN := (h.freeEnd_meas _ _ _).union (h.freeEnd_meas _ _ _)
  measE := (h.trimEnd_meas _ _ _).union (h.trimEnd_meas _ _ _)
  subN := by
    refine union_subset ?_ ?_ <;> unfold freeEnd <;> split_ifs
    · exact empty_subset _
    · exact preimage_mono (Icc_subset_Icc le_rfl (h2.trans h3))
    · exact empty_subset _
    · exact preimage_mono (Icc_subset_Icc (h1.trans h2) le_rfl)
  subE := by
    refine union_subset_union ?_ ?_ <;> unfold freeEnd trimEnd <;> split_ifs
    · exact empty_subset _
    · exact preimage_mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · exact empty_subset _
    · exact preimage_mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  move := by
    refine ⟨(e - c) - (s' - s), ?_, ?_⟩
    · rw [h.volume_Icc ha (by linarith) hb]
      have hE : g + g' ≤ volume.real (trimEnd loc t (a + x) (m - δ) ∪ trimEnd loc t' (m' + δ) (b - x')) := by
        have e1 : volume.real (trimEnd loc t (a + x) (m - δ)) = g := by
          unfold trimEnd
          split_ifs at hg ⊢
          · rw [hg]; simp
          · rw [h.volume_Ioc (by linarith) (by linarith) (by linarith)]; linarith
        have e2 : volume.real (trimEnd loc t' (m' + δ) (b - x')) = g' := by
          unfold trimEnd
          split_ifs at hg' ⊢
          · rw [hg']; simp
          · rw [h.volume_Ioc (by linarith) (by linarith) (by linarith)]; linarith
        rw [measureReal_union ?_ (h.trimEnd_meas _ _ _), e1, e2]
        rw [Set.disjoint_left]
        intro y hy hy'
        unfold trimEnd at hy hy'
        split_ifs at hy hy'
        · exact hy
        · exact hy
        · exact hy'
        · have a1 : loc y ≤ m - δ := hy.2; have a2 : m' + δ < loc y := hy'.1
          linarith
      have : ((e - c) - (s' - s) - volume.real
          (trimEnd loc t (a + x) (m - δ) ∪ trimEnd loc t' (m' + δ) (b - x'))) / lam ≤
          ((e - c) - (s' - s) - (g + g')) / lam := by
        gcongr
      linarith
    · intro A B hA hB hAB
      have mK : MeasurableSet (A ∩ loc ⁻¹' Icc c e) := hA.inter (h.measLoc measurableSet_Icc)
      rw [h.real_volume mK]
      set A' := u ⁻¹' A ∩ Ioc 0 p with hA'
      have hfin : ∀ X : Set ℝ, volume (X ∩ Ioc 0 p) ≠ ⊤ := fun X =>
        ((measure_mono inter_subset_right).trans_lt (by simp : volume (Ioc 0 p) < ⊤)).ne
      have c1 : u ⁻¹' (A ∩ loc ⁻¹' Icc c e) ∩ Ioc 0 p ⊆ (Icc c s ∪ Icc s' e) ∪ (A' ∩ Icc s s') := by
        rintro r ⟨⟨hr1, hr2⟩, hr3⟩
        have hr2' : loc (u r) ∈ Icc c e := hr2
        rw [h.right r hr3] at hr2'
        rcases le_total r s with h' | h'
        · exact Or.inl (Or.inl ⟨hr2'.1, h'⟩)
        rcases le_total r s' with h'' | h''
        · exact Or.inr ⟨⟨hr1, hr3⟩, h', h''⟩
        · exact Or.inl (Or.inr ⟨h'', hr2'.2⟩)
      have c2 : volume.real (u ⁻¹' (A ∩ loc ⁻¹' Icc c e) ∩ Ioc 0 p) ≤
          ((s - c) + (e - s')) + volume.real (A' ∩ Icc s s') := by
        refine (measureReal_mono c1 ?_).trans ((measureReal_union_le _ _).trans ?_)
        · refine measure_union_ne_top (measure_union_ne_top (by simp) (by simp)) ?_
          exact ((measure_mono inter_subset_right).trans_lt (by simp : volume (Icc s s') < ⊤)).ne
        · refine add_le_add_left ((measureReal_union_le _ _).trans ?_) _
          rw [Real.volume_real_Icc_of_le h4, Real.volume_real_Icc_of_le h6]
      have c3 := volume_move (A := A') (B := u ⁻¹' B) h5 hlam.le h7 h8 h9 fun r hr y hy =>
        hAB (u r) hr.1 (by rw [mem_closedBall, dist_comm]; exact (h.dist_le r y).trans hy)
      have c4 : volume.real (u ⁻¹' B ∩ Ioo m m') ≤
          volume.real (B ∩ (loc ⁻¹' Icc a b \ (freeEnd loc t a m ∪ freeEnd loc t' m' b))) := by
        rw [h.real_volume (hB.inter ((h.measLoc measurableSet_Icc).diff
          ((h.freeEnd_meas _ _ _).union (h.freeEnd_meas _ _ _))))]
        refine measureReal_mono ?_ (hfin _)
        rintro r ⟨hr1, hr2, hr3⟩
        have hr : r ∈ Ioc 0 p := ⟨by linarith, by linarith⟩
        refine ⟨⟨hr1, ?_, ?_⟩, hr⟩
        · change loc (u r) ∈ Icc a b
          rw [h.right r hr]; exact ⟨by linarith, by linarith⟩
        · rintro (hf | hf) <;> unfold freeEnd at hf <;> split_ifs at hf
          · exact hf
          · have hf' : loc (u r) ∈ Icc a m := hf
            rw [h.right r hr] at hf'; linarith [hf'.2]
          · exact hf
          · have hf' : loc (u r) ∈ Icc m' b := hf
            rw [h.right r hr] at hf'; linarith [hf'.1]
      have := mul_le_mul_of_nonneg_left c4 hlam.le
      linarith

/-- Points within `δ` of a point with coordinate `r`, `δ ≤ r ≤ p - δ`, have their coordinate within `δ` of `r`; the
coordinate 0 is excluded by `δ < r` or handled by the caller. -/
theorem loc_near {x y : AddCircle p} {δ : ℝ} (hd : dist x y ≤ δ) (h1 : δ < loc x) (h2 : loc x + δ ≤ p) :
    |loc x - loc y| ≤ δ := by
  have h0 : dist (u (loc x)) y ≤ δ := by rwa [h.left]
  obtain ⟨r, hr, hr'⟩ := h.lift _ _ _ h0
  have h3 := abs_le.1 hr'
  have : loc y = r := by rw [← hr]; exact h.right r ⟨by linarith, by linarith⟩
  rwa [this]

end Chart

end SevenCaps
