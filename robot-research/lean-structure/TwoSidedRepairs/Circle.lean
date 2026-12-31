import NineRequired.Arc

/-!
# Intervals and arcs on the circle of length 1

`pt c η s` is the point at signed distance `η s` from `c`, where `η = 1` or `η = -1`.  The lemmas of 056ae section 3 about lengths, for
plain numbers: `α`, `α'` are the half widths of the arcs of a pair, so its two gaps are the points `pt c η s` with `α < s < 1/2 - α'`,
and `δ` is the distance between the centres of a contact.
-/

open MeasureTheory Metric Set

namespace TwoSidedRepairs

noncomputable def pt (c : UnitAddCircle) (η s : ℝ) : UnitAddCircle := c + ((η * s : ℝ) : UnitAddCircle)

theorem nrm {r : ℝ} (h : |r| ≤ 1 / 2) : ‖(r : UnitAddCircle)‖ = |r| :=
  (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by rwa [abs_one])

theorem coe_one : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)

theorem nrm' {r : ℝ} (h : 1 / 2 ≤ |r|) (h' : |r| ≤ 1) : ‖(r : UnitAddCircle)‖ = 1 - |r| := by
  rcases abs_cases r with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at h h' ⊢
  · have : (r : UnitAddCircle) = ((r - 1 : ℝ) : UnitAddCircle) := by rw [AddCircle.coe_sub, coe_one, sub_zero]
    rw [this, nrm (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos (by linarith)]; ring
  · have : (r : UnitAddCircle) = ((r + 1 : ℝ) : UnitAddCircle) := by rw [AddCircle.coe_add, coe_one, add_zero]
    rw [this, nrm (by rw [abs_le]; constructor <;> linarith), abs_of_nonneg (by linarith)]; ring

theorem abs_sign {η : ℝ} (hη : η = 1 ∨ η = -1) (s : ℝ) : |η * s| = |s| := by
  rcases hη with rfl | rfl <;> simp

theorem pt_sub (c : UnitAddCircle) (η s t : ℝ) : pt c η s - pt c η t = ((η * (s - t) : ℝ) : UnitAddCircle) := by
  unfold pt; rw [mul_sub, AddCircle.coe_sub]; abel

theorem pt_neg (c : UnitAddCircle) (η s : ℝ) : pt c η (-s) = pt c (-η) s := by unfold pt; congr 2; ring

/-- A point is `pt c η r` with `|r| ≤ 1/2`. -/
theorem exists_pt {η : ℝ} (hη : η = 1 ∨ η = -1) (c y : UnitAddCircle) : ∃ r, |r| ≤ 1 / 2 ∧ y = pt c η r ∧ ‖y - c‖ = |r| := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, (d : UnitAddCircle) = y - c := QuotientAddGroup.mk_surjective _
  have e0 : ((round d : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round d, by simp⟩
  have e1 : ((d - round d : ℝ) : UnitAddCircle) = y - c := by rw [AddCircle.coe_sub, e0, sub_zero, hd]
  have h2 : η * (η * (d - round d)) = d - round d := by rcases hη with rfl | rfl <;> ring
  refine ⟨η * (d - round d), ?_, ?_, ?_⟩
  · rw [abs_sign hη]; exact abs_sub_round d
  · unfold pt; rw [h2, e1]; abel
  · rw [abs_sign hη, ← e1, nrm (abs_sub_round d)]

theorem pt_norm {η : ℝ} (hη : η = 1 ∨ η = -1) (c : UnitAddCircle) {s : ℝ} (h : |s| ≤ 1 / 2) : ‖pt c η s - c‖ = |s| := by
  unfold pt; rw [add_sub_cancel_left, nrm (by rwa [abs_sign hη]), abs_sign hη]

theorem vol_ball (c : UnitAddCircle) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) : volume.real (closedBall c r) = 2 * r := NineRequired.real_ball c h0 h1

theorem vol_point (c : UnitAddCircle) : volume ({c} : Set UnitAddCircle) = 0 := by
  have := vol_ball c le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [closedBall_zero, mul_zero, measureReal_def, ENNReal.toReal_eq_zero_iff] at this
  exact this.resolve_right (measure_ne_top _ _)

instance : NullSingletonClass (volume : Measure UnitAddCircle) := ⟨vol_point⟩

theorem vol_univ : volume.real (univ : Set UnitAddCircle) = 1 := by
  rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal zero_le_one]

theorem vol_mono {X Y : Set UnitAddCircle} (h : X ⊆ Y) : volume.real X ≤ volume.real Y := measureReal_mono h (measure_ne_top _ _)

theorem vol_union (X Y : Set UnitAddCircle) : volume.real (X ∪ Y) ≤ volume.real X + volume.real Y := measureReal_union_le _ _

/-- A finite set does not matter. -/
theorem vol_fin {X Y Z : Set UnitAddCircle} (hZ : Z.Finite) (h : X ⊆ Y ∪ Z) : volume.real X ≤ volume.real Y := by
  refine (vol_mono h).trans ((vol_union _ _).trans ?_)
  rw [measureReal_def (s := Z), hZ.measure_zero]; simp

/-- Upper bound for the length. -/
theorem vol_le {η : ℝ} (hη : η = 1 ∨ η = -1) {c : UnitAddCircle} {X : Set UnitAddCircle} {l r : ℝ} (h : X ⊆ pt c η '' Icc l r) :
    volume.real X ≤ max 0 (r - l) := by
  rcases lt_or_ge r l with hlr | hlr
  · rw [Icc_eq_empty (not_le.2 hlr), image_empty] at h
    rw [subset_empty_iff.1 h, measureReal_empty]; exact le_max_left _ _
  refine le_trans ?_ (le_max_right _ _)
  rcases le_or_gt 1 (r - l) with h1 | h1
  · exact (vol_mono (subset_univ X)).trans (by rw [vol_univ]; exact h1)
  have : X ⊆ closedBall (pt c η ((l + r) / 2)) ((r - l) / 2) := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := h hy
    have : |s - (l + r) / 2| ≤ (r - l) / 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    rw [mem_closedBall, dist_eq_norm, pt_sub, nrm (by rw [abs_sign hη]; linarith), abs_sign hη]
    exact this
  refine (vol_mono this).trans (le_of_eq ?_)
  rw [vol_ball _ (by linarith) (by linarith)]; ring

/-- Lower bound for the length. -/
theorem le_vol {η : ℝ} (hη : η = 1 ∨ η = -1) {c : UnitAddCircle} {X : Set UnitAddCircle} {l r : ℝ} (h1 : r - l ≤ 1)
    (h : pt c η '' Ioo l r ⊆ X) : r - l ≤ volume.real X := by
  rcases lt_or_ge r l with hlr | hlr
  · exact (by linarith : r - l ≤ 0).trans measureReal_nonneg
  have : closedBall (pt c η ((l + r) / 2)) ((r - l) / 2) ⊆ X ∪ {pt c η l, pt c η r} := by
    intro y hy
    obtain ⟨s, hs, rfl, e⟩ := exists_pt hη (pt c η ((l + r) / 2)) y
    rw [mem_closedBall, dist_eq_norm, e, abs_le] at hy
    have e2 : pt (pt c η ((l + r) / 2)) η s = pt c η ((l + r) / 2 + s) := by
      unfold pt; rw [mul_add, AddCircle.coe_add]; abel
    rw [e2]
    rcases hy.1.eq_or_lt with h2 | h2
    · right; left; congr 1; linarith
    rcases hy.2.eq_or_lt with h3 | h3
    · right; right; rw [mem_singleton_iff]; congr 1; linarith
    · left; exact h ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  have := vol_fin (Set.toFinite _) this
  rw [vol_ball _ (by linarith) (by linarith)] at this
  linarith

/-- **One added point set**: the part of the free gap `c + η s`, `α < s < 1/2 - α'`, in the arc with half width `β` whose centre lies at
distance `δ` on the other side.  The way round the back is too long (`cross`). -/
theorem free_arc {η : ℝ} (hη : η = 1 ∨ η = -1) {c d : UnitAddCircle} {α α' β δ : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α') (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hd : d = pt c η (-δ)) (cross : β - α' ≤ 1 / 2 - δ) :
    volume.real (pt c η '' Ioo α (1 / 2 - α') ∩ closedBall d β) ≤ max 0 (β - δ - α) := by
  refine vol_le hη (c := c) ?_
  rintro y ⟨⟨s, hs, rfl⟩, h⟩
  refine ⟨s, ⟨hs.1.le, ?_⟩, rfl⟩
  rw [hd, mem_closedBall, dist_eq_norm, pt_sub, sub_neg_eq_add] at h
  have h0 : |s + δ| = s + δ := abs_of_nonneg (by linarith [hs.1])
  rcases le_or_gt (s + δ) (1 / 2) with h1 | h1
  · rw [nrm (by rw [abs_sign hη, h0]; exact h1), abs_sign hη, h0] at h; linarith
  · rw [nrm' (by rw [abs_sign hη, h0]; exact h1.le) (by rw [abs_sign hη, h0]; linarith [hs.2]), abs_sign hη, h0] at h
    linarith [hs.2]

/-- **Two added point sets.**  The free gaps of the two ends of a contact meet in at most as much as the blocked gaps do, up to
`(α - α' + β - β')` if that is positive. -/
theorem free_free {η : ℝ} (hη : η = 1 ∨ η = -1) {c d : UnitAddCircle} {α α' β β' δ : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α') (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hδ : 1 / 4 ≤ δ) (hδ' : δ ≤ 1 / 2) (hd : d = pt c η (-δ)) :
    volume.real (pt c η '' Ioo α (1 / 2 - α') ∩ pt d (-η) '' Ioo β (1 / 2 - β')) ≤
      volume.real (pt c (-η) '' Ioo α (1 / 2 - α') ∩ pt d η '' Ioo β (1 / 2 - β')) + max 0 (α - α' + β - β') := by
  have hη' : -η = 1 ∨ -η = -1 := by rcases hη with rfl | rfl <;> simp
  have up : volume.real (pt c η '' Ioo α (1 / 2 - α') ∩ pt d (-η) '' Ioo β (1 / 2 - β')) ≤
      max 0 (min (1 / 2 - α') (1 - δ - β) - max α (1 / 2 - δ + β')) := by
    refine vol_le hη (c := c) ?_
    rintro y ⟨⟨s, hs, rfl⟩, t, ht, h⟩
    refine ⟨s, ?_, rfl⟩
    have e : ((η * (s + δ + t) : ℝ) : UnitAddCircle) = 0 := by
      have h' : pt c η s - pt d (-η) t = 0 := by rw [h, sub_self]
      rw [hd, ← pt_neg] at h'
      have : pt (pt c η (-δ)) η (-t) = pt c η (-δ - t) := by unfold pt; rw [mul_sub, AddCircle.coe_sub, mul_neg η t, AddCircle.coe_neg]; abel
      rw [this, pt_sub] at h'
      rw [← h']; congr 2; ring
    have key : s + δ + t = 1 := by
      have e2 : |s + δ + t| = s + δ + t := abs_of_nonneg (by linarith [hs.1, ht.1])
      rcases le_or_gt (s + δ + t) (1 / 2) with h1 | h1
      · rw [← norm_eq_zero, nrm (by rw [abs_sign hη, e2]; exact h1), abs_sign hη, e2] at e; linarith [hs.1, ht.1]
      · rcases le_or_gt (s + δ + t) 1 with h2 | h2
        · rw [← norm_eq_zero, nrm' (by rw [abs_sign hη, e2]; exact h1.le) (by rw [abs_sign hη, e2]; exact h2), abs_sign hη, e2] at e; linarith
        · exfalso
          have e3 : ((η * (s + δ + t - 1) : ℝ) : UnitAddCircle) = 0 := by
            rw [mul_sub, AddCircle.coe_sub, e, zero_sub, neg_eq_zero]
            rcases hη with rfl | rfl
            · rw [mul_one, coe_one]
            · rw [neg_one_mul, AddCircle.coe_neg, coe_one, neg_zero]
          have e4 : |s + δ + t - 1| = s + δ + t - 1 := abs_of_pos (by linarith)
          rw [← norm_eq_zero, nrm (by rw [abs_sign hη, e4]; linarith [hs.2, ht.2]), abs_sign hη, e4] at e3; linarith
    exact ⟨max_le hs.1.le (by linarith [ht.2]), le_min hs.2.le (by linarith [ht.1])⟩
  have dn : min (1 / 2 - α') (δ - β) - max α (δ - 1 / 2 + β') ≤
      volume.real (pt c (-η) '' Ioo α (1 / 2 - α') ∩ pt d η '' Ioo β (1 / 2 - β')) := by
    refine le_vol hη' (c := c) ?_ ?_
    · linarith [min_le_left (1 / 2 - α') (δ - β), le_max_left α (δ - 1 / 2 + β')]
    rintro y ⟨s, hs, rfl⟩
    rw [mem_Ioo, max_lt_iff, lt_min_iff] at hs
    refine ⟨⟨s, ⟨hs.1.1, hs.2.1⟩, rfl⟩, δ - s, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hd]; unfold pt
    rw [show η * (δ - s) = -(η * -δ) + -η * s by ring, AddCircle.coe_add, AddCircle.coe_neg]; abel
  have nn : 0 ≤ volume.real (pt c (-η) '' Ioo α (1 / 2 - α') ∩ pt d η '' Ioo β (1 / 2 - β')) := measureReal_nonneg
  refine up.trans ?_
  generalize volume.real (pt c (-η) '' Ioo α (1 / 2 - α') ∩ pt d η '' Ioo β (1 / 2 - β')) = v at *
  have m0 := le_max_left (0 : ℝ) (α - α' + β - β')
  have m1 := le_max_right (0 : ℝ) (α - α' + β - β')
  refine max_le (by linarith) ?_
  rcases min_choice (1 / 2 - α') (1 - δ - β) with h1 | h1 <;> rcases max_choice α (1 / 2 - δ + β') with h2 | h2 <;>
    rcases min_choice (1 / 2 - α') (δ - β) with h3 | h3 <;> rcases max_choice α (δ - 1 / 2 + β') with h4 | h4 <;>
    rw [h3, h4] at dn <;> rw [h1, h2] <;>
    linarith [min_le_left (1 / 2 - α') (1 - δ - β), min_le_right (1 / 2 - α') (1 - δ - β), le_max_left α (1 / 2 - δ + β'),
      le_max_right α (1 / 2 - δ + β')]

end TwoSidedRepairs
