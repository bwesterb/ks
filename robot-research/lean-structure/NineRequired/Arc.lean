import Mathlib

/-!
# Two arcs of a circle: the bound (1) of 027b

The circle has length 1.  Arcs with half widths `α`, `β` whose centres are `δ` apart meet in length at most
`max 0 (α + β - δ) + max 0 (α + β - (1 - δ))`.
-/

open MeasureTheory Metric Set

namespace NineRequired

theorem real_ball (y : UnitAddCircle) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) :
    volume.real (closedBall y α) = 2 * α := by
  rw [measureReal_def, AddCircle.volume_closedBall, min_eq_right (by linarith), ENNReal.toReal_ofReal (by linarith)]

theorem overlap_zero {d α β : ℝ} (hd : |d| ≤ 1 / 2) (ha1 : α ≤ 1 / 2) (hb1 : β ≤ 1 / 2) :
    volume.real (closedBall (0 : UnitAddCircle) α ∩ closedBall (d : UnitAddCircle) β) ≤
      max 0 (α + β - |d|) + max 0 (α + β - (1 - |d|)) := by
  have mp := AddCircle.measurePreserving_mk (1 : ℝ) (-1 / 2)
  have hm : MeasurableSet (closedBall (0 : UnitAddCircle) α ∩ closedBall (d : UnitAddCircle) β) :=
    measurableSet_closedBall.inter measurableSet_closedBall
  rw [← mp.measureReal_preimage hm.nullMeasurableSet, measureReal_restrict_apply (mp.measurable hm)]
  have hd' := abs_le.1 hd
  have key : ((fun x : ℝ => (x : UnitAddCircle)) ⁻¹' (closedBall (0 : UnitAddCircle) α ∩ closedBall (d : UnitAddCircle) β)) ∩
      Ioc (-1 / 2) (-1 / 2 + 1) ⊆ Icc (max (-α) (d - β)) (min α (d + β)) ∪
        (Icc (d + 1 - β) α ∪ Icc (-α) (d - 1 + β)) := by
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    have h1 : ‖(x : UnitAddCircle)‖ ≤ α := by simpa [dist_eq_norm] using h1
    have h2 : ‖((x - d : ℝ) : UnitAddCircle)‖ ≤ β := by
      have : dist (x : UnitAddCircle) (d : UnitAddCircle) ≤ β := h2
      rwa [dist_eq_norm, ← AddCircle.coe_sub] at this
    have h5 : ‖(x : UnitAddCircle)‖ = |x| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by rw [abs_one, abs_le]; constructor <;> linarith)
    rw [h5, abs_le] at h1
    rw [UnitAddCircle.norm_eq, abs_le] at h2
    have r1 := abs_le.1 (abs_sub_round (x - d))
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = round (x - d) := ⟨_, rfl⟩
    rw [← hn] at r1 h2
    have n1 : (-2 : ℝ) < n := by linarith
    have n2 : (n : ℝ) < 2 := by linarith
    have n1' : -2 < n := by exact_mod_cast n1
    have n2' : n < 2 := by exact_mod_cast n2
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · right; right; push_cast at h2; constructor <;> linarith
    · left; push_cast at h2; exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
    · right; left; push_cast at h2; constructor <;> linarith
  have fin : ∀ a b : ℝ, volume (Icc a b) ≠ ⊤ := fun a b => by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have v : ∀ a b : ℝ, volume.real (Icc a b) = max (b - a) 0 := fun a b => by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal']
  refine (measureReal_mono key (measure_union_ne_top (fin _ _) (measure_union_ne_top (fin _ _) (fin _ _)))).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add_right (measureReal_union_le _ _) _).trans ?_
  rw [v, v, v]
  have a1 : max (min α (d + β) - max (-α) (d - β)) 0 ≤ max 0 (α + β - |d|) := by
    refine max_le ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    rcases abs_cases d with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [min_le_left α (d + β), le_max_right (-α) (d - β)]
    · linarith [min_le_right α (d + β), le_max_left (-α) (d - β)]
  have a2 : max (α - (d + 1 - β)) 0 + max (d - 1 + β - -α) 0 ≤ max 0 (α + β - (1 - |d|)) := by
    rcases abs_cases d with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · rw [max_eq_right (by linarith : α - (d + 1 - β) ≤ 0), zero_add, max_comm]
      exact max_le_max le_rfl (by linarith)
    · rw [max_eq_right (by linarith : d - 1 + β - -α ≤ 0), add_zero, max_comm]
      exact max_le_max le_rfl (by linarith)
  exact add_le_add a1 a2

/-- **The overlap of two arcs.** -/
theorem overlap (y z : UnitAddCircle) {α β : ℝ} (ha1 : α ≤ 1 / 2) (hb1 : β ≤ 1 / 2) :
    volume.real (closedBall y α ∩ closedBall z β) ≤
      max 0 (α + β - ‖z - y‖) + max 0 (α + β - (1 - ‖z - y‖)) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, (d : UnitAddCircle) = z - y := QuotientAddGroup.mk_surjective _
  let d' := d - round d
  have h1 : ((d' : ℝ) : UnitAddCircle) = z - y := by
    rw [← hd]; simp only [d', AddCircle.coe_sub]
    have : ((round d : ℝ) : UnitAddCircle) = 0 := by
      have := AddCircle.coe_eq_zero_iff (1 : ℝ) (x := (round d : ℝ))
      exact this.2 ⟨round d, by simp⟩
    rw [this, sub_zero]
  have h2 : ‖z - y‖ = |d'| := by rw [← hd, UnitAddCircle.norm_eq]
  have h3 := overlap_zero (d := d') (abs_sub_round d) ha1 hb1
  rw [h2]
  refine le_trans (le_of_eq ?_) h3
  have : (closedBall (0 : UnitAddCircle) α ∩ closedBall (d' : UnitAddCircle) β) =
      (fun w => y + w) ⁻¹' (closedBall y α ∩ closedBall z β) := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_closedBall, dist_eq_norm, h1]
    rw [show y + w - y = w - 0 by abel, show y + w - z = w - (z - y) by abel]
  rw [this, measureReal_def, measureReal_def, measure_preimage_add]

end NineRequired
