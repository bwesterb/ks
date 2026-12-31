import ManyMates.Main

/-!
# The cost of a centre with four centre mates (type 22, section 1)

`two_two`: the bound 614000 = 2 · 307000 for a centre whose four mates are all centres, from the row of type 20.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ElevenThrough28

open ManyMates WeightedWinners
open Polygon (Frame)
open Mates (at')
open TurnsHarmonic (js jc F2 Pairing cnt)
open MarkedComparisons (pen)

theorem at_shift (b c : E) (α θ : ℝ) : at' (at' b c α) (at' b c (α + Real.pi / 2)) θ = at' b c (α + θ) := by
  simp only [at', Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  module

theorem frame_shift {a b c : E} (h : Frame a b c) (α : ℝ) : Frame a (at' b c α) (at' b c (α + Real.pi / 2)) := h.turn α

/-- **Type 22.** -/
theorem two_two (H : CentreTable) (s : Fin 0 → Bool) (r : ℝ) : CentreBound 2 2 s r 614000 := by
  intro u v w hF α θ
  have h0 := H 2 0 0 s (by norm_num) (by norm_num) le_rfl (by simp [cnt])
  have emp : ∀ (M : Finset (Blk 2 0 0 × Blk 2 0 0)), Apart M → M = ∅ := fun M hM => by
    refine Finset.eq_empty_iff_forall_notMem.2 fun p hp => ?_
    obtain ⟨(i | i) | i, (j | j) | j⟩ := p
    exacts [(hM _ hp).1 i j rfl, j.elim0, j.elim0, i.elim0, i.elim0, i.elim0, i.elim0, i.elim0, i.elim0]
  obtain ⟨M1, -, m1, h1⟩ := h0 u v w hF α θ
  obtain ⟨M2, -, m2, h2⟩ := h0 u _ _ (frame_shift hF α) (-α) θ
  obtain rfl := emp M1 m1
  obtain rfl := emp M2 m2
  refine ⟨∅, by simp [Pairing], by simp [Apart], ?_⟩
  have e1 : pen (-α) = pen α := by simp [pen]
  have e2 : F2 (-α) = F2 α := by simp [F2]
  have cap : ManyMates.capC 2 0 0 (cnt s) = 307000 := by simp [cnt, ManyMates.capC]
  have hU : PatternRule.dir.real (WLoss u v w ![0, α] (azi 2 2 α θ) (rat 2 2 s r)) ≤
      PatternRule.dir.real (WLoss u v w ![0, α] (azi 2 0 α θ) (rat 2 0 s (MarkedComparisons.cratio (2 + 0 + 0 + cnt s))))
      + PatternRule.dir.real (WLoss u (at' v w α) (at' v w (α + Real.pi / 2)) ![0, -α] (azi 2 0 (-α) θ)
          (rat 2 0 s (MarkedComparisons.cratio (2 + 0 + 0 + cnt s)))) := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    rintro p ⟨hw, k, hk⟩
    rcases k with (k | k) | k
    · exact Or.inl ⟨hw, .inl (.inl k), hk⟩
    · refine Or.inr ⟨?_, .inl (.inl k), ?_⟩
      · obtain ⟨i, hi⟩ := hw
        fin_cases i
        · refine ⟨1, ?_⟩
          simp only [at_shift]
          simpa using hi
        · refine ⟨0, ?_⟩
          simp only [at_shift]
          simpa using hi
      · simp only [at_shift]
        simpa [azi, rat] using hk
    · exact k.elim0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, sub_zero, e1, e2, cap] at h1 h2 ⊢
  have j0 : 0 ≤ js (F2 α) := by unfold js F2; positivity
  push_cast at h1 h2 ⊢
  linarith

end ElevenThrough28
