import DoubleGroup.Like
import DoubleGroup.Edge

/-! # Five selections that miss one base: no double blocker (064t, 064v) -/

open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior ThirdWitness

namespace DoubleGroup

/-- **No double blocker** (064v with 064t): five rays without right angles that hit every base except one, with blockers 2,1,1 and one interior, do not exist in an uncolourable system. -/
theorem double_blocker : SixForOneMiss.DoubleBlocker := by
  intro V x F t₀ z ax k
  obtain ⟨u, v, y, w, t, s, h, u0, v0, y0, w0, t0⟩ := coordinates k
  rcases lt_trichotomy s 0 with c | c | c
  · have h' : Conf u v y w t (-(-s)) := by rwa [neg_neg]
    exact h'.opp u0 v0 y0 w0 t0 (by linarith)
  · exact h.non.2.2.2.2.2.1 c
  · exact h.like u0 v0 y0 w0 t0 c

/-- **Five selections miss at least two bases**, up to type 17. -/
theorem five_miss_two (h17 : SixForOneMiss.Seventeen) : FiveMissTwo := LastRange.five_miss_two h17 double_blocker

/-- The table of 064zzh for three and four selections, up to type 17. -/
theorem fewer (h17 : SixForOneMiss.Seventeen) : FourMissThree ∧ ThreeMissFour := LastRange.fewer h17 double_blocker

end DoubleGroup
