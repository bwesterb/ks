import AngleTables.Partial

/-!
# Controls
-/

open TurnsHarmonic TriangleRules MarkedComparisons Finset

namespace AngleTables

set_option maxRecDepth 100000

/-- The hypothesis of the rows can be met: there is a frame. -/
theorem frame_exists : ∃ a b c : E, Polygon.Frame a b c := by
  refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1, ?_⟩
  constructor <;> simp [EuclideanSpace.inner_single_left]

/-- The bound for two private neighbours cannot be replaced by 51000: both on one mate. -/
theorem row2_not_void : ¬PrivateBound (fun _ : Fin 2 => Nbr.priv) 51000 := by
  intro h
  obtain ⟨a, b, c, hF⟩ := frame_exists
  obtain ⟨S, hS, h⟩ := h a b c hF fun _ => 0
  have hS : S = fun _ => false := funext fun i => by
    by_contra hn
    have := (hS i (by simpa using hn)).2
    simp [cnum] at this
  subst hS
  obtain ⟨M, -, h⟩ := h (fun _ => false) (by simp)
  have h0 : (0 : ℝ) ≤ PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) (fun _ : Fin 2 => 0)
    fun i => lratio ((fun _ : Fin 2 => Nbr.priv) i) ((fun _ => false) i) ((fun _ => false) i)) := MeasureTheory.measureReal_nonneg
  have p0 : pen 0 = 1 := by simp [pen, pn]
  have r0 : rew 0 0 = 0 := by simp [rew, gg]
  have j0 : jc (F2 0) = 21 / 8 := by norm_num [jc, F2]
  simp only [p0, r0, j0, lres, lmult, lmove, Fin.sum_univ_two] at h
  norm_num at h
  linarith

/-- The stream of `p_rr`, as in `Run_p_rr.lean`. -/
def p_rr_s : ℕ := 0x40800040801000408000408010001000004080100010001000408000408ffffffffffff000000000001000405010004080001000408000408000408000c0800000408000408000c080000040801000100010001000408000c08000408000c08010001000408000408000c08000408000c08010001000408000100000c08000c08000c080001000c08000c08000c080100000c080100000c08000c08000c080001000c08000c0800000c08000c08000c0801000100000c0800040801000c08000c08000c080100000c08010001000c08000c0800000c08000c0801000c08000c08010001000c08000c08000c0801000c08000100000c08000c0801000c08000c080100000c08000c080001000c08000c0800000c080100010001000c08000c08000c080001000c08000c0800000c08000c0801000c08000c0801000100000c08000c08000c080100000c0801000c08000c0801000c08000c080100000c08000c0800010001000c08000c08000c0801000c080001000408000c080100000c08000c0801000c0800000c08000c080001000c08000c0800000c0801000100000c08000c08000c0801000c080001000c08000c0800000c080100010001000408000408000c08000408000100040800000c0800040800010004080001000100000408000408010004080004080100000409010001000408000c0800040801000c0800000408010000040801ffffffffffffffffffffffff000c0500040801000c080000040801000004080100040800040801000004080004080100040800040800040800000001ffffffffffffffff0004050100010001000100

/-- The checker accepts this stream, refuses it with a smaller bound (240000 in place of 289060), and refuses it cut off. -/
theorem refuses : p_rr.prog [0] [(0, 0, 10), (0, 0, 10)] p_rr_s = true ∧
    ({p_rr with cap := p_rr.cap - 768 * 49060}).prog [0] [(0, 0, 10), (0, 0, 10)] p_rr_s = false ∧
    p_rr.prog [0] [(0, 0, 10), (0, 0, 10)] (p_rr_s / 2 ^ 80) = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end AngleTables
