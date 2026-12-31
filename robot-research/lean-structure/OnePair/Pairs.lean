import OnePair.Closure

/-! # All pairs of listed rays pass the test (kernel) -/

open scoped InnerProductSpace
open SeventeenActive

namespace OnePair

theorem t_00 : tsts out0 out0 = true := by decide +kernel
theorem t_01 : tsts out0 out1 = true := by decide +kernel
theorem t_02 : tsts out0 out2 = true := by decide +kernel
theorem t_03 : tsts out0 out3 = true := by decide +kernel
theorem t_04 : tsts out0 out4 = true := by decide +kernel
theorem t_05 : tsts out0 out5 = true := by decide +kernel
theorem t_06 : tsts out0 out6 = true := by decide +kernel
theorem t_11 : tsts out1 out1 = true := by decide +kernel
theorem t_12 : tsts out1 out2 = true := by decide +kernel
theorem t_13 : tsts out1 out3 = true := by decide +kernel
theorem t_14 : tsts out1 out4 = true := by decide +kernel
theorem t_15 : tsts out1 out5 = true := by decide +kernel
theorem t_16 : tsts out1 out6 = true := by decide +kernel
theorem t_22 : tsts out2 out2 = true := by decide +kernel
theorem t_23 : tsts out2 out3 = true := by decide +kernel
theorem t_24 : tsts out2 out4 = true := by decide +kernel
theorem t_25 : tsts out2 out5 = true := by decide +kernel
theorem t_26 : tsts out2 out6 = true := by decide +kernel
theorem t_33 : tsts out3 out3 = true := by decide +kernel
theorem t_34 : tsts out3 out4 = true := by decide +kernel
theorem t_35 : tsts out3 out5 = true := by decide +kernel
theorem t_36 : tsts out3 out6 = true := by decide +kernel
theorem t_44 : tsts out4 out4 = true := by decide +kernel
theorem t_45 : tsts out4 out5 = true := by decide +kernel
theorem t_46 : tsts out4 out6 = true := by decide +kernel
theorem t_55 : tsts out5 out5 = true := by decide +kernel
theorem t_56 : tsts out5 out6 = true := by decide +kernel
theorem t_66 : tsts out6 out6 = true := by decide +kernel

/-- **Two listed rays at a right angle**: the facts of the table. -/
theorem fact_of {b b' : Out} (h : b ∈ outs) (h' : b' ∈ outs) (ho : ⟪ray b.z, ray b'.z⟫_ℝ = 0) : Fact b b' := by
  have get : ∀ {b b' : Out}, b ∈ outs → b' ∈ outs → ⟪ray b.z, ray b'.z⟫_ℝ = 0 → tst b b' = true → Fact b b' := by
    intro b b' h h' ho ht
    refine tst_spec ht ?_
    rw [← Bool.not_eq_true]
    intro h2; exact off_spec (isRes_outs h) (isRes_outs h') h2 ((inner_ray _ _).1 ho)
  have ho' : ⟪ray b'.z, ray b.z⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho
  have use : ∀ {l l' : List Out}, tsts l l' = true → ∀ {b b' : Out}, b ∈ l → b' ∈ l' → tst b b' = true :=
    fun h _ _ m m' => List.all_eq_true.1 (List.all_eq_true.1 h _ m) _ m'
  rcases mem_outs h with m | m | m | m | m | m | m <;> rcases mem_outs h' with m' | m' | m' | m' | m' | m' | m'
  · exact get h h' ho (use t_00 m m')
  · exact get h h' ho (use t_01 m m')
  · exact get h h' ho (use t_02 m m')
  · exact get h h' ho (use t_03 m m')
  · exact get h h' ho (use t_04 m m')
  · exact get h h' ho (use t_05 m m')
  · exact get h h' ho (use t_06 m m')
  · exact (get h' h ho' (use t_01 m' m)).symm
  · exact get h h' ho (use t_11 m m')
  · exact get h h' ho (use t_12 m m')
  · exact get h h' ho (use t_13 m m')
  · exact get h h' ho (use t_14 m m')
  · exact get h h' ho (use t_15 m m')
  · exact get h h' ho (use t_16 m m')
  · exact (get h' h ho' (use t_02 m' m)).symm
  · exact (get h' h ho' (use t_12 m' m)).symm
  · exact get h h' ho (use t_22 m m')
  · exact get h h' ho (use t_23 m m')
  · exact get h h' ho (use t_24 m m')
  · exact get h h' ho (use t_25 m m')
  · exact get h h' ho (use t_26 m m')
  · exact (get h' h ho' (use t_03 m' m)).symm
  · exact (get h' h ho' (use t_13 m' m)).symm
  · exact (get h' h ho' (use t_23 m' m)).symm
  · exact get h h' ho (use t_33 m m')
  · exact get h h' ho (use t_34 m m')
  · exact get h h' ho (use t_35 m m')
  · exact get h h' ho (use t_36 m m')
  · exact (get h' h ho' (use t_04 m' m)).symm
  · exact (get h' h ho' (use t_14 m' m)).symm
  · exact (get h' h ho' (use t_24 m' m)).symm
  · exact (get h' h ho' (use t_34 m' m)).symm
  · exact get h h' ho (use t_44 m m')
  · exact get h h' ho (use t_45 m m')
  · exact get h h' ho (use t_46 m m')
  · exact (get h' h ho' (use t_05 m' m)).symm
  · exact (get h' h ho' (use t_15 m' m)).symm
  · exact (get h' h ho' (use t_25 m' m)).symm
  · exact (get h' h ho' (use t_35 m' m)).symm
  · exact (get h' h ho' (use t_45 m' m)).symm
  · exact get h h' ho (use t_55 m m')
  · exact get h h' ho (use t_56 m m')
  · exact (get h' h ho' (use t_06 m' m)).symm
  · exact (get h' h ho' (use t_16 m' m)).symm
  · exact (get h' h ho' (use t_26 m' m)).symm
  · exact (get h' h ho' (use t_36 m' m)).symm
  · exact (get h' h ho' (use t_46 m' m)).symm
  · exact (get h' h ho' (use t_56 m' m)).symm
  · exact get h h' ho (use t_66 m m')

end OnePair
