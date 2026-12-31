import EightMargin.SignCheck

/-! Row E, by kernel computation (written by `dev/runs.py`) -/

set_option maxRecDepth 100000

namespace EightMargin

theorem rE0_0_0 : con.all (row4 2 con 0 0 0) = true := by decide +kernel
theorem rE0_0_1 : con.all (row4 2 con 0 0 1) = true := by decide +kernel
theorem rE0_0_9 : con.all (row4 2 con 0 0 9) = true := by decide +kernel
theorem rE0_0_10 : con.all (row4 2 con 0 0 10) = true := by decide +kernel
theorem rE0_1_0 : con.all (row4 2 con 0 1 0) = true := by decide +kernel
theorem rE0_1_1 : con.all (row4 2 con 0 1 1) = true := by decide +kernel
theorem rE0_1_9 : con.all (row4 2 con 0 1 9) = true := by decide +kernel
theorem rE0_1_10 : con.all (row4 2 con 0 1 10) = true := by decide +kernel
theorem rE0_9_0 : con.all (row4 2 con 0 9 0) = true := by decide +kernel
theorem rE0_9_1 : con.all (row4 2 con 0 9 1) = true := by decide +kernel
theorem rE0_9_9 : con.all (row4 2 con 0 9 9) = true := by decide +kernel
theorem rE0_9_10 : con.all (row4 2 con 0 9 10) = true := by decide +kernel
theorem rE0_10_0 : con.all (row4 2 con 0 10 0) = true := by decide +kernel
theorem rE0_10_1 : con.all (row4 2 con 0 10 1) = true := by decide +kernel
theorem rE0_10_9 : con.all (row4 2 con 0 10 9) = true := by decide +kernel
theorem rE0_10_10 : con.all (row4 2 con 0 10 10) = true := by decide +kernel
theorem rE9_0_0 : con.all (row4 2 con 9 0 0) = true := by decide +kernel
theorem rE9_0_1 : con.all (row4 2 con 9 0 1) = true := by decide +kernel
theorem rE9_0_9 : con.all (row4 2 con 9 0 9) = true := by decide +kernel
theorem rE9_0_10 : con.all (row4 2 con 9 0 10) = true := by decide +kernel
theorem rE9_1_0 : con.all (row4 2 con 9 1 0) = true := by decide +kernel
theorem rE9_1_1 : con.all (row4 2 con 9 1 1) = true := by decide +kernel
theorem rE9_1_9 : con.all (row4 2 con 9 1 9) = true := by decide +kernel
theorem rE9_1_10 : con.all (row4 2 con 9 1 10) = true := by decide +kernel
theorem rE9_9_0 : con.all (row4 2 con 9 9 0) = true := by decide +kernel
theorem rE9_9_1 : con.all (row4 2 con 9 9 1) = true := by decide +kernel
theorem rE9_9_9 : con.all (row4 2 con 9 9 9) = true := by decide +kernel
theorem rE9_9_10 : con.all (row4 2 con 9 9 10) = true := by decide +kernel
theorem rE9_10_0 : con.all (row4 2 con 9 10 0) = true := by decide +kernel
theorem rE9_10_1 : con.all (row4 2 con 9 10 1) = true := by decide +kernel
theorem rE9_10_9 : con.all (row4 2 con 9 10 9) = true := by decide +kernel
theorem rE9_10_10 : con.all (row4 2 con 9 10 10) = true := by decide +kernel

end EightMargin
