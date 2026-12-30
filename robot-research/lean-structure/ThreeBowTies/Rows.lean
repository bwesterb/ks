import ThreeBowTies.Boxes

/-!
# The table of losses on five-rings and six-rings (math-model 031d), with the kernel
-/

namespace ThreeBowTies.Boxes

/-- Row `1234` of the text (0.180). -/
theorem five_1234 {p0 p1 a b p4 : ℝ} (H : Five p0 p1 a b p4) : 180 / 1000 ≤ F p1 + F a + F b + F p4 := by
  have := pent_sound (w0 := 0) (w1 := 1) (w2 := 1) (w3 := 1) (w4 := 1) (thr := 180) (n := 24) (by decide +kernel) H
  push_cast at this; linarith
/-- Row `124`, reversed (text: 0.150; 0.100 is enough). -/
theorem five_134 {p0 p1 a b p4 : ℝ} (H : Five p0 p1 a b p4) : 100 / 1000 ≤ F p1 + F b + F p4 := by
  have := pent_sound (w0 := 0) (w1 := 1) (w2 := 0) (w3 := 1) (w4 := 1) (thr := 100) (n := 24) (by decide +kernel) H
  push_cast at this; linarith
/-- Row `124`. -/
theorem five_124 {p0 p1 a b p4 : ℝ} (H : Five p0 p1 a b p4) : 100 / 1000 ≤ F p1 + F a + F p4 := by
  have := pent_sound (w0 := 0) (w1 := 1) (w2 := 1) (w3 := 0) (w4 := 1) (thr := 100) (n := 24) (by decide +kernel) H
  push_cast at this; linarith
/-- Row `01234` (text: 0.700; 0.530 is enough). -/
theorem five_all {p0 p1 a b p4 : ℝ} (H : Five p0 p1 a b p4) : 530 / 1000 ≤ R p0 + F p1 + F a + F b + F p4 := by
  have := pent_sound (w0 := 1) (w1 := 1) (w2 := 1) (w3 := 1) (w4 := 1) (thr := 530) (n := 24) (by decide +kernel) H
  push_cast at this; linarith
/-- Row `0234` (text: 0.480; 0.200 is enough). -/
theorem five_0234 {p0 p1 a b p4 : ℝ} (H : Five p0 p1 a b p4) : 200 / 1000 ≤ R p0 + F a + F b + F p4 := by
  have := pent_sound (w0 := 1) (w1 := 0) (w2 := 1) (w3 := 1) (w4 := 1) (thr := 200) (n := 24) (by decide +kernel) H
  push_cast at this; linarith
/-- Row `0134` (text: 0.690 for `0124`; 0.200 is enough). -/
theorem five_0134 {p0 p1 a b p4 : ℝ} (H : Five p0 p1 a b p4) : 200 / 1000 ≤ R p0 + F p1 + F b + F p4 := by
  have := pent_sound (w0 := 1) (w1 := 1) (w2 := 0) (w3 := 1) (w4 := 1) (thr := 200) (n := 24) (by decide +kernel) H
  push_cast at this; linarith

/-- Row `12345` of the text (0.250; 0.200 is enough). -/
theorem six_five {a b c p0 p2 p4 : ℝ} (H : Six a b c p0 p2 p4) :
    200 / 1000 ≤ F (a ^ 2) + F (b ^ 2) + F (c ^ 2) + F p2 + F p4 := by
  have := hex_sound (w0 := 0) (thr := 200) (n := 40) (by decide +kernel) H
  push_cast at this; linarith
/-- Row `012345` of the text (0.920; 0.530 is enough). -/
theorem six_all {a b c p0 p2 p4 : ℝ} (H : Six a b c p0 p2 p4) :
    530 / 1000 ≤ F (a ^ 2) + F (b ^ 2) + F (c ^ 2) + F p0 + F p2 + F p4 := by
  have := hex_sound (w0 := 1) (thr := 530) (n := 40) (by decide +kernel) H
  push_cast at this; linarith

end ThreeBowTies.Boxes
