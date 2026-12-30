import SixCycles.BoxA
import SixCycles.BoxB
import SixCycles.BoxC
import SixCycles.BoxD

/-! # The kernel's check of the boxes, together -/

namespace SixCycles

lemma part_ok {a n m : ℕ} (h : part a n = true) (h1 : a ≤ m) (h2 : m < a + n) : small m = true := by
  have := List.all_eq_true.1 h (m - a) (List.mem_range.2 (by omega))
  rwa [Nat.add_sub_cancel' h1] at this

theorem small_ok {m : ℕ} (h : m < 1024) : small m = true := by
  rcases lt_or_ge m 274 with g0 | g0
  · exact part_ok p0 (by omega) (by omega)
  rcases lt_or_ge m 290 with g1 | g1
  · exact part_ok p1 (by omega) (by omega)
  rcases lt_or_ge m 292 with g2 | g2
  · exact part_ok p2 (by omega) (by omega)
  rcases lt_or_ge m 293 with g3 | g3
  · exact part_ok p3 (by omega) (by omega)
  rcases lt_or_ge m 403 with g4 | g4
  · exact part_ok p4 (by omega) (by omega)
  rcases lt_or_ge m 407 with g5 | g5
  · exact part_ok p5 (by omega) (by omega)
  rcases lt_or_ge m 421 with g6 | g6
  · exact part_ok p6 (by omega) (by omega)
  rcases lt_or_ge m 422 with g7 | g7
  · exact part_ok p7 (by omega) (by omega)
  rcases lt_or_ge m 423 with g8 | g8
  · exact part_ok p8 (by omega) (by omega)
  rcases lt_or_ge m 437 with g9 | g9
  · exact part_ok p9 (by omega) (by omega)
  rcases lt_or_ge m 438 with g10 | g10
  · exact part_ok p10 (by omega) (by omega)
  rcases lt_or_ge m 439 with g11 | g11
  · exact part_ok p11 (by omega) (by omega)
  rcases lt_or_ge m 440 with g12 | g12
  · exact part_ok p12 (by omega) (by omega)
  rcases lt_or_ge m 535 with g13 | g13
  · exact part_ok p13 (by omega) (by omega)
  rcases lt_or_ge m 550 with g14 | g14
  · exact part_ok p14 (by omega) (by omega)
  rcases lt_or_ge m 551 with g15 | g15
  · exact part_ok p15 (by omega) (by omega)
  rcases lt_or_ge m 566 with g16 | g16
  · exact part_ok p16 (by omega) (by omega)
  rcases lt_or_ge m 567 with g17 | g17
  · exact part_ok p17 (by omega) (by omega)
  rcases lt_or_ge m 568 with g18 | g18
  · exact part_ok p18 (by omega) (by omega)
  rcases lt_or_ge m 569 with g19 | g19
  · exact part_ok p19 (by omega) (by omega)
  rcases lt_or_ge m 584 with g20 | g20
  · exact part_ok p20 (by omega) (by omega)
  rcases lt_or_ge m 585 with g21 | g21
  · exact part_ok p21 (by omega) (by omega)
  rcases lt_or_ge m 678 with g22 | g22
  · exact part_ok p22 (by omega) (by omega)
  rcases lt_or_ge m 696 with g23 | g23
  · exact part_ok p23 (by omega) (by omega)
  rcases lt_or_ge m 713 with g24 | g24
  · exact part_ok p24 (by omega) (by omega)
  rcases lt_or_ge m 733 with g25 | g25
  · exact part_ok p25 (by omega) (by omega)
  rcases lt_or_ge m 876 with g26 | g26
  · exact part_ok p26 (by omega) (by omega)
  exact part_ok p27 (by omega) (by omega)

end SixCycles
