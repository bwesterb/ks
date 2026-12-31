import FourTiesColour.Local

/-!
# The 27 problems of section 2

`l m q`, `w m q`, `c m q`: a loose ray, a wing, a centre with `m` extra neighbours, `q` of them centres.  `cap` is 384 times the
entry of the table, and `931392` (at a centre `1862784`) more for every unit of multiplicity, since the tables are for
`j - j(0)`, and `384 · 2016 · 77/64 = 931392`.
-/

namespace FourTiesColour

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-- All matchings of one, two, three, four, five points. -/
def o1 : List (List (ℕ × ℕ)) := [[]]
def o2 : List (List (ℕ × ℕ)) := [[], [(0, 1)]]
def o3 : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(0, 2)], [(1, 2)]]
def o4 : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(0, 2)], [(0, 3)], [(1, 2)], [(1, 3)], [(2, 3)], [(0, 1), (2, 3)], [(0, 2), (1, 3)],
  [(0, 3), (1, 2)]]
def o5 : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(0, 2)], [(0, 3)], [(0, 4)], [(1, 2)], [(1, 3)], [(1, 4)], [(2, 3)], [(2, 4)], [(3, 4)],
  [(0, 1), (2, 3)], [(0, 1), (2, 4)], [(0, 1), (3, 4)], [(0, 2), (1, 3)], [(0, 2), (1, 4)], [(0, 2), (3, 4)],
  [(0, 3), (1, 2)], [(0, 3), (1, 4)], [(0, 3), (2, 4)], [(0, 4), (1, 2)], [(0, 4), (1, 3)], [(0, 4), (2, 3)],
  [(1, 2), (3, 4)], [(1, 3), (2, 4)], [(1, 4), (2, 3)]]

def l10 : Task := { cen := false, L := tL, cl := [(tA, 1)], cs := [0], opts := o1, cap := 384 * 159700 + 931392 * 1 }
def l11 : Task := { cen := false, L := tL, cl := [(tB, 2)], cs := [0], opts := o1, cap := 384 * 253200 + 931392 * 2 }
def l20 : Task := { cen := false, L := tL, cl := [(tA, 1)], cs := [0, 0], opts := o2, cap := 384 * 295750 + 931392 * 2 }
def l21 : Task := { cen := false, L := tL, cl := [(tB, 2), (tA, 1)], cs := [0, 1], opts := o2, cap := 384 * 389250 + 931392 * 3 }
def l22 : Task := { cen := false, L := tL, cl := [(tB, 2)], cs := [0, 0], opts := o2, cap := 384 * 482750 + 931392 * 4 }
def l30 : Task := { cen := false, L := tL, cl := [(tA, 1)], cs := [0, 0, 0], opts := o3, cap := 384 * 336800 + 931392 * 3 }
def l31 : Task := { cen := false, L := tL, cl := [(tB, 2), (tA, 1)], cs := [0, 1, 1], opts := o3, cap := 384 * 430300 + 931392 * 4 }
def l32 : Task := { cen := false, L := tL, cl := [(tB, 2), (tA, 1)], cs := [0, 0, 1], opts := o3, cap := 384 * 523800 + 931392 * 5 }
def l40 : Task := { cen := false, L := tL, cl := [(tA, 1)], cs := [0, 0, 0, 0], opts := o4, cap := 384 * 377850 + 931392 * 4 }
def l41 : Task := { cen := false, L := tL, cl := [(tB, 2), (tA, 1)], cs := [0, 1, 1, 1], opts := o4, cap := 384 * 471350 + 931392 * 5 }
def l50 : Task := { cen := false, L := tL, cl := [(tA, 1)], cs := [0, 0, 0, 0, 0], opts := o5, cap := 384 * 418900 + 931392 * 5 }
def w10 : Task := { cen := false, L := tW, cl := [(tA, 1)], cs := [0], opts := o1, cap := 384 * 133300 + 931392 * 1 }
def w11 : Task := { cen := false, L := tW, cl := [(tB, 2)], cs := [0], opts := o1, cap := 384 * 223150 + 931392 * 2 }
def w20 : Task := { cen := false, L := tW, cl := [(tA, 1)], cs := [0, 0], opts := o2, cap := 384 * 256800 + 931392 * 2 }
def w21 : Task := { cen := false, L := tW, cl := [(tB, 2), (tA, 1)], cs := [0, 1], opts := o2, cap := 384 * 346650 + 931392 * 3 }
def w22 : Task := { cen := false, L := tW, cl := [(tB, 2)], cs := [0, 0], opts := o2, cap := 384 * 436500 + 931392 * 4 }
def w30 : Task := { cen := false, L := tW, cl := [(tA, 1)], cs := [0, 0, 0], opts := o3, cap := 384 * 285300 + 931392 * 3 }
def w31 : Task := { cen := false, L := tW, cl := [(tB, 2), (tA, 1)], cs := [0, 1, 1], opts := o3, cap := 384 * 375150 + 931392 * 4 }
def w40 : Task := { cen := false, L := tW, cl := [(tA, 1)], cs := [0, 0, 0, 0], opts := o4, cap := 384 * 313800 + 931392 * 4 }
def c10 : Task := { cen := true, L := tZ, cl := [(tC, 1)], cs := [0], opts := o1, cap := 384 * 200000 + 1862784 * 1 }
def c11 : Task := { cen := true, L := tZ, cl := [(tA, 2)], cs := [0], opts := o1, cap := 384 * 320000 + 1862784 * 2 }
def c20 : Task := { cen := true, L := tZ, cl := [(tC, 1)], cs := [0, 0], opts := o2, cap := 384 * 360000 + 1862784 * 2 }
def c21 : Task := { cen := true, L := tZ, cl := [(tA, 2), (tC, 1)], cs := [0, 1], opts := o2, cap := 384 * 473900 + 1862784 * 3 }
def c22 : Task := { cen := true, L := tZ, cl := [(tA, 2)], cs := [0, 0], opts := o2, cap := 384 * 610000 + 1862784 * 4 }
def c30 : Task := { cen := true, L := tZ, cl := [(tC, 1)], cs := [0, 0, 0], opts := o3, cap := 384 * 418200 + 1862784 * 3 }
def c31 : Task := { cen := true, L := tZ, cl := [(tA, 2), (tC, 1)], cs := [0, 1, 1], opts := o3, cap := 384 * 541750 + 1862784 * 4 }
def c40 : Task := { cen := true, L := tZ, cl := [(tC, 1)], cs := [0, 0, 0, 0], opts := o4, cap := 384 * 469500 + 1862784 * 4 }

theorem good_of {t : Task} (hL : GoodT t.L) (h1 : ∀ x ∈ t.cl, GoodT x.1 ∧ x.2 ≤ 2) (h2 : (t.cs.all fun c => Nat.blt c t.cl.length) = true)
    (h3 : (t.opts.all fun o => okO ((if t.z then 1 else 0) + t.cs.length) o) = true) : t.good := by
  refine ⟨hL, h1, fun c hc => ?_, fun o ho p hp => ?_⟩
  · have := List.all_eq_true.1 h2 c hc; rwa [Nat.blt_eq] at this
  · have := List.all_eq_true.1 h3 o ho
    rw [okO, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.1 p hp
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1

theorem l10_good : l10.good := good_of good_L (by simp [l10, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem l11_good : l11.good := good_of good_L (by simp [l11, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem l20_good : l20.good := good_of good_L (by simp [l20, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem l21_good : l21.good := good_of good_L (by simp [l21, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem l22_good : l22.good := good_of good_L (by simp [l22, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem l30_good : l30.good := good_of good_L (by simp [l30, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem l31_good : l31.good := good_of good_L (by simp [l31, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem l32_good : l32.good := good_of good_L (by simp [l32, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem l40_good : l40.good := good_of good_L (by simp [l40, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem l41_good : l41.good := good_of good_L (by simp [l41, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem l50_good : l50.good := good_of good_L (by simp [l50, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem w10_good : w10.good := good_of good_W (by simp [w10, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem w11_good : w11.good := good_of good_W (by simp [w11, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem w20_good : w20.good := good_of good_W (by simp [w20, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem w21_good : w21.good := good_of good_W (by simp [w21, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem w22_good : w22.good := good_of good_W (by simp [w22, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem w30_good : w30.good := good_of good_W (by simp [w30, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem w31_good : w31.good := good_of good_W (by simp [w31, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem w40_good : w40.good := good_of good_W (by simp [w40, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem c10_good : c10.good := good_of good_Z (by simp [c10, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem c11_good : c11.good := good_of good_Z (by simp [c11, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem c20_good : c20.good := good_of good_Z (by simp [c20, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem c21_good : c21.good := good_of good_Z (by simp [c21, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem c22_good : c22.good := good_of good_Z (by simp [c22, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem c30_good : c30.good := good_of good_Z (by simp [c30, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem c31_good : c31.good := good_of good_Z (by simp [c31, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)
theorem c40_good : c40.good := good_of good_Z (by simp [c40, good_A, good_B, good_C]) (by decide +kernel) (by decide +kernel)

end FourTiesColour
