import TurnsHarmonic.Bridge

/-!
# The problems of section 4

`p m q`: a private ray with `m` extra neighbours, `q` of them centres; `c z m q`: a centre; `b`: with the factor 1.037, `c` at
the end: 1.055.  `cap` is 384 times the bound, and for a centre `554400 (z + 2 (m + q))` more, since the tables are for
`j - j(0)`, and `384 · 1200 · 77/64 = 554400`.
-/

namespace TurnsHarmonic

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-- All matchings of one, two, three, four, five points. -/
def o1 : List (List (ℕ × ℕ)) := [[]]
def o2 : List (List (ℕ × ℕ)) := [[], [(0, 1)]]
def o3 : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(0, 2)], [(1, 2)]]
def o4 : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(0, 2)], [(0, 3)], [(1, 2)], [(1, 3)], [(2, 3)],
  [(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]
def o5 : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(0, 2)], [(0, 3)], [(0, 4)], [(1, 2)], [(1, 3)], [(1, 4)], [(2, 3)], [(2, 4)], [(3, 4)],
  [(0, 1), (2, 3)], [(0, 1), (2, 4)], [(0, 1), (3, 4)], [(0, 2), (1, 3)], [(0, 2), (1, 4)], [(0, 2), (3, 4)],
  [(0, 3), (1, 2)], [(0, 3), (1, 4)], [(0, 3), (2, 4)], [(0, 4), (1, 2)], [(0, 4), (1, 3)], [(0, 4), (2, 3)],
  [(1, 2), (3, 4)], [(1, 3), (2, 4)], [(1, 4), (2, 3)]]

def p22 : Task := { cen := false, z := false, cl := [(tA, 2)], cs := [0, 0], opts := o2, cap := 384 * 301068, lim := 193, ex := 8 }
def p22c : Task := { cen := false, z := false, cl := [(tC, 2)], cs := [0, 0], opts := o2, cap := 384 * 330000, lim := 193, ex := 8 }
def p30 : Task := { cen := false, z := false, cl := [(tA, 1)], cs := [0, 0, 0], opts := o3, cap := 384 * 348588 }
def p31b : Task := { cen := false, z := false, cl := [(tB, 2), (tA, 1)], cs := [0, 1, 1], opts := o3, cap := 384 * 382688 }
def p31c : Task := { cen := false, z := false, cl := [(tC, 2), (tA, 1)], cs := [0, 1, 1], opts := o3, cap := 384 * 399988 }
def p32b : Task := { cen := false, z := false, cl := [(tB, 2), (tA, 1)], cs := [0, 0, 1], opts := o3, cap := 384 * 416788 }
def p40 : Task := { cen := false, z := false, cl := [(tA, 1)], cs := [0, 0, 0, 0], opts := o4, cap := 384 * 396128 }
def p41b : Task := { cen := false, z := false, cl := [(tB, 2), (tA, 1)], cs := [0, 1, 1, 1], opts := o4, cap := 384 * 430228 }
def p50 : Task := { cen := false, z := false, cl := [(tA, 1)], cs := [0, 0, 0, 0, 0], opts := o5, cap := 384 * 443668 }
def c010b : Task := { cen := true, z := false, cl := [(tD, 1)], cs := [0], opts := o1, cap := 384 * 267500 + 554400 * 2 }
def c011 : Task := { cen := true, z := false, cl := [(tA, 2)], cs := [0], opts := o1, cap := 384 * 267500 + 554400 * 4 }
def c022 : Task := { cen := true, z := false, cl := [(tA, 2)], cs := [0, 0], opts := o2, cap := 384 * 528525 + 554400 * 8 }
def c100 : Task := { cen := true, z := true, cl := [], cs := [], opts := o1, cap := 384 * 180124 + 554400 * 1 }
def c110b : Task := { cen := true, z := true, cl := [(tD, 1)], cs := [0], opts := o2, cap := 384 * 371000 + 554400 * 3 }
def c111 : Task := { cen := true, z := true, cl := [(tA, 2)], cs := [0], opts := o2, cap := 384 * 396000 + 554400 * 5 }
def c020b : Task := { cen := true, z := false, cl := [(tD, 1)], cs := [0, 0], opts := o2, cap := 384 * 389000 + 554400 * 4 }
def c021c : Task := { cen := true, z := false, cl := [(tA, 2), (tE, 1)], cs := [0, 1], opts := o2, cap := 384 * 410000 + 554400 * 6 }
def c120b : Task := { cen := true, z := true, cl := [(tD, 1)], cs := [0, 0], opts := o3, cap := 384 * 473000 + 554400 * 5 }
def c121 : Task := { cen := true, z := true, cl := [(tA, 2), (tA, 1)], cs := [0, 1], opts := o3, cap := 384 * 562500 + 554400 * 7 }
def c130 : Task := { cen := true, z := true, cl := [(tA, 1)], cs := [0, 0, 0], opts := o4, cap := 384 * 618000 + 554400 * 7 }
def c031 : Task := { cen := true, z := false, cl := [(tA, 2), (tA, 1)], cs := [0, 1, 1], opts := o3, cap := 384 * 578000 + 554400 * 8 }
def c030b : Task := { cen := true, z := false, cl := [(tD, 1)], cs := [0, 0, 0], opts := o3, cap := 384 * 452500 + 554400 * 6 }
def c040 : Task := { cen := true, z := false, cl := [(tA, 1)], cs := [0, 0, 0, 0], opts := o4, cap := 384 * 648000 + 554400 * 8 }

theorem good_of {t : Task} (h1 : ∀ x ∈ t.cl, GoodT x.1 ∧ x.2 ≤ 2) (h2 : (t.cs.all fun c => Nat.blt c t.cl.length) = true)
    (h3 : (t.opts.all fun o => okO ((if t.z then 1 else 0) + t.cs.length) o) = true) : t.good := by
  refine ⟨h1, fun c hc => ?_, fun o ho p hp => ?_⟩
  · have := List.all_eq_true.1 h2 c hc; rwa [Nat.blt_eq] at this
  · have := List.all_eq_true.1 h3 o ho
    rw [okO, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.1 p hp
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1

theorem p22_good : p22.good := good_of (by simp [p22, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem p22c_good : p22c.good := good_of (by simp [p22c, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem p30_good : p30.good := good_of (by simp [p30, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem p31b_good : p31b.good := good_of (by simp [p31b, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem p31c_good : p31c.good := good_of (by simp [p31c, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem p32b_good : p32b.good := good_of (by simp [p32b, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem p40_good : p40.good := good_of (by simp [p40, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem p41b_good : p41b.good := good_of (by simp [p41b, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem p50_good : p50.good := good_of (by simp [p50, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c010b_good : c010b.good := good_of (by simp [c010b, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c011_good : c011.good := good_of (by simp [c011, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c022_good : c022.good := good_of (by simp [c022, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c100_good : c100.good := good_of (by simp [c100, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c110b_good : c110b.good := good_of (by simp [c110b, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c111_good : c111.good := good_of (by simp [c111, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c020b_good : c020b.good := good_of (by simp [c020b, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c021c_good : c021c.good := good_of (by simp [c021c, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c120b_good : c120b.good := good_of (by simp [c120b, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c121_good : c121.good := good_of (by simp [c121, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c130_good : c130.good := good_of (by simp [c130, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c031_good : c031.good := good_of (by simp [c031, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c030b_good : c030b.good := good_of (by simp [c030b, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)
theorem c040_good : c040.good := good_of (by simp [c040, good_A, good_B, good_C, good_D, good_E]) (by decide +kernel) (by decide +kernel)

end TurnsHarmonic
