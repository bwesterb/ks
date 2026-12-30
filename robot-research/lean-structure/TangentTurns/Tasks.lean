import TangentTurns.Bridge

/-!
# The problems of section 3

`p m q`: a private ray with `m` extra neighbours, `q` of them centres; `c z m q`: a centre; `b` at the end: with the factor
1.05.  `cap` is 384 times the bound, and `1386000` times the number of the terms `j` more, since the tables are for `j - j(0)`,
and `384 · 3000 · 77/64 = 1386000`.
-/

namespace TangentTurns

open TurnsHarmonic

set_option maxRecDepth 20000

/-- All matchings of one, two, three, four, five points, in the order of `num/gen.cpp`. -/
def o1 : List (List (ℕ × ℕ)) := [[]]
def o2 : List (List (ℕ × ℕ)) := [[], [(0, 1)]]
def o3 : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(0, 2)], [(1, 2)]]
def o4 : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(0, 2)], [(0, 3)], [(1, 2)], [(1, 3)], [(2, 3)], [(0, 1), (2, 3)], [(0, 2), (1, 3)],
  [(0, 3), (1, 2)]]
def o5 : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(0, 2)], [(0, 3)], [(0, 4)], [(1, 2)], [(1, 3)], [(1, 4)], [(2, 3)], [(2, 4)], [(3, 4)],
  [(0, 1), (2, 3)], [(0, 1), (2, 4)], [(0, 1), (3, 4)], [(0, 2), (1, 3)], [(0, 2), (1, 4)], [(0, 2), (3, 4)],
  [(0, 3), (1, 2)], [(0, 3), (1, 4)], [(0, 3), (2, 4)], [(0, 4), (1, 2)], [(0, 4), (1, 3)], [(0, 4), (2, 3)],
  [(1, 2), (3, 4)], [(1, 3), (2, 4)], [(1, 4), (2, 3)]]

def p10 : Task := ⟨false, false, [(tA, 1)], [0], o1, 384 * 152100 + 1386000 * 1⟩
def p11 : Task := ⟨false, false, [(tA, 2)], [0], o1, 384 * 152100 + 1386000 * 2⟩
def p11b : Task := ⟨false, false, [(tG, 2)], [0], o1, 384 * 195500 + 1386000 * 2⟩
def p20 : Task := ⟨false, false, [(tA, 1)], [0, 0], o2, 384 * 289300 + 1386000 * 2⟩
def p21 : Task := ⟨false, false, [(tA, 2), (tA, 1)], [0, 1], o2, 384 * 289300 + 1386000 * 3⟩
def p21b : Task := ⟨false, false, [(tG, 2), (tA, 1)], [0, 1], o2, 384 * 332700 + 1386000 * 3⟩
def p22b : Task := ⟨false, false, [(tG, 2)], [0, 0], o2, 384 * 376100 + 1386000 * 4⟩
def p30 : Task := ⟨false, false, [(tA, 1)], [0, 0, 0], o3, 384 * 339700 + 1386000 * 3⟩
def p31b : Task := ⟨false, false, [(tG, 2), (tA, 1)], [0, 1, 1], o3, 384 * 383100 + 1386000 * 4⟩
def p32b : Task := ⟨false, false, [(tG, 2), (tA, 1)], [0, 0, 1], o3, 384 * 426500 + 1386000 * 5⟩
def p40 : Task := ⟨false, false, [(tA, 1)], [0, 0, 0, 0], o4, 384 * 390100 + 1386000 * 4⟩
def p41b : Task := ⟨false, false, [(tG, 2), (tA, 1)], [0, 1, 1, 1], o4, 384 * 433500 + 1386000 * 5⟩
def p50 : Task := ⟨false, false, [(tA, 1)], [0, 0, 0, 0, 0], o5, 384 * 440500 + 1386000 * 5⟩
def c100 : Task := ⟨true, true, [], [], o1, 384 * 197149 + 1386000 * 1⟩
def c010b : Task := ⟨true, false, [(tH, 1)], [0], o1, 384 * 190000 + 1386000 * 2⟩
def c011 : Task := ⟨true, false, [(tA, 2)], [0], o1, 384 * 247000 + 1386000 * 4⟩
def c110b : Task := ⟨true, true, [(tH, 1)], [0], o2, 384 * 331000 + 1386000 * 3⟩
def c111 : Task := ⟨true, true, [(tA, 2)], [0], o2, 384 * 396000 + 1386000 * 5⟩
def c020b : Task := ⟨true, false, [(tH, 1)], [0, 0], o2, 384 * 351000 + 1386000 * 4⟩
def c021b : Task := ⟨true, false, [(tA, 2), (tH, 1)], [0, 1], o2, 384 * 406000 + 1386000 * 6⟩
def c022 : Task := ⟨true, false, [(tA, 2)], [0, 0], o2, 384 * 467500 + 1386000 * 8⟩
def c120b : Task := ⟨true, true, [(tH, 1)], [0, 0], o3, 384 * 445200 + 1386000 * 5⟩
def c121 : Task := ⟨true, true, [(tA, 2), (tA, 1)], [0, 1], o3, 384 * 565500 + 1386000 * 7⟩
def c031 : Task := ⟨true, false, [(tA, 2), (tA, 1)], [0, 1, 1], o3, 384 * 581500 + 1386000 * 8⟩
def c130 : Task := ⟨true, true, [(tA, 1)], [0, 0, 0], o4, 384 * 614000 + 1386000 * 7⟩
def c030b : Task := ⟨true, false, [(tH, 1)], [0, 0, 0], o3, 384 * 413600 + 1386000 * 6⟩
def c040 : Task := ⟨true, false, [(tA, 1)], [0, 0, 0, 0], o4, 384 * 640000 + 1386000 * 8⟩

theorem good_of {t : Task} (h1 : ∀ x ∈ t.cl, GoodT x.1 ∧ x.2 ≤ 2) (h2 : (t.cs.all fun c => Nat.blt c t.cl.length) = true)
    (h3 : (t.opts.all fun o => okO ((if t.z then 1 else 0) + t.cs.length) o) = true) : t.good := by
  refine ⟨h1, fun c hc => ?_, fun o ho p hp => ?_⟩
  · have := List.all_eq_true.1 h2 c hc; rwa [Nat.blt_eq] at this
  · have := List.all_eq_true.1 h3 o ho
    rw [okO, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.1 p hp
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1

theorem p10_good : p10.good := good_of (by simp [p10, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p11_good : p11.good := good_of (by simp [p11, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p11b_good : p11b.good := good_of (by simp [p11b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p20_good : p20.good := good_of (by simp [p20, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p21_good : p21.good := good_of (by simp [p21, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p21b_good : p21b.good := good_of (by simp [p21b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p22b_good : p22b.good := good_of (by simp [p22b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p30_good : p30.good := good_of (by simp [p30, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p31b_good : p31b.good := good_of (by simp [p31b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p32b_good : p32b.good := good_of (by simp [p32b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p40_good : p40.good := good_of (by simp [p40, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p41b_good : p41b.good := good_of (by simp [p41b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem p50_good : p50.good := good_of (by simp [p50, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c100_good : c100.good := good_of (by simp [c100, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c010b_good : c010b.good := good_of (by simp [c010b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c011_good : c011.good := good_of (by simp [c011, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c110b_good : c110b.good := good_of (by simp [c110b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c111_good : c111.good := good_of (by simp [c111, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c020b_good : c020b.good := good_of (by simp [c020b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c021b_good : c021b.good := good_of (by simp [c021b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c022_good : c022.good := good_of (by simp [c022, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c120b_good : c120b.good := good_of (by simp [c120b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c121_good : c121.good := good_of (by simp [c121, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c031_good : c031.good := good_of (by simp [c031, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c130_good : c130.good := good_of (by simp [c130, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c030b_good : c030b.good := good_of (by simp [c030b, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem c040_good : c040.good := good_of (by simp [c040, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)

end TangentTurns
