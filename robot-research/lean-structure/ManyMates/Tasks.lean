import ManyMates.Bridge

/-!
# The problems for the centres with several centre mates

`t a b m q`: a centre with `a` and `b` centre mates in its bases and `m` extra neighbours, `q` of them centres; `u`, `v` at the end:
the mate in the second base at `α`, at `α + 90°`.  `cap` is 384 times the bound, and `1386000` times the number of the terms `j`
more, since the tables are for `j - j(0)`, and `384 · 3000 · 77/64 = 1386000`.
-/

namespace ManyMates

open TurnsHarmonic TangentTurns

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-- The matchings of `n` points without a pair among the first `a`, in the order of `num/gen47o.cpp`. -/
def q31 : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(0, 2)], [(1, 2)]]
def q32 : List (List (ℕ × ℕ)) := [[], [(0, 2)], [(1, 2)]]
def q41 : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(0, 2)], [(0, 3)], [(1, 2)], [(1, 3)], [(2, 3)], [(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]
def q42 : List (List (ℕ × ℕ)) := [[], [(0, 2)], [(0, 3)], [(1, 2)], [(1, 3)], [(2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]

def t2010 : ManyMates.Task := ⟨2, 0, true, false, [(tH, 1)], [0], q32, 384 * 425350 + 1386000 * 4⟩
def t2011 : ManyMates.Task := ⟨2, 0, true, true, [(TurnsHarmonic.tA, 2)], [0], q32, 384 * 474000 + 1386000 * 6⟩
def t2020 : ManyMates.Task := ⟨2, 0, true, true, [(TurnsHarmonic.tA, 1)], [0, 0], q42, 384 * 608180 + 1386000 * 6⟩
def t1110u : ManyMates.Task := ⟨1, 1, true, false, [(tH, 1)], [0], q31, 384 * 485000 + 1386000 * 4⟩
def t1110v : ManyMates.Task := ⟨1, 2, true, false, [(tH, 1)], [0], q31, 384 * 485000 + 1386000 * 4⟩
def t1111u : ManyMates.Task := ⟨1, 1, true, true, [(TurnsHarmonic.tA, 2)], [0], q31, 384 * 540000 + 1386000 * 6⟩
def t1111v : ManyMates.Task := ⟨1, 2, true, true, [(TurnsHarmonic.tA, 2)], [0], q31, 384 * 540000 + 1386000 * 6⟩
def t2110u : ManyMates.Task := ⟨2, 1, true, true, [(TurnsHarmonic.tA, 1)], [0], q42, 384 * 604000 + 1386000 * 5⟩
def t2110v : ManyMates.Task := ⟨2, 2, true, true, [(TurnsHarmonic.tA, 1)], [0], q42, 384 * 604000 + 1386000 * 5⟩
def t1120u : ManyMates.Task := ⟨1, 1, true, true, [(TurnsHarmonic.tA, 1)], [0, 0], q41, 384 * 596900 + 1386000 * 6⟩
def t1120v : ManyMates.Task := ⟨1, 2, true, true, [(TurnsHarmonic.tA, 1)], [0, 0], q41, 384 * 596900 + 1386000 * 6⟩
def t1030 : ManyMates.Task := ⟨1, 0, true, true, [(TurnsHarmonic.tA, 1)], [0, 0, 0], q41, 384 * 607160 + 1386000 * 7⟩

theorem good_of' {t : ManyMates.Task} (h0 : Nat.ble t.sd 2 = true) (h1 : ∀ x ∈ t.cl, GoodT x.1 ∧ x.2 ≤ 2)
    (h2 : (t.cs.all fun c => Nat.blt c t.cl.length) = true) (h3 : (t.opts.all fun o => okO (nf t.a t.sd + t.cs.length) o) = true) :
    t.good := by
  refine ⟨Nat.le_of_ble_eq_true h0, h1, fun c hc => ?_, fun o ho p hp => ?_⟩
  · have := List.all_eq_true.1 h2 c hc; rwa [Nat.blt_eq] at this
  · have := List.all_eq_true.1 h3 o ho
    rw [okO, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.1 p hp
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1

theorem t2010_good : t2010.good := good_of' (by decide +kernel) (by simp [t2010, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem t2011_good : t2011.good := good_of' (by decide +kernel) (by simp [t2011, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem t2020_good : t2020.good := good_of' (by decide +kernel) (by simp [t2020, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem t1110u_good : t1110u.good := good_of' (by decide +kernel) (by simp [t1110u, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem t1110v_good : t1110v.good := good_of' (by decide +kernel) (by simp [t1110v, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem t1111u_good : t1111u.good := good_of' (by decide +kernel) (by simp [t1111u, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem t1111v_good : t1111v.good := good_of' (by decide +kernel) (by simp [t1111v, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem t2110u_good : t2110u.good := good_of' (by decide +kernel) (by simp [t2110u, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem t2110v_good : t2110v.good := good_of' (by decide +kernel) (by simp [t2110v, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem t1120u_good : t1120u.good := good_of' (by decide +kernel) (by simp [t1120u, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem t1120v_good : t1120v.good := good_of' (by decide +kernel) (by simp [t1120v, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)
theorem t1030_good : t1030.good := good_of' (by decide +kernel) (by simp [t1030, good_A, good_B, good_D]) (by decide +kernel) (by decide +kernel)

end ManyMates
