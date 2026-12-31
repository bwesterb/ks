import EssentialBases.Rows

/-!
# The two patterns of the equality case, and three certificates

Written by `dev/genpat.py`.  Rays are numbered base by base.  In `G` the entry `(i, x, y)` says that the projections of the rays
`x`, `y` on the plane number `i` are parallel or orthogonal (`vᵢ(x) = vᵢ(y)`); `Coordinates.lean` turns these lists into coordinates.
For six side bases the clauses alone are not enough; three more sets of equalities exclude each other, by linear arithmetic
and one comparison of two equations `exp u + exp w = 1`.
-/

open TwelveInterior SixSearch

namespace EssentialBases.Srch

/-- Three triples with the octant words `012, 013, 023` and three side bases with the edges `23, 13, 12`; two lists of
equalities (mirror images). -/
def cubicP : Pt := ⟨662408484, 15,
  [([0, 1, 2], 0), ([3, 4, 5], 0), ([6, 7, 8], 0), ([9, 10], 1), ([11, 12], 2), ([13, 14], 3)],
  [[(1, 0, 6), (1, 0, 11), (1, 0, 5), (1, 0, 14), (1, 3, 13), (1, 3, 7), (1, 3, 12), (1, 4, 8), (1, 2, 10), (1, 2, 9), (2, 6, 3), (2, 6, 14), (2, 6, 1), (2, 6, 10), (2, 0, 9), (2, 0, 5), (2, 0, 13), (2, 2, 4), (2, 8, 11), (2, 8, 12), (3, 3, 0), (3, 3, 10), (3, 3, 7), (3, 3, 11), (3, 6, 12), (3, 6, 1), (3, 6, 9), (3, 8, 2), (3, 4, 14), (3, 4, 13)],
    [(1, 3, 6), (1, 3, 13), (1, 3, 2), (1, 3, 12), (1, 0, 11), (1, 0, 8), (1, 0, 14), (1, 1, 7), (1, 5, 9), (1, 5, 10), (3, 6, 0), (3, 6, 12), (3, 6, 4), (3, 6, 9), (3, 3, 10), (3, 3, 2), (3, 3, 11), (3, 5, 1), (3, 7, 13), (3, 7, 14), (2, 0, 3), (2, 0, 9), (2, 0, 8), (2, 0, 13), (2, 6, 14), (2, 6, 4), (2, 6, 10), (2, 7, 5), (2, 1, 12), (2, 1, 11)]]⟩

/-- Six side bases, one for every edge `01, 23, 02, 13, 03, 12`; one list of equalities. -/
def peresP : Pt := ⟨10279140, 12,
  [([0, 1], 1), ([2, 3], 1), ([4, 5], 2), ([6, 7], 2), ([8, 9], 3), ([10, 11], 3)],
  [[(1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 8, 10), (1, 8, 5), (1, 8, 7), (1, 4, 6), (1, 4, 11), (1, 4, 9), (2, 4, 6), (2, 4, 5), (2, 4, 7), (2, 0, 10), (2, 0, 2), (2, 0, 9), (2, 8, 1), (2, 8, 11), (2, 8, 3), (3, 8, 10), (3, 8, 11), (3, 8, 9), (3, 4, 1), (3, 4, 2), (3, 4, 7), (3, 0, 6), (3, 0, 5), (3, 0, 3)]]⟩

variable {p : ℕ → ℝ × ℝ}

/-- Certificate 0. -/
def cert0 : List ℕ :=
  [neg (aP 2 3), neg (aP 6 7), neg (aQ 1 6 9), neg (aQ 2 2 9), neg (aQ 2 3 11), neg (aQ 2 7 11), neg (aQ 3 2 7), neg (aQ 3 3 5), neg (aQ 3 5 9), neg (aQ 3 6 9)]

lemma cert0_true (hp : World peresP.old p) : Tr p cert0 := by
  refine tr_neg (hP (by omega) (by omega)) fun h0 =>
    tr_neg (hP (by omega) (by omega)) fun h1 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h2 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h3 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h4 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h5 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h6 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h7 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h8 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h9 => ?_
  exfalso
  have n0 := perp_neg hp h0 (d := 1) (by decide)
  have e0 := perp_exp hp h0 (d := 1) (by decide)
  have n1 := perp_neg hp h1 (d := 2) (by decide)
  have e1 := perp_exp hp h1 (d := 2) (by decide)
  have g2 := (eqv_iff hp).1 h2
  have g3 := (eqv_iff hp).1 h3
  have g4 := (eqv_iff hp).1 h4
  have g5 := (eqv_iff hp).1 h5
  have g6 := (eqv_iff hp).1 h6
  have g7 := (eqv_iff hp).1 h7
  have g8 := (eqv_iff hp).1 h8
  have g9 := (eqv_iff hp).1 h9
  simp only [cyc, Nat.reduceMod, Nat.reduceAdd] at n0 e0 n1 e1
  replace g2 : lg 1 (p 6) = -lg 1 (p 9) := by
    rw [show Nat.mul 2 6 = 2 * 6 from rfl, slg_two, show par peresP.old.C 1 6 9 = 2 * 9 + 1 from by decide, slg_two'] at g2; exact g2
  replace g3 : lg 2 (p 2) = -lg 2 (p 9) := by
    rw [show Nat.mul 2 2 = 2 * 2 from rfl, slg_two, show par peresP.old.C 2 2 9 = 2 * 9 + 1 from by decide, slg_two'] at g3; exact g3
  replace g4 : lg 2 (p 3) = -lg 2 (p 11) := by
    rw [show Nat.mul 2 3 = 2 * 3 from rfl, slg_two, show par peresP.old.C 2 3 11 = 2 * 11 + 1 from by decide, slg_two'] at g4; exact g4
  replace g5 : lg 2 (p 7) = -lg 2 (p 11) := by
    rw [show Nat.mul 2 7 = 2 * 7 from rfl, slg_two, show par peresP.old.C 2 7 11 = 2 * 11 + 1 from by decide, slg_two'] at g5; exact g5
  replace g6 : lg 3 (p 2) = -lg 3 (p 7) := by
    rw [show Nat.mul 2 2 = 2 * 2 from rfl, slg_two, show par peresP.old.C 3 2 7 = 2 * 7 + 1 from by decide, slg_two'] at g6; exact g6
  replace g7 : lg 3 (p 3) = -lg 3 (p 5) := by
    rw [show Nat.mul 2 3 = 2 * 3 from rfl, slg_two, show par peresP.old.C 3 3 5 = 2 * 5 + 1 from by decide, slg_two'] at g7; exact g7
  replace g8 : lg 3 (p 5) = -lg 3 (p 9) := by
    rw [show Nat.mul 2 5 = 2 * 5 from rfl, slg_two, show par peresP.old.C 3 5 9 = 2 * 9 + 1 from by decide, slg_two'] at g8; exact g8
  replace g9 : lg 3 (p 6) = -lg 3 (p 9) := by
    rw [show Nat.mul 2 6 = 2 * 6 from rfl, slg_two, show par peresP.old.C 3 6 9 = 2 * 9 + 1 from by decide, slg_two'] at g9; exact g9
  have s2 := lg_sum (p 2)
  have s3 := lg_sum (p 3)
  have s5 := lg_sum (p 5)
  have s6 := lg_sum (p 6)
  have s7 := lg_sum (p 7)
  have s9 := lg_sum (p 9)
  have s11 := lg_sum (p 11)
  have a1 : -lg 1 (p 6) - lg 1 (p 7) < lg 2 (p 2) + lg 2 (p 3) := by
    by_contra hc; push Not at hc; clear e1 e0; linarith
  have a2 : lg 3 (p 6) + lg 3 (p 7) ≤ -lg 3 (p 2) - lg 3 (p 3) := by
    by_contra hc; push Not at hc; clear a1 e1 e0; linarith
  have b1 := Real.exp_lt_exp.2 a1
  have b2 := Real.exp_le_exp.2 a2
  linarith

/-- Certificate 1. -/
def cert1 : List ℕ :=
  [neg (aP 2 3), neg (aP 10 11), neg (aQ 1 2 6), neg (aQ 1 5 10), neg (aQ 1 6 11), neg (aQ 2 1 5), neg (aQ 2 1 11), neg (aQ 2 2 10), neg (aQ 2 3 5), neg (aQ 3 3 5)]

lemma cert1_true (hp : World peresP.old p) : Tr p cert1 := by
  refine tr_neg (hP (by omega) (by omega)) fun h0 =>
    tr_neg (hP (by omega) (by omega)) fun h1 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h2 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h3 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h4 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h5 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h6 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h7 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h8 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h9 => ?_
  exfalso
  have n0 := perp_neg hp h0 (d := 1) (by decide)
  have e0 := perp_exp hp h0 (d := 1) (by decide)
  have n1 := perp_neg hp h1 (d := 3) (by decide)
  have e1 := perp_exp hp h1 (d := 3) (by decide)
  have g2 := (eqv_iff hp).1 h2
  have g3 := (eqv_iff hp).1 h3
  have g4 := (eqv_iff hp).1 h4
  have g5 := (eqv_iff hp).1 h5
  have g6 := (eqv_iff hp).1 h6
  have g7 := (eqv_iff hp).1 h7
  have g8 := (eqv_iff hp).1 h8
  have g9 := (eqv_iff hp).1 h9
  simp only [cyc, Nat.reduceMod, Nat.reduceAdd] at n0 e0 n1 e1
  replace g2 : lg 1 (p 2) = -lg 1 (p 6) := by
    rw [show Nat.mul 2 2 = 2 * 2 from rfl, slg_two, show par peresP.old.C 1 2 6 = 2 * 6 + 1 from by decide, slg_two'] at g2; exact g2
  replace g3 : lg 1 (p 5) = -lg 1 (p 10) := by
    rw [show Nat.mul 2 5 = 2 * 5 from rfl, slg_two, show par peresP.old.C 1 5 10 = 2 * 10 + 1 from by decide, slg_two'] at g3; exact g3
  replace g4 : lg 1 (p 6) = -lg 1 (p 11) := by
    rw [show Nat.mul 2 6 = 2 * 6 from rfl, slg_two, show par peresP.old.C 1 6 11 = 2 * 11 + 1 from by decide, slg_two'] at g4; exact g4
  replace g5 : lg 2 (p 1) = -lg 2 (p 5) := by
    rw [show Nat.mul 2 1 = 2 * 1 from rfl, slg_two, show par peresP.old.C 2 1 5 = 2 * 5 + 1 from by decide, slg_two'] at g5; exact g5
  replace g6 : lg 2 (p 1) = -lg 2 (p 11) := by
    rw [show Nat.mul 2 1 = 2 * 1 from rfl, slg_two, show par peresP.old.C 2 1 11 = 2 * 11 + 1 from by decide, slg_two'] at g6; exact g6
  replace g7 : lg 2 (p 2) = -lg 2 (p 10) := by
    rw [show Nat.mul 2 2 = 2 * 2 from rfl, slg_two, show par peresP.old.C 2 2 10 = 2 * 10 + 1 from by decide, slg_two'] at g7; exact g7
  replace g8 : lg 2 (p 3) = -lg 2 (p 5) := by
    rw [show Nat.mul 2 3 = 2 * 3 from rfl, slg_two, show par peresP.old.C 2 3 5 = 2 * 5 + 1 from by decide, slg_two'] at g8; exact g8
  replace g9 : lg 3 (p 3) = -lg 3 (p 5) := by
    rw [show Nat.mul 2 3 = 2 * 3 from rfl, slg_two, show par peresP.old.C 3 3 5 = 2 * 5 + 1 from by decide, slg_two'] at g9; exact g9
  have s1 := lg_sum (p 1)
  have s2 := lg_sum (p 2)
  have s3 := lg_sum (p 3)
  have s5 := lg_sum (p 5)
  have s6 := lg_sum (p 6)
  have s10 := lg_sum (p 10)
  have s11 := lg_sum (p 11)
  have a1 : -lg 3 (p 2) - lg 3 (p 3) < lg 1 (p 10) + lg 1 (p 11) := by
    by_contra hc; push Not at hc; clear e0 e1; linarith
  have a2 : lg 2 (p 2) + lg 2 (p 3) ≤ -lg 2 (p 10) - lg 2 (p 11) := by
    by_contra hc; push Not at hc; clear a1 e0 e1; linarith
  have b1 := Real.exp_lt_exp.2 a1
  have b2 := Real.exp_le_exp.2 a2
  linarith

/-- Certificate 2. -/
def cert2 : List ℕ :=
  [neg (aP 0 1), neg (aP 4 5), neg (aQ 1 0 11), neg (aQ 1 4 11), neg (aQ 1 5 8), neg (aQ 2 1 8), neg (aQ 3 0 5), neg (aQ 3 1 8), neg (aQ 3 2 4), neg (aQ 3 2 8)]

lemma cert2_true (hp : World peresP.old p) : Tr p cert2 := by
  refine tr_neg (hP (by omega) (by omega)) fun h0 =>
    tr_neg (hP (by omega) (by omega)) fun h1 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h2 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h3 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h4 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h5 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h6 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h7 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h8 =>
    tr_neg (hQ (by omega) (by omega) (by omega)) fun h9 => ?_
  exfalso
  have n0 := perp_neg hp h0 (d := 1) (by decide)
  have e0 := perp_exp hp h0 (d := 1) (by decide)
  have n1 := perp_neg hp h1 (d := 2) (by decide)
  have e1 := perp_exp hp h1 (d := 2) (by decide)
  have g2 := (eqv_iff hp).1 h2
  have g3 := (eqv_iff hp).1 h3
  have g4 := (eqv_iff hp).1 h4
  have g5 := (eqv_iff hp).1 h5
  have g6 := (eqv_iff hp).1 h6
  have g7 := (eqv_iff hp).1 h7
  have g8 := (eqv_iff hp).1 h8
  have g9 := (eqv_iff hp).1 h9
  simp only [cyc, Nat.reduceMod, Nat.reduceAdd] at n0 e0 n1 e1
  replace g2 : lg 1 (p 0) = -lg 1 (p 11) := by
    rw [show Nat.mul 2 0 = 2 * 0 from rfl, slg_two, show par peresP.old.C 1 0 11 = 2 * 11 + 1 from by decide, slg_two'] at g2; exact g2
  replace g3 : lg 1 (p 4) = -lg 1 (p 11) := by
    rw [show Nat.mul 2 4 = 2 * 4 from rfl, slg_two, show par peresP.old.C 1 4 11 = 2 * 11 + 1 from by decide, slg_two'] at g3; exact g3
  replace g4 : lg 1 (p 5) = -lg 1 (p 8) := by
    rw [show Nat.mul 2 5 = 2 * 5 from rfl, slg_two, show par peresP.old.C 1 5 8 = 2 * 8 + 1 from by decide, slg_two'] at g4; exact g4
  replace g5 : lg 2 (p 1) = -lg 2 (p 8) := by
    rw [show Nat.mul 2 1 = 2 * 1 from rfl, slg_two, show par peresP.old.C 2 1 8 = 2 * 8 + 1 from by decide, slg_two'] at g5; exact g5
  replace g6 : lg 3 (p 0) = -lg 3 (p 5) := by
    rw [show Nat.mul 2 0 = 2 * 0 from rfl, slg_two, show par peresP.old.C 3 0 5 = 2 * 5 + 1 from by decide, slg_two'] at g6; exact g6
  replace g7 : lg 3 (p 1) = -lg 3 (p 8) := by
    rw [show Nat.mul 2 1 = 2 * 1 from rfl, slg_two, show par peresP.old.C 3 1 8 = 2 * 8 + 1 from by decide, slg_two'] at g7; exact g7
  replace g8 : lg 3 (p 2) = -lg 3 (p 4) := by
    rw [show Nat.mul 2 2 = 2 * 2 from rfl, slg_two, show par peresP.old.C 3 2 4 = 2 * 4 + 1 from by decide, slg_two'] at g8; exact g8
  replace g9 : lg 3 (p 2) = -lg 3 (p 8) := by
    rw [show Nat.mul 2 2 = 2 * 2 from rfl, slg_two, show par peresP.old.C 3 2 8 = 2 * 8 + 1 from by decide, slg_two'] at g9; exact g9
  have s0 := lg_sum (p 0)
  have s1 := lg_sum (p 1)
  have s2 := lg_sum (p 2)
  have s4 := lg_sum (p 4)
  have s5 := lg_sum (p 5)
  have s8 := lg_sum (p 8)
  have s11 := lg_sum (p 11)
  have a1 : lg 2 (p 0) + lg 2 (p 1) < -lg 1 (p 4) - lg 1 (p 5) := by
    by_contra hc; push Not at hc; clear e0 e1; linarith
  have a2 : -lg 3 (p 0) - lg 3 (p 1) ≤ lg 3 (p 4) + lg 3 (p 5) := by
    by_contra hc; push Not at hc; clear a1 e0 e1; linarith
  have b1 := Real.exp_lt_exp.2 a1
  have b2 := Real.exp_le_exp.2 a2
  linarith

/-- The certificates by number. -/
def certL : ℕ → List ℕ
  | 0 => cert0
  | 1 => cert1
  | 2 => cert2
  | _ => []

lemma certL_true (hp : World peresP.old p) (n : ℕ) (hn : n < 3) : Tr p (certL n) := by
  interval_cases n
  · exact cert0_true hp
  · exact cert1_true hp
  · exact cert2_true hp

end EssentialBases.Srch
