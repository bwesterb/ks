import Linear.Sound
import Interval.Examples

/-!
# Controls

* `ck_passes`: no certificate whatever makes the checker reject Conway-Kochen;
* `good` is accepted, four changed versions are refused;
* `sharp`: the bound 2 of RING5 is attained when rays coincide; `below`: five different rays with sum above 19/10.
-/

open scoped InnerProductSpace

namespace Linear

open TriangleRules Interval

theorem ck_passes (C : List Line) : check Interval.ck C = false := by
  by_contra h
  exact linearSoundEmb _ C (by simpa using h) ck_embeddable

def gr : Ring.Graph := ⟨29, [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (3, 5), (5, 6), (5, 7), (6, 7), (5, 8), (5, 9), (8, 9), (0, 10), (5, 11), (10, 11), (10, 12), (11, 12), (10, 13), (9, 14), (10, 14), (13, 14), (6, 15), (3, 16), (14, 16), (15, 16), (8, 17), (15, 17), (16, 17), (2, 18), (13, 18), (15, 18), (4, 19), (9, 19), (12, 19), (15, 19), (18, 19), (13, 20), (1, 21), (11, 21), (15, 21), (20, 21), (7, 22), (20, 22), (21, 22), (9, 23), (22, 23), (1, 24), (6, 24), (12, 24), (23, 24), (4, 25), (13, 25), (17, 25), (23, 25), (24, 25), (4, 26), (7, 26), (14, 26), (15, 27), (23, 27), (26, 27), (2, 28), (12, 28), (20, 28), (26, 28), (27, 28)]⟩
/-- `gr` without one right angle. -/
def gr' : Ring.Graph := ⟨29, [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 5), (5, 6), (5, 7), (6, 7), (5, 8), (5, 9), (8, 9), (0, 10), (5, 11), (10, 11), (10, 12), (11, 12), (10, 13), (9, 14), (10, 14), (13, 14), (6, 15), (3, 16), (14, 16), (15, 16), (8, 17), (15, 17), (16, 17), (2, 18), (13, 18), (15, 18), (4, 19), (9, 19), (12, 19), (15, 19), (18, 19), (13, 20), (1, 21), (11, 21), (15, 21), (20, 21), (7, 22), (20, 22), (21, 22), (9, 23), (22, 23), (1, 24), (6, 24), (12, 24), (23, 24), (4, 25), (13, 25), (17, 25), (23, 25), (24, 25), (4, 26), (7, 26), (14, 26), (15, 27), (23, 27), (26, 27), (2, 28), (12, 28), (20, 28), (26, 28), (27, 28)]⟩

theorem good : check gr [.row 3 15 18 19 (-1), .row 4 15 18 19 (-1), .row 13 15 18 19 (-1), .row 14 15 18 19 (-1), .row 16 0 3 4 (-1), .row 16 10 13 14 (-1), .row 16 15 18 19 (-1), .edge 16 0 10 1, .row 18 0 1 2 (-1), .row 18 0 3 4 1, .edge 18 1 21 1, .row 19 10 11 12 (-1), .row 19 10 13 14 1, .edge 19 11 21 1, .row 21 15 18 19 (-1), .ring 3 4 19 15 16 1, .ring 13 14 16 15 18 1] = true := by decide +kernel
/-- two neighbours of a ring exchanged -/
theorem bad_ring : check gr [.row 3 15 18 19 (-1), .row 4 15 18 19 (-1), .row 13 15 18 19 (-1), .row 14 15 18 19 (-1), .row 16 0 3 4 (-1), .row 16 10 13 14 (-1), .row 16 15 18 19 (-1), .edge 16 0 10 1, .row 18 0 1 2 (-1), .row 18 0 3 4 1, .edge 18 1 21 1, .row 19 10 11 12 (-1), .row 19 10 13 14 1, .edge 19 11 21 1, .row 21 15 18 19 (-1), .ring 4 3 19 15 16 1, .ring 13 14 16 15 18 1] = false := by decide +kernel
/-- one multiplier of a ring larger by 1 -/
theorem bad_mult : check gr [.row 3 15 18 19 (-1), .row 4 15 18 19 (-1), .row 13 15 18 19 (-1), .row 14 15 18 19 (-1), .row 16 0 3 4 (-1), .row 16 10 13 14 (-1), .row 16 15 18 19 (-1), .edge 16 0 10 1, .row 18 0 1 2 (-1), .row 18 0 3 4 1, .edge 18 1 21 1, .row 19 10 11 12 (-1), .row 19 10 13 14 1, .edge 19 11 21 1, .row 21 15 18 19 (-1), .ring 3 4 19 15 16 2, .ring 13 14 16 15 18 1] = false := by decide +kernel
/-- one multiplier of a base smaller by 1 -/
theorem bad_row : check gr [.row 3 15 18 19 (-2), .row 4 15 18 19 (-1), .row 13 15 18 19 (-1), .row 14 15 18 19 (-1), .row 16 0 3 4 (-1), .row 16 10 13 14 (-1), .row 16 15 18 19 (-1), .edge 16 0 10 1, .row 18 0 1 2 (-1), .row 18 0 3 4 1, .edge 18 1 21 1, .row 19 10 11 12 (-1), .row 19 10 13 14 1, .edge 19 11 21 1, .row 21 15 18 19 (-1), .ring 3 4 19 15 16 1, .ring 13 14 16 15 18 1] = false := by decide +kernel
/-- one right angle missing -/
theorem bad_graph : check gr' [.row 3 15 18 19 (-1), .row 4 15 18 19 (-1), .row 13 15 18 19 (-1), .row 14 15 18 19 (-1), .row 16 0 3 4 (-1), .row 16 10 13 14 (-1), .row 16 15 18 19 (-1), .edge 16 0 10 1, .row 18 0 1 2 (-1), .row 18 0 3 4 1, .edge 18 1 21 1, .row 19 10 11 12 (-1), .row 19 10 13 14 1, .edge 19 11 21 1, .row 21 15 18 19 (-1), .ring 3 4 19 15 16 1, .ring 13 14 16 15 18 1] = false := by decide +kernel
/-- an empty certificate -/
theorem bad_empty : check gr [] = false := by decide +kernel

/-- The bound 2 is attained: rays x, y, x, y, z (coinciding lines). -/
theorem sharp : let r := fun i => toE i
    csq (r (1,0,0)) (r (1,0,0)) + csq (r (0,1,0)) (r (0,1,0)) + csq (r (1,0,0)) (r (0,0,1))
      + csq (r (0,1,0)) (r (1,0,0)) + csq (r (0,0,1)) (r (0,1,0)) = 2 := by
  simp only [csq_toE]; norm_num [dotZ]

/-- Five different lines: the sum is above 19/10, so 2 cannot be replaced by 19/10. -/
theorem below : let r := fun i => toE i
    19 / 10 < csq (r (1,0,0)) (r (1,1,1)) + csq (r (0,1,-1)) (r (1,-1,0)) + csq (r (1,1,1)) (r (0,0,1))
      + csq (r (1,-1,0)) (r (1,0,0)) + csq (r (0,0,1)) (r (0,1,-1)) := by
  simp only [csq_toE]; norm_num [dotZ]

end Linear
