import Mathlib.Data.Nat.Bitwise

/-! # Tables for `CaseExample.lean` (written by work/gen_case.py) -/

namespace TenDetermine.CaseExample

/-- The whole graph: bit `j` of number `i` says that `i` and `j` are joined; the first 9 vertices are those of `R`. -/
def tX : List ℕ := [14, 3145797, 264323, 49, 50331752, 1688, 110866, 12730660, 67633344, 67118112, 35360, 267268, 8398912, 21056, 1187968, 4260928, 426048, 16859264, 591876, 68419840, 2637826, 22020098, 10518656, 37752960, 35782672, 92274704, 34079488]
/-- The normals and the mates of the eighteen outside vertices. -/
def tH : List ℕ := [5, 5, 2, 6, 6, 7, 6, 6, 7, 2, 8, 1, 1, 7, 7, 4, 4, 8]
def tM : List ℕ := [1, 0, 9, 4, 3, 8, 7, 6, 5, 2, 17, 12, 11, 14, 13, 16, 15, 10]
/-- For each vertex of `R` the 1s of a colouring of `R` in which it is 1. -/
def tC : List ℕ := [33, 34, 36, 12, 20, 36, 100, 146, 292]

end TenDetermine.CaseExample
