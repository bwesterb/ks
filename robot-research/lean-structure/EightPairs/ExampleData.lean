import Mathlib.Data.Nat.Bitwise

/-! # Tables for `Examples.lean` (written by work/gen_examples.py) -/

namespace EightPairs.Examples

/-- The whole graph: bit `j` of number `i` says that `i` and `j` are joined; the first 12 vertices are those of `R`. -/
def goodX : List ℕ := [30, 201326693, 10487811, 401, 17302537, 1602, 327970, 1182472, 37748936, 3232, 12848, 49796, 142746624, 283648, 67151872,
  4278272, 426048, 1118336, 598080, 152305680, 2752640, 13631492, 35684608, 18878468, 42467344, 88080640, 167788546, 67637250]
/-- The normals and the mates of the sixteen outside vertices. -/
def goodH : List ℕ := [10, 10, 11, 11, 6, 7, 6, 4, 7, 2, 8, 2, 4, 8, 1, 1]
def goodM : List ℕ := [1, 0, 3, 2, 6, 8, 4, 12, 5, 11, 13, 9, 7, 10, 15, 14]
/-- For each vertex of `R` the 1s of a colouring of `R` in which it is 1. -/
def goodC : List ℕ := [1217, 786, 180, 588, 180, 180, 588, 180, 786, 588, 3082, 3082]


/-- The whole graph: bit `j` of number `i` says that `i` and `j` are joined; the first 8 vertices are those of `R`. -/
def nearX : List ℕ := [12432, 6291616, 295104, 8522752, 1572993, 65922, 17028, 119, 70176, 17728, 2099720, 37896, 10497, 8409089, 1057344, 329732,
  164128, 8978440, 2654212, 1441808, 4734992, 4457474, 11534338, 4333576]
/-- The normals and the mates of the sixteen outside vertices. -/
def nearH : List ℕ := [5, 6, 3, 3, 0, 0, 6, 2, 5, 3, 2, 4, 4, 1, 1, 3]
def nearM : List ℕ := [8, 6, 3, 2, 5, 4, 1, 10, 0, 15, 7, 12, 11, 14, 13, 9]
/-- For each vertex of `R` the 1s of a colouring of `R` in which it is 1. -/
def nearC : List ℕ := [97, 82, 52, 136, 112, 112, 112, 128]
/-- Signs that fit: bit `j` of number `i` says that the inner product of `i` and `j` is negative. -/
def nearS : List ℕ := [8028780, 1618524, 225555, 1360179, 6751022, 194649, 6622499, 5090304, 5546076, 1024019, 1335488, 4325600, 589862, 1181606,
  1016876, 3163051, 3691220, 2386485, 1198040, 2183811, 369931, 753745, 2513, 0]


end EightPairs.Examples
