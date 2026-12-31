import TwoHoles.Check

/-!
# The second check, part 2: every ray in at most two bases (the program)

As in 052e, section 4: first the numbers of shared rays of each type `(b, c)` (`b` bases with two, `c` with three shared rays), then the extra neighbours.
The prices are those of the library `HighMultiplicity`; the number `E` of extra pairs is not listed, as both averages are monotone in it.  The rows
`(e, q, c)` of a type: `e` extra neighbours, `q` what is missing from the largest slack of the type, `c` twice the price.
-/

namespace TwoHoles.Check

/-- Type `(0, 2)`. -/
def row02 : List (ℕ × ℕ × ℕ) := [(0, 0, 1244192), (1, 36, 1555240)]
/-- Type `(0, 0)`. -/
def row00 : List (ℕ × ℕ × ℕ) := [(1, 0, 469876), (2, 30, 939750), (3, 60, 1125850), (4, 94, 1244192), (5, 132, 1555240)]
/-- Type `(1, 0)`. -/
def row10 : List (ℕ × ℕ × ℕ) := [(1, 0, 765000), (2, 30, 1091970), (3, 64, 1244192), (4, 102, 1555240)]
/-- Type `(2, 0)`. -/
def row20 : List (ℕ × ℕ × ℕ) := [(0, 0, 622096), (1, 30, 1070000), (2, 64, 1244192), (3, 102, 1555240)]
/-- Type `(0, 1)`. -/
def row01 : List (ℕ × ℕ × ℕ) := [(0, 0, 622096), (1, 28, 933144), (2, 60, 1244192), (3, 96, 1555240)]
/-- Type `(1, 1)`. -/
def row11 : List (ℕ × ℕ × ℕ) := [(0, 0, 933144), (1, 32, 1244192), (2, 68, 1555240)]

/-- All ways to give `m` rays of one type their extra neighbours. -/
def dist (lim : ℕ) (k : ℕ → ℕ → ℕ → Bool) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], m, pen, P, M => Nat.blt 0 m || k pen P M
  | (e, q, c) :: l, m, pen, P, M => allB (m + 1) 0 fun i => seq (pen + i * q) fun pen' => Nat.blt lim pen' ||
      seq (P + i * c) fun P' => seq (M + i * e) fun M' => dist lim k l (m - i) pen' P' M'

/-- The two averages hold: `d` extra neighbours of private rays, `j` private rays with only one. -/
def enB (p w : ℕ) (cyc : Bool) (P M d j : ℕ) : Bool :=
  (20000000 + 258568 * (d + j) + 142000 * j).ble (311048 * d + 517136 * p + P) &&
    (cyc || (500000000 + 127000 * (d + j) + 2414000 * j).ble (7272500 * d + 254000 * p + 17 * P + 16 * (446582 * M + 122963 * w)))

/-- The numbers `(a, b, c)` that are left. -/
def shape (big : Bool) (a b c : ℕ) : Bool := cond big (a.beq 4 && b.beq 1 && c.beq 2) (a.beq 5 && b.beq 0 && c.beq 3)

/-- One system of numbers: impossible, or on the list. -/
def leaf (big : Bool) (p a b c con B M0 pen P M : ℕ) : Bool :=
  seq (B - pen) fun D => seq (D / 14 - (D / 14 + M) % 2) fun ds => seq (2 * b + 6 * c) fun w =>
    cond (Nat.blt ds (2 * p)) (!(enB p w (Nat.ble 7 (b + c)) P M ds (2 * p - ds)))
      (!(enB p w (Nat.ble 7 (b + c)) P M (2 * p - 1) 1) && (!(enB p w (Nat.ble 7 (b + c)) P M ds 0) ||
        (shape big a b c &&
          ((big && con.beq 1) || Nat.blt ((D - cond big 7 5) / 14) (2 * p) || !(enB p w (Nat.ble 7 (b + c)) P M ((D - cond big 7 5) / 14) 0)) &&
          (!(enB p w (Nat.ble 7 (b + c)) P M ds 1) || (big && con.beq 1 && M.beq 4 && M0.beq 0 && !(enB p w (Nat.ble 7 (b + c)) P M ds 2))))))

/-- The numbers of rays of each type can occur. -/
def okB (h n02 n00 n10 n20 n01 n11 : ℕ) : Bool :=
  seq ((n10 + 2 * n20 + n11) / 2) fun b => seq ((n01 + n11 + 2 * n02) / 3) fun c =>
    (n10 + 2 * n20 + n11).beq (2 * b) && (n01 + n11 + 2 * n02).beq (3 * c) && (2 * h).ble (12 + b + 2 * c) &&
    (4 * (n20 + n11 + n02) ^ 2).ble ((b + c) ^ 2 * (b + c - 1)) && (4 * n02 ^ 2).ble (c ^ 2 * (c - 1)) &&
    !((b + c).beq 5 && (n20 + n11 + n02).beq 5)

/-- All systems with given numbers of rays of each type. -/
def prof (big : Bool) (h p K n02 n00 n10 n20 n01 n11 : ℕ) : Bool :=
  !(okB h n02 n00 n10 n20 n01 n11) ||
    seq ((n10 + 2 * n20 + n11) / 2) fun b => seq ((n01 + n11 + 2 * n02) / 3) fun c => seq (2 * h - 2 * b - 3 * c) fun a =>
    seq (K - (68 * n02 + 94 * n00 + 97 * n10 + 70 * n20 + 68 * n01 + 69 * n11)) fun B => seq (B - 14 * p) fun lim =>
    dist lim (fun e0 P0 M0 => dist lim (fun e1 P1 M1 => dist lim (fun e2 P2 M2 => dist lim (fun e3 P3 M3 => dist lim (fun e4 P4 M4 =>
      dist lim (fun pen P M => leaf big p a b c n02 B M0 pen P M) row11 n11 e4 P4 M4) row01 n01 e3 P3 M3) row20 n20 e2 P2 M2) row10 n10 e1 P1 M1)
      row00 n00 e0 P0 M0) row02 n02 0 0 0

/-- All systems with given numbers of rays of types `(0, 2)` and `(0, 0)`. -/
def second (big : Bool) (h p K n02 n00 : ℕ) : Bool :=
  allB (h - n02 - n00 + 1) 0 fun n10 => allB (h - n02 - n00 - n10 + 1) 0 fun n20 => allB (h - n02 - n00 - n10 - n20 + 1) 0 fun n01 =>
    prof big h p K n02 n00 n10 n20 n01 (h - n02 - n00 - n10 - n20 - n01)

end TwoHoles.Check
