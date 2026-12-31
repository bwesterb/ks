import ExcludedRows.LeafData
import Mathlib.Tactic

/-!
# The check on the square of the two parameters of the ring (056t, section 5)

`t_i` the squared cosines of the ring, `t_0`, `t_1` in a square `[u, u+1] × [v, v+1]` of side `2^-d`.  `bounds`: the bounds for all five, in units of `2^-20`.  `Gl`: a lower bound for
`G = F + F²/3`, `F = (1 - 2 t)²`.  `chainLow`: a lower bound for `8 H`.  A row `r` fails on a square if `W` is larger than `r.R1`, or `17 W + 8 H + …` larger than `r.R2`.
-/

namespace ExcludedRows

def Sc : ℕ := 2 ^ 20

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

def bounds (d u v : ℕ) : List (ℕ × ℕ) :=
  let n := 2 ^ d
  [(u * Sc / n, cdiv ((u + 1) * Sc) n), (v * Sc / n, cdiv ((v + 1) * Sc) n),
   (v * (n - (u + 1)) * Sc / (v * (n - (u + 1)) + (u + 1) * n), cdiv ((v + 1) * (n - u) * Sc) ((v + 1) * (n - u) + u * n)),
   ((n - (u + 1)) * (n - (v + 1)) * Sc / n ^ 2, cdiv ((n - u) * (n - v) * Sc) (n ^ 2)),
   (u * (n - (v + 1)) * Sc / (u * (n - (v + 1)) + (v + 1) * n), cdiv ((u + 1) * (n - v) * Sc) ((u + 1) * (n - v) + v * n))]

/-- `|1 - 2 t|` from below and above. -/
def mlo (b : ℕ × ℕ) : ℕ := max (Sc - 2 * b.2) (2 * b.1 - Sc)
def mhi (b : ℕ × ℕ) : ℕ := max (max (Sc - 2 * b.1) (2 * b.1 - Sc)) (max (Sc - 2 * b.2) (2 * b.2 - Sc))

def Gl (b : ℕ × ℕ) : ℕ := (3 * mlo b ^ 2 * Sc ^ 2 + mlo b ^ 4) / (3 * Sc ^ 3)

/-- How many entries at the start satisfy `p`. -/
def cnt (p : ℤ → Bool) : List ℤ → ℕ
  | [] => 0
  | a :: l => if p a then cnt p l + 1 else 0

/-- The number of ticks at one height, in natural numbers: the arc goes from `a` ticks below `0` (or from `-a` ticks above) to `z`. -/
def tk (g0 g1 i q q' : ℕ) : ℕ :=
  -- shift by 480
  let A := max (480 - i) (g1 + 1 + i)
  let Z := min (480 + i) (479 + g0 - i)
  (Z - A - (min Z (480 + q) - max A (480 - q))) + bif Nat.beq q' 0 then 0 else min Z (480 + q') - max A (480 - q')

def goN (g0 g1 : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℕ
  | i, w :: ws, r :: rs => w * tk g0 g1 i r.1 r.2 + goN g0 g1 (i + 1) ws rs
  | _, _, _ => 0

def chainLow (y t : ℕ × ℕ) : ℕ :=
  let g0 := cnt (fun c => decide ((mhi y : ℤ) * 10 ^ 15 ≤ c * Sc)) CL - 1
  let g1 := cnt (fun c => decide ((mlo y : ℤ) * 10 ^ 15 < c * Sc)) CU
  let j := cnt (fun c => decide (c ^ 2 * Sc < (t.2 : ℤ) * 10 ^ 30)) SB
  bif (Nat.beq g0 0 || (Nat.ble g0 240 && decide ((mhi y : ℤ) * 10 ^ 15 ≤ CL.getD g0 0 * Sc))) &&
    (Nat.ble 240 g1 || decide (CU.getD g1 0 * Sc ≤ (mlo y : ℤ) * 10 ^ 15)) && Nat.blt j 147 && decide ((t.2 : ℤ) * 10 ^ 30 ≤ SB.getD j 0 ^ 2 * Sc)
  then goN g0 (min g1 240) 0 Wd (Rows.getD j []) * 12028 / 10 ^ 12 else 0

/-- A row: the residuals of (1) and (2) and the slopes and offsets of `W` at the five centres of the ring. -/
structure Rw where
  R1 : ℕ
  R2 : ℕ
  sl : List (ℕ × ℕ)
  /-- both leaves have the slope `120000` -/
  lf : Bool := false

def winL (r : Rw) (b : List (ℕ × ℕ)) : ℕ := ((List.range 5).map fun i => (r.sl.getD i (0, 0)).1 * Gl (b.getD i (0, 0)) / Sc - (r.sl.getD i (0, 0)).2).sum

/-- For two leaves on `x₀`: `sin² β = 1 - t₀`. -/
def leafLow (b : ℕ × ℕ) : ℕ :=
  let j := cnt (fun c => decide (c ^ 2 * Sc < ((Sc : ℤ) - b.1) * 10 ^ 30)) SB
  bif Nat.blt j 147 && decide (((Sc : ℤ) - b.1) * 10 ^ 30 ≤ SB.getD j 0 ^ 2 * Sc) then LFT.getD j 0 else 0

/-- The row fails on the square; `ch` the pairs `(centre z, index of t = sin² β)` of the chain savings. -/
def fails (ch : List (ℕ × ℕ)) (r : Rw) (d u v : ℕ) : Bool :=
  let b := bounds d u v
  let w := winL r b
  Nat.blt r.R1 w || Nat.blt r.R2 (17 * w + (ch.map fun c => chainLow (b.getD c.1 (0, 0)) (b.getD c.2 (0, 0))).sum + bif r.lf then 2 * leafLow (b.getD 0 (0, 0)) else 0)

def run (ch : List (ℕ × ℕ)) (r : Rw) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, d, u, v => fails ch r d u v
  | f + 1, d, u, v => fails ch r d u v || (run ch r f (d + 1) (2 * u) (2 * v) && run ch r f (d + 1) (2 * u) (2 * v + 1) &&
      run ch r f (d + 1) (2 * u + 1) (2 * v) && run ch r f (d + 1) (2 * u + 1) (2 * v + 1))

/-! ### Line 2 -/

end ExcludedRows
