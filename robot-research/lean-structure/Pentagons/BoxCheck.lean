import Mathlib.Data.Nat.Notation

/-! # The directed check of section 4 (whole numbers only)

Boxes `[a, A] × [b, B]` in units of `1/65536`.  Square roots are bounded by Newton steps, which are upper bounds by themselves. -/

namespace Pentagons.Box

/-- Units of the coordinates. -/
def S : ℕ := 65536
/-- Units of the square roots. -/
def U : ℕ := 16777216
/-- `S/√2`, rounded up. -/
def M : ℕ := 46341

/-- One Newton step for the root of `X/U`, upwards. -/
def nw (X y : ℕ) : ℕ := (y + U * X / y) / 2 + 1
/-- Upper bound for `U √(X/U)`. -/
def up (X : ℕ) : ℕ := nw X (nw X (nw X (2 ^ (12 + (Nat.log2 X + 1) / 2))))
/-- Lower bound for `U √(X/U)`. -/
def dn (X : ℕ) : ℕ := U * X / up X

/-- Upper bound for `U d/√(d² + 2Δ/c)`, `d ≥ 0`; `c` in units `1/S`, `l ≤ Δ` in units `1/S²`. -/
def rp (d c l : ℕ) : ℕ := up (U * (d * d * c) / (d * d * c + 2 * l * S) + 1)
/-- Lower bound for `U d/√(d² + 2Δ/c)`, `d ≥ 0`, `Δ ≤ h`. -/
def rm (d c h : ℕ) : ℕ := dn (U * (d * d * c) / (d * d * c + 2 * h * S))
/-- Lower bound for `U √(1 - x²)`. -/
def wd (x : ℕ) : ℕ := dn (U * (S * S - x * x) / (S * S))

/-- The sum for the box is at least `19/25 · 355/113`. -/
def ok (a A b B : ℕ) : Bool :=
  let l := S * S - A * A - B * B
  let h := S * S - a * a - b * b
  let d1 := S + A + B
  let d2 := S + A - b
  let d3 := S + B - a
  let p := S - a - b
  let q := a + b - S
  let r1 := 4 * U + rm q S h - (rp d1 S l + rp d2 S l + rp d3 S l + rp p S l)
  let r2 := 4 * U + rm q (S + a) h - (rp d1 (S - a) l + rp d2 (S - a) l + rp d3 (S + A) l + rp p (S + A) l)
  let r3 := 4 * U + rm q (S + b) h - (rp d1 (S - b) l + rp d2 (S + B) l + rp d3 (S - b) l + rp p (S + B) l)
  Nat.ble (2 * 6745 * U * U) (2825 * (U * r1 + wd A * r2 + wd B * r3))

/-- The same for a box with `a + b ≥ 1`: there all positive terms are largest at the corner `(A, B)`. -/
def okHi (a A b B : ℕ) : Bool :=
  let l := S * S - A * A - B * B
  let h := S * S - a * a - b * b
  let d1 := S + A + B
  let d2 := S + A - B
  let d3 := S + B - A
  let q := a + b - S
  let r1 := 4 * U + rm q S h - (rp d1 S l + rp d2 S l + rp d3 S l)
  let r2 := 4 * U + rm q (S + a) h - (rp d1 (S - A) l + rp d2 (S - A) l + rp d3 (S + A) l)
  let r3 := 4 * U + rm q (S + b) h - (rp d1 (S - B) l + rp d2 (S + B) l + rp d3 (S - B) l)
  Nat.ble (2 * 6745 * U * U) (2825 * (U * r1 + wd A * r2 + wd B * r3))

/-- Reads the certificate `n`: digit 1 = halve the longer side, digit 0 = check.  Returns the rest, or `none`. -/
def go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _, _, _ => none
  | f + 1, n, a, A, b, B =>
    if Nat.ble (A + 1) b || Nat.ble M b || Nat.ble M a then some n
    else if n % 2 = 0 then if (if Nat.ble S (a + b) then okHi a (min A M) b (min B M) else ok a (min A M) b (min B M)) then some (n / 2) else none
    else if Nat.ble (B - b) (A - a) then
      match go f (n / 2) a ((a + A) / 2) b B with
      | none => none
      | some m => go f m ((a + A) / 2) A b B
    else
      match go f (n / 2) a A b ((b + B) / 2) with
      | none => none
      | some m => go f m a A ((b + B) / 2) B

end Pentagons.Box
