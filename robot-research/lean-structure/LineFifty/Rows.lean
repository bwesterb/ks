import LineFifty.Statement
import HigherCounts.Checks

/-!
# Line 50: the enumeration of the degrees and the integer prices, for the kernel (sections 1 to 3 of the text)

The centres stand in increasing order, `0 1 2 3 5 10 17` with the codes `21 20 20 10 00 00 00`; the text has the opposite order of the codes.
-/

namespace LineFifty

open HigherCounts hiding lo mlists

/-- The lower bound for `m`: 2 at the code 00, 0 at the codes 11 and 21, otherwise 1. -/
def lo (c : ℕ) : ℕ := if c = 0 then 2 else if c = 11 ∨ c = 21 then 0 else 1

/-- All lists `m` with `lo ≤ m` and `m + z ≤ 4`. -/
def mlists : List ℕ → List (List ℕ)
  | [] => [[]]
  | c :: cs => (List.range (5 - zc c - lo c)).flatMap fun a => (mlists cs).map fun l => (a + lo c) :: l

/-- **066i in numbers**: the sum of the `q` is even, and `q > 0` only as `q = 1` at the code 00 with `m = 2` or at the code 10 with `m = 1`. -/
def ends (cs ms qs : List ℕ) : Bool :=
  Nat.beq (qs.sum % 2) 0 && Nat.beq (s3 (fun c m q => if q = 0 ∨ (q = 1 ∧ ((c = 0 ∧ m = 2) ∨ (c = 10 ∧ m = 1))) then 0 else 1) cs ms qs) 0

/-- **The check** at `E` extra pairs with the condition `cd` for the `q`: in every surviving row `H ≤ 1`, and the upper bound is less than `10⁷`. -/
def check (cd : List ℕ → List ℕ → List ℕ → Bool) (T : ℕ → ℕ → ℕ → ℕ) (L : Bases) (E : ℕ) : Bool :=
  (rowsOf (codesOf L) (least false (keysOf L)) (least true (keysOf L)) E (mlists (codesOf L))).all fun r => Nat.ble r.2 1 &&
    (qlists (codesOf L) r.1).all fun q => !cd (codesOf L) r.1 q || Nat.blt (upper T (codesOf L) r.1 q r.2) (20000000 + lower (codesOf L) r.1 q E r.2)

/-- **The prices of the text.** -/
def text (c m q : ℕ) : ℕ := match c, m, q with
  | 21, 0, 0 => 459000 | 21, 1, 0 => 597400
  | _, _, _ => HigherCounts.text c m q

/-- **The prices that are theorems**: 040d and 042c after the transfers, 446000 (066h) and 388500 (066c). -/
def proved (c m q : ℕ) : ℕ := match c, m, q with
  | 0, 2, 1 => 446000 | 10, 1, 1 => 388500
  | 21, 0, 0 => 459000 | 21, 1, 0 => 600900
  | _, _, _ => HigherCounts.proved c m q

/-- The surviving rows, sorted within each code. -/
def rows (L : Bases) (E : ℕ) : List (List ℕ × ℕ) :=
  rowsOf (codesOf L) (least false (keysOf L)) (least true (keysOf L)) E ((mlists (codesOf L)).filter (sorted (codesOf L)))

/-- `10⁷` minus the upper bound, doubled, for each admitted choice of the `q`. -/
def slacks (cd : List ℕ → List ℕ → List ℕ → Bool) (T : ℕ → ℕ → ℕ → ℕ) (L : Bases) (E : ℕ) (r : List ℕ × ℕ) : List ℤ :=
  ((qlists (codesOf L) r.1).filter (cd (codesOf L) r.1)).map fun q => ((20000000 + lower (codesOf L) r.1 q E r.2 : ℕ) : ℤ) - (upper T (codesOf L) r.1 q r.2 : ℕ)
/-- The least of them. -/
def slack (cd : List ℕ → List ℕ → List ℕ → Bool) (T : ℕ → ℕ → ℕ → ℕ) (L : Bases) (E : ℕ) (r : List ℕ × ℕ) : ℤ := (slacks cd T L E r).foldl min 20000000

end LineFifty
