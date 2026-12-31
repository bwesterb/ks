import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

/-!
# The integer check of 052d, section 4: the program

`T = 12` bases, at least 29 rays.  Plain functions on natural numbers, for the kernel; soundness in `Sound.lean`.
A row consists of `r i` (multiplicities), `e i` (1 if the edge `i, i+1` lies in a base), `a i` (1 if the third ray of that base is shared) and
`f i` (the size of `Fᵢ`).
-/

namespace TwoHoles.Check

/-- `f n`; the case distinction makes the kernel compute `n` first. -/
def seq {β : Type} (n : ℕ) (f : ℕ → β) : β := Nat.casesOn n (f 0) fun m => f (m + 1)

/-- The function with the values `x0, …, x4`. -/
def tup (x0 x1 x2 x3 x4 : ℕ) (i : Fin 5) : ℕ :=
  Nat.casesOn i.val x0 fun n => Nat.casesOn n x1 fun n => Nat.casesOn n x2 fun n => Nat.casesOn n x3 fun _ => x4

/-- `k g`, after computing the five values of `g`. -/
def force {β : Type} (g : Fin 5 → ℕ) (k : (Fin 5 → ℕ) → β) : β :=
  seq (g 0) fun x0 => seq (g 1) fun x1 => seq (g 2) fun x2 => seq (g 3) fun x3 => seq (g 4) fun x4 => k (tup x0 x1 x2 x3 x4)

def all5 (p : Fin 5 → Bool) : Bool := p 0 && (p 1 && (p 2 && (p 3 && p 4)))

/-- `p i` for `lo ≤ i < lo + n`. -/
def allB : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | n + 1, lo, p => p lo && seq (lo + 1) fun l => allB n l p

/-- The unit: `1000 t` is enclosed between whole numbers. -/
def S : ℕ := 1000

/-- Upper bound for `1000 (m (1 - t) + a t)` if `L ≤ 1000 t ≤ H`. -/
def aff (m a L H : ℕ) : ℕ := if a ≤ m then m * (S - L) + a * L else m * (S - H) + a * H

/-- **One row**: interval propagation with (3) and (4) reaches a contradiction in at most `n` rounds. -/
def dead (p q a f : Fin 5 → ℕ) : ℕ → (Fin 5 → ℕ) → (Fin 5 → ℕ) → Bool
  | 0, _, _ => false
  | n + 1, L, H =>
    force (fun i => S * (f i + a (i + 4)) + aff (p i) (a i) (L i) (H i)) fun A =>
    force (fun i => S * (f i + a i) + aff (q i) (a (i + 4)) (L i) (H i)) fun B =>
    !(all5 fun i => S.blt (A i) && S.blt (B i)) ||
    force (fun i => min (H i) (S - S * (S * A (i + 1) + S * B (i + 4) - S * S) / (A (i + 1) * B (i + 4)))) fun H1 =>
    force (fun i => max (L i) ((S - H1 (i + 3)) * (S - H1 (i + 2)) / S)) fun L1 =>
    force (fun i => min (H1 i) (S - (S * S - (S - L1 (i + 3)) * (S - L1 (i + 2))) / S)) fun H2 =>
    !(all5 fun i => (L1 i).ble (H2 i)) || dead p q a f n L1 H2

/-- `T - r - 4 - [r ≤ 2]`, the bound for `kᵢ`. -/
def capk (r : ℕ) : ℕ := if r ≤ 2 then 7 - r else 8 - r

/-- The bound `lᵢ` of (10). -/
def lim (r e k : Fin 5 → ℕ) (i : Fin 5) : ℕ :=
  min (capk (r i)) (min (if e i = 0 then 8 - k (i + 1) else 8) (if e (i + 4) = 0 then 8 - k (i + 4) else 8))

/-- The conditions (6), (9), (10); `Hh = 12 - ∑ r`, `D = 12 - ∑ r + ∑ e`. -/
def fits (r e a f k : Fin 5 → ℕ) (Hh D : ℕ) : Bool :=
  (f 0 + f 1 + f 2 + f 3 + f 4 + (a 0 + a 1 + a 2 + a 3 + a 4)).ble (D + Hh) &&
  (all5 (fun i => (e i).beq 1 || (k i + k (i + 1)).ble 8) &&
  (let d := fun i : Fin 5 => f i - 2 * (r i - e i - e (i + 4)) - (lim r e k i - k i)
   (d 0 + d 1 + d 2 + d 3 + d 4).ble D))

/-- All `f` for given `r, e, a`; `p i = r (i+1) - e i`, `q i = r (i-1) - e (i-1)`, `b i` the part of `κᵢ` without `f i`. -/
def chkF (r e a p q b : Fin 5 → ℕ) (Hh D : ℕ) : Bool :=
  force (fun i => 2 + max (p i) (q i) - b i) fun lo =>
  force (fun i => capk (r i) + 1 - b i - lo i) fun num =>
  allB (num 0) (lo 0) fun f0 => allB (num 1) (lo 1) fun f1 => ((e 0).beq 1 || (b 0 + f0 + (b 1 + f1)).ble 8).not ||
  allB (num 2) (lo 2) fun f2 => ((e 1).beq 1 || (b 1 + f1 + (b 2 + f2)).ble 8).not ||
  allB (num 3) (lo 3) fun f3 => ((e 2).beq 1 || (b 2 + f2 + (b 3 + f3)).ble 8).not ||
  allB (num 4) (lo 4) fun f4 =>
    force (fun i => b i + tup f0 f1 f2 f3 f4 i) fun k =>
    !(fits r e a (tup f0 f1 f2 f3 f4) k Hh D) || dead p q a (tup f0 f1 f2 f3 f4) 4 (fun _ => 0) (fun _ => S)

/-- All `a, f` for given `r, e`. -/
def chkA (r e : Fin 5 → ℕ) : Bool :=
  !(all5 fun i => (e i + e (i + 4)).ble (r i)) ||
    force (fun i => r (i + 1) - e i) fun p => force (fun i => r (i + 4) - e (i + 4)) fun q =>
    seq (12 - (r 0 + r 1 + r 2 + r 3 + r 4)) fun Hh => seq (Hh + (e 0 + e 1 + e 2 + e 3 + e 4)) fun D =>
    allB (e 0 + 1) 0 fun a0 => allB (e 1 + 1) 0 fun a1 => allB (e 2 + 1) 0 fun a2 => allB (e 3 + 1) 0 fun a3 => allB (e 4 + 1) 0 fun a4 =>
      !((a0 + a1 + a2 + a3 + a4).ble Hh) ||
      force (fun i => p i + q i + tup a0 a1 a2 a3 a4 i + tup a0 a1 a2 a3 a4 (i + 4)) fun b =>
        chkF r e (tup a0 a1 a2 a3 a4) p q b Hh D

/-- All rows with given `r 0`, `e 0`, `e 1`, `e 2`, in which `r 0` is the largest `r i` and `r 4 ≤ r 1`. -/
def chkR (r0 e0 e1 e2 : ℕ) : Bool :=
  allB r0 1 fun r1 => !(Nat.blt 2 (r0 + r1)) || allB r0 1 fun r2 => !(Nat.blt 2 (r1 + r2)) || allB r0 1 fun r3 => !(Nat.blt 2 (r2 + r3)) ||
    allB r1 1 fun r4 => !(Nat.blt 2 (r3 + r4)) || !(Nat.blt 2 (r4 + r0)) || !((r0 + r1 + r2 + r3 + r4).ble 12) ||
      allB 2 0 fun e3 => allB 2 0 fun e4 => chkA (tup r0 r1 r2 r3 r4) (tup e0 e1 e2 e3 e4)

end TwoHoles.Check
