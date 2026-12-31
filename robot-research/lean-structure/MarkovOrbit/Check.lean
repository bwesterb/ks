import EqualProducts.Check
import MarkovOrbit.Tables
/-! The checker of the finite search, written for evaluation in the kernel; its correctness is proved in `Sound.lean`.

A *record* is a set of places below 85: `n < 61` "ray `n` is present", `61 ≤ n < 85` "ray `n - 24` (in `Z`) carries a mark".
`DB` lists records, 85 bits each, without the axes.  Record `j` is *closed* if no system within the bound contains it.  Record `j`
is accepted if there is a test such that for each violation of it, record `j` with that violation either costs too much or
contains the image of a record `i < j` under one of the 24 signed permutations. -/
namespace MarkovOrbit
open EqualProducts

def m61 : Nat := 0x1fffffffffffffff
/-- The places 37-60. -/
def mZ : Nat := 0x1fffffe000000000
/-- The axes and the places 37-60. -/
def mZA : Nat := 0x1fffffe000000007
def m85 : Nat := 0x1fffffffffffffffffffff

/-- Inequality (1), doubled: twice the number of rays that a system with the record `n` needs. -/
def cost (n : Nat) : Nat :=
  frc (size (Nat.land n mZ)) fun z => frc (size (Nat.shiftRight n 61)) fun f =>
  Nat.add (Nat.mul 2 (size (Nat.land n m61))) (Nat.add
    (cond (Nat.beq (Nat.add z f) 0) 0 (frc (Nat.add z (Nat.mul 2 f)) fun t => cond (Nat.ble 4 t) t 4)) (cond (Nat.beq f 0) 0 4))

/-- The place that the signed permutation number `p` moves to place `b`. -/
def back (p b : Nat) : Nat := ent imT 7 127 (Nat.add (Nat.mul 85 p) b)

/-- The image of the record `a` under permutation `p` lies in `n`. -/
def incl (p n : Nat) (fuel a : Nat) : Bool :=
  Nat.rec (fun a => Nat.beq a 0) (fun _ ih a => cond (Nat.beq a 0) true (frc (Nat.log2 a) fun b =>
    cond (bit n (back p b)) (frc (Nat.xor a (Nat.shiftLeft 1 b)) ih) false)) fuel a

/-- One violation with the rays `u`: `n` the record, `j` its number, `w` the certificate, `k` the rest of the check. -/
def one (DB cap j n u w : Nat) (k : Nat → Bool) : Bool :=
  frc (Nat.lor n u) fun n => cond (Nat.ble (Nat.succ cap) (cost n)) (k w)
    (frc (Nat.land w 16383) fun i => frc (Nat.land (Nat.shiftRight w 14) 31) fun p =>
      cond (Nat.ble (Nat.succ i) j) (cond (Nat.ble (Nat.succ p) 24)
        (cond (incl p n 85 (ent DB 85 m85 i)) (frc (Nat.shiftRight w 19) k) false) false) false)

/-- All right angles: two 1s, the member in `Z` with a mark. -/
noncomputable def goE (DB cap j n c : Nat) (l : List Nat) (k : Nat → Bool) : Nat → Bool :=
  List.rec k (fun e _ ih w => cond (sub e c) (frc (Nat.lor e (Nat.shiftLeft (Nat.land e mZ) 24)) fun u => one DB cap j n u w ih) (ih w)) l
/-- All bases: no 1. -/
noncomputable def goB (DB cap j n c : Nat) (l : List Nat) (k : Nat → Bool) : Nat → Bool :=
  List.rec k (fun e _ ih w => cond (Nat.beq (Nat.land e c) 0) (one DB cap j n e w ih) (ih w)) l

/-- The test with axis `a` and the bits `v` on the places 3-36. -/
def asg (a v : Nat) : Nat := Nat.lor (Nat.land (ent domT 133 m133 a) mZA) (Nat.shiftLeft v 3)

/-- Record `j`. -/
noncomputable def rec1 (DB cap j w : Nat) (k : Nat → Bool) : Bool :=
  frc (Nat.lor (ent DB 85 m85 j) 7) fun n => frc (Nat.land w 3) fun a => cond (Nat.ble a 2)
    (frc (asg a (Nat.land (Nat.shiftRight w 2) 0x3ffffffff)) fun c =>
      goE DB cap j n c edges (fun w => goB DB cap j n c bases k w) (Nat.shiftRight w 36)) false

/-- The records `j, j + 1, …, j + m - 1`. -/
noncomputable def recs (DB cap m : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun _ w => Nat.beq w 0) (fun _ ih j w => rec1 DB cap j w fun w => ih (Nat.succ j) w) m

end MarkovOrbit
