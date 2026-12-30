import EqualProducts.Tables
/-! The checker of the finite search, written for evaluation in the kernel.  Its correctness is proved in `Sound.lean`. -/
namespace EqualProducts

/-- Evaluates `n` before `k` is called (for the kernel). -/
def frc {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

/-- `a` is a subset of `b` (bit sets). -/
def sub (a b : Nat) : Bool := Nat.beq (Nat.land a b) a
/-- Bit `i` of `a`. -/
def bit (a i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight a i) 1) 1

def ent (T w m i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul w i)) m
def m133 : Nat := 0x1fffffffffffffffffffffffffffffffff
def m440 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
/-- The rays of block `b` (`b < 366`: right angles, `366 ≤ b < 440`: bases). -/
def blk (b : Nat) : Nat := ent blkT 133 m133 b
def clo (b : Nat) : Nat := ent clT 133 m133 b
def tgt (b : Nat) : Nat := ent tgT 133 m133 b
def tas (b : Nat) : Nat := ent taT 133 m133 b
def tfl (b : Nat) : Nat := ent tfT 440 m440 b
def basesAt (b : Nat) : Nat := ent biT 440 m440 b
def edgesAt (b : Nat) : Nat := ent eiT 440 m440 b
def edgesIn (b : Nat) : Nat := ent teT 440 m440 b

/-- At most the number of elements of `K` (equal to it if this is below 63). -/
def fields : Nat := 0x1041041041041041041041041041041041
def size (K : Nat) : Nat :=
  Nat.mod (Nat.add (Nat.land K fields) (Nat.add (Nat.land (Nat.shiftRight K 1) fields) (Nat.add (Nat.land (Nat.shiftRight K 2) fields)
    (Nat.add (Nat.land (Nat.shiftRight K 3) fields) (Nat.add (Nat.land (Nat.shiftRight K 4) fields) (Nat.land (Nat.shiftRight K 5) fields)))))) 63

/-- The leaves of the search. -/
def leaf (c a K X : Nat) : Bool :=
  cond (Nat.beq c 1) (Nat.ble 33 (size K)) <|
  cond (Nat.beq c 2) (cond (bit X a) (sub (blk a) K) false) <|
  cond (Nat.beq c 3) (cond (Nat.ble a 5) (sub (tgt a) K) false) <|
  frc (Nat.land a 511) fun i => frc (Nat.shiftRight a 9) fun j =>
  cond (Nat.beq c 4) (cond (Nat.ble (Nat.succ i) nT) (cond (Nat.ble (Nat.succ j) nT)
    (cond (Nat.beq (Nat.land (tas i) 511) (Nat.land (tas j) 511))
      (sub (Nat.lor (Nat.land (tfl i) EB) (Nat.land (tfl j) OB)) X) false) false) false) <|
  cond (Nat.beq c 5) (cond (bit K i) (cond (Nat.ble 9 i) (sub (basesAt i) X) false) false) <|
  cond (bit K i) (cond (bit LV i) (cond (sub (blk j) K) (cond (bit (basesAt i) j)
    (sub (edgesAt i) (Nat.lor X (edgesIn j))) false) false) false) false

/-- The search: `st` is the list of open cases `(K, X)`: all rays of `K` present, no block of `X` complete. -/
noncomputable def run (n : Nat) : Nat → List (Nat × Nat) → Option (List (Nat × Nat)) :=
  Nat.rec (fun _ st => some st) (fun _ ih w st =>
    frc w fun w => frc (Nat.land w 7) fun c => frc (Nat.land (Nat.shiftRight w 3) 0x1fffff) fun a =>
    List.rec none (fun p st _ => Prod.rec (fun K X =>
      cond (Nat.beq c 0)
        (cond (Nat.ble (Nat.succ a) 440) (frc (Nat.lor K (clo a)) fun K1 => frc (Nat.lor X (Nat.shiftLeft 1 a)) fun X1 =>
          ih (Nat.shiftRight w 24) ((K1, X) :: (K, X1) :: st)) none)
        (cond (leaf c a K X) (ih (Nat.shiftRight w 24) st) none)) p) st) n

def eqSt : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (a, b) :: s, (c, d) :: t => cond (Nat.beq a c) (cond (Nat.beq b d) (eqSt s t) false) false
  | _, _ => false

noncomputable def runs (n w : Nat) (s t : List (Nat × Nat)) : Bool :=
  Option.rec false (fun r => eqSt r t) (run n w s)

end EqualProducts
