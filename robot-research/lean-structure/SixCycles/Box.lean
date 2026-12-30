import Mathlib.Tactic

/-!
# A checker for the ring of six rays, with natural numbers

`a ≥ b ≥ c ≥ 0` in units of `1/4096`.  `box`: the sum of the six losses is at least `thr/(1000 U²)` on a box, for one of the two signs of the
product of the three cosines.  `runN` cuts a box in two until this holds.  Written with `Nat.mul`, … in place of `*`, …: faster in the kernel.
-/

namespace SixCycles

/-- Evaluates `n` before the rest. -/
def fr (n : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

lemma fr_eq (n : ℕ) (k : ℕ → Bool) : fr n k = k n := by cases n <;> rfl

/-- `U² (1 - 2p)²` from below, `p` between `l/U` and `h/U`, `U = 4096`. -/
def lossN (l h : ℕ) (k : ℕ → Bool) : Bool :=
  fr (Nat.add (Nat.sub (Nat.mul 2 l) 4096) (Nat.sub 4096 (Nat.mul 2 h))) fun d => k (Nat.mul d d)

/-- The same for a fraction `X/T`, `nl ≤ X ≤ nh`, `tl ≤ T ≤ th`. -/
def fracN (nl nh tl th : ℕ) (k : ℕ → Bool) : Bool :=
  fr (Nat.div (Nat.mul nl 4096) th) fun l =>
    Bool.rec (fr (Nat.succ (Nat.div (Nat.mul nh 4096) tl)) fun h => lossN l h k) (lossN l 4096 k) (Nat.beq tl 0)

/-- The larger one. -/
def mx (u v : ℕ) : ℕ := Bool.rec u v (Nat.ble u v)

/-- The loss at `(c - ab)² / ((1 - a²)(1 - b²))`, or with `+` if `sg`; `A`, `B` the numbers `U² - a²`, `U² - b²` at the two ends;
`cl`, `ch` in units of `1/U²`. -/
def angN (sg : Bool) (al ah bl bh cl ch Al Ah Bl Bh : ℕ) (k : ℕ → Bool) : Bool :=
  fr (Nat.mul al bl) fun pl => fr (Nat.mul ah bh) fun ph =>
    fr (Bool.rec (Nat.add (Nat.sub cl ph) (Nat.sub pl ch)) (Nat.add cl pl) sg) fun lo =>
    fr (Bool.rec (mx (Nat.sub ch pl) (Nat.sub ph cl)) (Nat.add ch ph) sg) fun hi =>
    fr (Nat.mul lo lo) fun lo => fr (Nat.mul hi hi) fun hi => fr (Nat.mul Ah Bh) fun tl => fr (Nat.mul Al Bl) fun th => fracN lo hi tl th k

/-- The loss at `a²`. -/
def sqN (l h : ℕ) (k : ℕ → Bool) : Bool :=
  fr (Nat.div (Nat.mul l l) 4096) fun x => fr (Nat.succ (Nat.div (Nat.mul h h) 4096)) fun y => lossN x y k

/-- `s/U² ≥ thr/(1000 U²)`. -/
def enough (thr s : ℕ) : Bool := Nat.ble thr (Nat.mul 1000 s)

/-- The six losses; the later ones only if needed; `W = 4096²`. -/
def boxW (W : ℕ) (sg : Bool) (thr : ℕ) (al ah bl bh cl ch : ℕ) : Bool :=
  sqN al ah fun s1 => sqN bl bh fun s2 => sqN cl ch fun s3 => fr (Nat.add (Nat.add s1 s2) s3) fun s =>
  Bool.rec
   (fr (Nat.sub W (Nat.mul al al)) fun Al => fr (Nat.sub W (Nat.mul ah ah)) fun Ah =>
    fr (Nat.sub W (Nat.mul bl bl)) fun Bl => fr (Nat.sub W (Nat.mul bh bh)) fun Bh =>
    fr (Nat.sub W (Nat.mul cl cl)) fun Cl => fr (Nat.sub W (Nat.mul ch ch)) fun Ch =>
    angN sg al ah bl bh (Nat.mul 4096 cl) (Nat.mul 4096 ch) Al Ah Bl Bh fun t1 => fr (Nat.add s t1) fun s =>
    Bool.rec
     (angN sg bl bh cl ch (Nat.mul 4096 al) (Nat.mul 4096 ah) Bl Bh Cl Ch fun t2 => fr (Nat.add s t2) fun s =>
      Bool.rec
       (angN sg al ah cl ch (Nat.mul 4096 bl) (Nat.mul 4096 bh) Al Ah Cl Ch fun t3 => enough thr (Nat.add s t3))
       true (enough thr s))
     true (enough thr s))
   true (enough thr s)

/-- The six losses. -/
def box : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool := boxW 16777216

/-- No point with `c ≤ b ≤ a` in the box, or the box is fine, or both halves are. -/
def runN (sg : Bool) (thr : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, al, ah, bl, bh, cl, ch =>
    Bool.rec true (Bool.rec true
      (Bool.rec
        (Bool.rec
          (Bool.rec
            (fr (Nat.div (Nat.add cl ch) 2) fun m => Bool.rec false (runN sg thr n al ah bl bh m ch) (runN sg thr n al ah bl bh cl m))
            (fr (Nat.div (Nat.add bl bh) 2) fun m => Bool.rec false (runN sg thr n al ah m bh cl ch) (runN sg thr n al ah bl m cl ch))
            (Nat.ble (Nat.sub ch cl) (Nat.sub bh bl)))
          (fr (Nat.div (Nat.add al ah) 2) fun m => Bool.rec false (runN sg thr n m ah bl bh cl ch) (runN sg thr n al m bl bh cl ch))
          (Nat.ble (mx (Nat.sub bh bl) (Nat.sub ch cl)) (Nat.sub ah al)))
        true (box sg thr al ah bl bh cl ch))
      (Nat.ble cl bh)) (Nat.ble bl ah)

end SixCycles
