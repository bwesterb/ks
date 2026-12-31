/-!
# The finite check, as a program for the kernel

Definitions only; soundness: `Sound.lean`.  A *state* describes the rays constructed so far, numbered `0, ..., k-1`:
first the `n` rays of the starting system, then the added ones.  All coordinates are residues modulo the prime
`2^61 - 1`; 26 of them are packed in one number, 128 bits each, so that one ray is compared with all others by three
products.  A right angle of the real rays gives the residue 0; the converse is not used.
-/

namespace FiveMoreRays.Machine

noncomputable section

/-- `2^61 - 1`. -/
def M61 : Nat := 2305843009213693951
/-- `2^32 - 1`. -/
def M32 : Nat := 4294967295
/-- `2^127 - 1`. -/
def M127 : Nat := 170141183460469231731687303715884105727
/-- 1 in each of the 26 places. -/
def ones : Nat := 0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
/-- `2^61 - 1` in each place. -/
def all61 : Nat := 0x1fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff00000000000000001fffffffffffffff
/-- `2^67 - 1` in each place. -/
def all67 : Nat := 0x7ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff0000000000000007ffffffffffffffff

/-- `2^32 - 1` in each place. -/
def all32 : Nat := 0xffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff
/-- The bit 32 in each place. -/
def carry : Nat := 0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000

/-- The starting system: scaling `(a, b, c)` of the coordinates, number `n` of rays, scaled coordinates `X`, `Y`, `Z` (128
bits for each ray), right angles `G` (32 bits for each ray); `nc` colourings, `C` (128 bits for each ray: the colourings in
which it is 1), `NC` the same for 0; `K` has the bit `128 i + 32` for each ray.  The colourings of a larger system are numbered by *worlds* `c + nc * J`: the colouring
`c`, and 1 at the added rays of the set `J`.  `R` repeats a set of colourings for all 32 sets `J`; the list `P` has
for each added ray the worlds in which it is 1. -/
structure Sy where
  a : Nat
  b : Nat
  c : Nat
  n : Nat
  X : Nat
  Y : Nat
  Z : Nat
  G : Nat
  nc : Nat
  C : Nat
  NC : Nat
  K : Nat
  R : Nat
  P : List Nat

/-- A ray given as the common perpendicular of the rays `i` and `j`: coordinates, right angles to the starting system. -/
structure En where
  i : Nat
  j : Nat
  u : Nat
  v : Nat
  w : Nat
  m : Nat

/-- Scaled coordinates. -/
structure Cd where
  x : Nat
  y : Nat
  z : Nat

/-- An added ray: number, scaled coordinates, right angles to the earlier rays, the worlds in which it is 1. -/
structure Pt where
  k : Nat
  d : Cd
  lo : Nat
  c : Nat

/-- A state: the number `k` of rays, the added ones (the last one first), all right angles of the added rays (`ad`, 32 bits
for each ray), right angles known for the real rays (`tr`), rays that lie in a base (`cov`), the worlds `g` that are
colourings, the completions `qs` of the right angles of added rays. -/
structure St where
  k : Nat
  ps : List Pt
  ad : Nat
  tr : Nat
  cov : Nat
  g : Nat
  qs : List En

/-- A ray `e` seen from the rays of a state: its right angles `a`; `t`: bit `32 i` for each added ray `i` among them; the
worlds `B` in which one of these rays is 1; the worlds `F` in which `e` completes a right angle of two 0s; the rays `v` of
the right angles that `e` completes. -/
structure Vw where
  a : Nat
  t : Nat
  B : Nat
  F : Nat
  v : Nat

/-- The number in the place `i`. -/
def get (X i : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul 128 i)) M61
/-- The 32 bits of the ray `i`. -/
def row (R i : Nat) : Nat := Nat.land (Nat.shiftRight R (Nat.mul 32 i)) M32
/-- `x y - x' y'` modulo the prime. -/
def det (x y x' y' : Nat) : Nat := Nat.mod (Nat.add (Nat.mul x y) (Nat.mul (Nat.sub M61 x') y')) M61
/-- One step of the reduction modulo `2^61 - 1` in every place. -/
def fold (x : Nat) : Nat := Nat.add (Nat.land x all61) (Nat.land (Nat.shiftRight x 61) all67)
/-- The bit `i` is set if the place `i` is 0 modulo the prime. -/
def zero (x : Nat) : Nat :=
  Nat.mod (Nat.land (Nat.shiftRight (Nat.add (fold (fold (Nat.add x all61))) ones) 61) ones) M127
/-- The first `k` bits. -/
def low (k : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 k) 1
/-- The members of `m` that are not in `z`. -/
def clr (m z : Nat) : Nat := Nat.xor m (Nat.land m z)
/-- The rays of the starting system at a right angle to `(u, v, w)`. -/
def mask (S : Sy) (u v w : Nat) : Nat :=
  Nat.land (zero (Nat.add (Nat.add (Nat.mul u S.X) (Nat.mul v S.Y)) (Nat.mul w S.Z))) (low S.n)

/-- The coordinates of a ray of the starting system. -/
def cdS (S : Sy) (i : Nat) : Cd := ⟨get S.X i, get S.Y i, get S.Z i⟩
/-- The scaled coordinates of an added ray. -/
def cdE (S : Sy) (e : En) : Cd := ⟨Nat.mod (Nat.mul S.a e.u) M61, Nat.mod (Nat.mul S.b e.v) M61, Nat.mod (Nat.mul S.c e.w) M61⟩
/-- The common perpendicular of the rays `i` and `j` with coordinates `p` and `q`. -/
def cr (S : Sy) (i j : Nat) (p q : Cd) : En where
  i := i
  j := j
  u := det p.y q.z p.z q.y
  v := det p.z q.x p.x q.z
  w := det p.x q.y p.y q.x
  m := mask S (det p.y q.z p.z q.y) (det p.z q.x p.x q.z) (det p.x q.y p.y q.x)
/-- `f` of the coordinates of the added ray `i`. -/
def withP (i : Nat) (f : Cd → En) (l : List Pt) : En :=
  List.rec (f ⟨0, 0, 0⟩) (fun q _ ih => match q with | ⟨k, d, _, _⟩ => cond (Nat.beq k i) (f d) ih) l
/-- `f` of the coordinates of the ray `i`. -/
def withC (S : Sy) (l : List Pt) (i : Nat) (f : Cd → En) : En := cond (Nat.blt i S.n) (f (cdS S i)) (withP i f l)
/-- The common perpendicular of the rays `i` and `j`. -/
def en (S : Sy) (l : List Pt) (i j : Nat) : En := withC S l i fun p => withC S l j fun q => cr S i j p q
/-- A right angle of the ray and an added ray. -/
def perp (e : En) (d : Cd) : Bool :=
  Nat.beq (Nat.mod (Nat.add (Nat.add (Nat.mul e.u d.x) (Nat.mul e.v d.y)) (Nat.mul e.w d.z)) M61) 0

/-- `m` without its lowest bit. -/
def drop1 (m : Nat) : Nat := Nat.land m (Nat.sub m 1)
/-- At most two bits. -/
def two (m : Nat) : Bool := Nat.beq (drop1 (drop1 m)) 0
/-- The exponent of a power of two below `2^32` (its residue modulo 37 tells it). -/
def lg (b : Nat) : Nat := Nat.land (Nat.shiftRight 8988790266169883502856784425851592481324435814188792143138393186440473770824135239335936 (Nat.mul 8 (Nat.mod b 37))) 255
/-- The places of the bits (at most `f` of them). -/
def bits (f : Nat) : Nat → List Nat :=
  Nat.rec (fun _ => []) (fun _ ih z => cond (Nat.beq z 0) [] (lg (Nat.xor z (drop1 z)) :: ih (drop1 z))) f

/-- The colourings of the starting system in which the ray `i` is 1, or 0. -/
def col (C i : Nat) : Nat := Nat.land (Nat.shiftRight C (Nat.mul 128 i)) M32
/-- The colourings in which a member of the list is 1. -/
def blocked (S : Sy) (l : List Nat) : Nat := List.rec 0 (fun i _ ih => Nat.lor (col S.C i) ih) l
/-- The colourings in which `b` and a member of the list are both 0. -/
def bothZero (S : Sy) (b : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun i _ ih => Nat.lor (Nat.land (col S.NC i) (col S.NC b)) ih) l
/-- The colourings in which some right angle inside `m` has two 0s. -/
def forced (S : Sy) (m : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun b _ ih => cond (Nat.beq (Nat.land m (row S.G b)) 0) ih
    (Nat.lor (bothZero S b (bits 32 (Nat.land m (row S.G b)))) ih)) l
/-- The rays of the right angles inside `m`. -/
def inner (S : Sy) (m : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun b _ ih => cond (Nat.beq (Nat.land m (row S.G b)) 0) ih (Nat.lor (Nat.shiftLeft 1 b) ih)) l
/-- The worlds in which the ray `i` is 1. -/
def wd (S : Sy) (i : Nat) (l : List Pt) : Nat :=
  List.rec (Nat.mul S.R (col S.C i)) (fun q _ ih => cond (Nat.beq q.k i) q.c ih) l
/-- A ray with right angles `m`, seen from the starting system. -/
def view0 (S : Sy) (m : Nat) : Vw :=
  ⟨m, 0, Nat.mul S.R (blocked S (bits 32 m)), Nat.mul S.R (forced S m (bits 32 m)), inner S m (bits 32 m)⟩
/-- The worlds in which `q` and one of the rays of the list are 0. -/
def forcedAt (S : Sy) (l : List Pt) (q : Pt) (is : List Nat) : Nat :=
  List.rec 0 (fun i _ ih => Nat.lor (clr (Nat.mul S.R (low S.nc)) (Nat.lor q.c (wd S i l))) ih) is
/-- One more ray `q` at a right angle; `l` are the rays before it, `z` the rays at a right angle to both. -/
def meet (S : Sy) (l : List Pt) (q : Pt) (V : Vw) (z : Nat) : Vw :=
  cond (Nat.beq z 0)
    ⟨Nat.lor V.a (Nat.shiftLeft 1 q.k), Nat.lor V.t (Nat.shiftLeft 1 (Nat.mul 32 q.k)), Nat.lor V.B q.c, V.F, V.v⟩
    ⟨Nat.lor V.a (Nat.shiftLeft 1 q.k), Nat.lor V.t (Nat.shiftLeft 1 (Nat.mul 32 q.k)), Nat.lor V.B q.c,
      Nat.lor V.F (forcedAt S l q (bits 32 z)), Nat.lor V.v (Nat.lor (Nat.shiftLeft 1 q.k) z)⟩
/-- `e` seen from the starting system and the rays of the list. -/
def view (S : Sy) (e : En) (l : List Pt) : Vw :=
  List.rec (match e with | ⟨_, _, _, _, _, m⟩ => view0 S m)
    (fun q l ih => cond (perp e q.d) (meet S l q ih (Nat.land q.lo ih.a)) ih) l

/-- The added rays at a right angle to `e`. -/
def pm (e : En) (l : List Pt) : Nat :=
  List.rec 0 (fun q _ ih => cond (perp e q.d) (Nat.lor (Nat.shiftLeft 1 q.k) ih) ih) l

/-- `f a`, with `a` computed first. -/
def force (a : Nat) (f : Nat → En) : En := Nat.casesOn a (f 0) fun b => f (Nat.succ b)
/-- No ray is known to be at a right angle to `i` and `j`. -/
def fresh (tr i j : Nat) : Bool := Nat.beq (Nat.land (row tr i) (row tr j)) 0
/-- The completions of the right angles between the last ray `k` and the rays of the list. -/
def compl (S : Sy) (tr : Nat) (ps : List Pt) (k : Nat) (as : List Nat) (L : List En) : List En :=
  List.rec L (fun a _ ih => cond (fresh tr a k) (force a (fun a => en S ps a k) :: ih) ih) as

/-- The `i`-th member. -/
def nth (i : Nat) (l : List Nat) : Nat :=
  List.rec (fun _ => 0) (fun a _ ih i => Nat.rec a (fun i _ => ih i) i) l i

/-- The pairs `e.i`, `e.j` are known right angles of the ray `k`. -/
def known (tr k : Nat) (e : En) : Nat :=
  Nat.lor (Nat.lor tr (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1 e.i) (Nat.shiftLeft 1 e.j)) (Nat.mul 32 k)))
    (Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 e.i) k)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 e.j) k)))
/-- The added rays with `e`, `V` its view. -/
def pts (S : Sy) (T : St) (e : En) (V : Vw) : List Pt := ⟨T.k, cdE S e, V.a, nth (Nat.sub T.k S.n) S.P⟩ :: T.ps
/-- The state with `e` as a further ray, `V` its view. -/
def pushV (S : Sy) (T : St) (e : En) (V : Vw) : St where
  k := Nat.succ T.k
  ps := pts S T e V
  ad := Nat.lor (Nat.lor T.ad (Nat.shiftLeft V.a (Nat.mul 32 T.k))) (Nat.shiftLeft V.t T.k)
  tr := known T.tr T.k e
  cov := cond (Nat.beq V.v 0) T.cov (Nat.lor (Nat.lor T.cov (Nat.shiftLeft 1 T.k)) V.v)
  g := Nat.lor (clr T.g V.F) (Nat.shiftLeft (clr T.g V.B) (Nat.mul S.nc (Nat.shiftLeft 1 (Nat.sub T.k S.n))))
  qs := compl S (known T.tr T.k e) (pts S T e V) T.k (bits 32 V.a) T.qs
def push (S : Sy) (T : St) (e : En) : St := pushV S T e (view S e T.ps)

/-- The numbers `n, ..., n+f-1`. -/
def upto (n f : Nat) : List Nat := Nat.rec (fun _ => []) (fun _ ih n => n :: ih (Nat.succ n)) f n
/-- `f` holds for all members. -/
def allR {α : Type} (l : List α) (f : α → Bool) : Bool := List.rec true (fun a _ ih => cond (f a) ih false) l
/-- The two lists together. -/
def app {α : Type} (l m : List α) : List α := List.rec m (fun a _ ih => a :: ih) l
/-- The added rays that lie in no base. -/
def loose (S : Sy) (T : St) : Nat := Nat.shiftLeft (Nat.shiftRight (clr (low T.k) T.cov) S.n) S.n

/-- The number of added rays of the list with at most two right angles is at most `s`. -/
def degs (ad s : Nat) (l : List Pt) : Bool :=
  List.rec (fun _ => true) (fun q _ ih s => cond (two (row ad q.k)) (Nat.rec false (fun s _ => ih s) s) (ih s)) l s
/-- One step of `flat`. -/
def half (g s : Nat) : Nat := Nat.lor g (Nat.shiftRight g s)
/-- The colourings that belong to the worlds `g`. -/
def flat (S : Sy) (g : Nat) : Nat :=
  Nat.land (half (half (half (half (half g (Nat.mul 16 S.nc)) (Nat.mul 8 S.nc)) (Nat.mul 4 S.nc)) (Nat.mul 2 S.nc)) S.nc) (low S.nc)
/-- The rays of the starting system that are 0 in one of the colourings `y` (bit `128 i + 32`). -/
def zeros (S : Sy) (y : Nat) : Nat := Nat.land (Nat.add (Nat.land (Nat.mul y ones) S.NC) all32) carry
/-- Every ray of the list is 0 in one of the worlds `g`. -/
def zeroP (g : Nat) (l : List Pt) : Bool := List.rec true (fun q _ ih => cond (Nat.beq (clr g q.c) 0) false ih) l
/-- Every ray is 0 in one of the worlds `g`. -/
def allZero (S : Sy) (l : List Pt) (g : Nat) : Bool := cond (Nat.beq (zeros S (flat S g)) S.K) (zeroP g l) false
/-- **The test of a complete system**: some added ray is in no base, or two have at most two right angles, or every ray is
0 in some colouring. -/
def final (S : Sy) (T : St) : Bool :=
  cond (Nat.beq (loose S T) 0) (cond (degs T.ad 1 T.ps) (allZero S T.ps T.g) true) true

/-- The added rays of the list that are 1 in all worlds `g`. -/
def oneP (g : Nat) (l : List Pt) : Nat :=
  List.rec 0 (fun q _ ih => cond (Nat.beq (clr g q.c) 0) (Nat.lor (Nat.shiftLeft 1 q.k) ih) ih) l
/-- In the worlds `g` at most two rays are always 1. -/
def twoOnes (S : Sy) (l : List Pt) (g : Nat) : Bool := two (Nat.lor (clr S.K (zeros S (flat S g))) (oneP g l))
/-- For each ray `u`: in the colourings in which it is 0 at most two rays are always 1. -/
def allPartners (S : Sy) (T : St) : Bool := allR (upto 0 T.k) fun u => twoOnes S T.ps (clr T.g (wd S u T.ps))

/-- The common perpendiculars of the last ray and the earlier ones. -/
def news (S : Sy) (A : St) : List En := compl S A.tr A.ps (Nat.pred A.k) (upto 0 (Nat.pred A.k)) []

/-- Two more rays `q`, `r`, of which `r` lies only in the base `{q, t, r}`; `V` is the view of `q`.  Whatever `r` is: every
ray is 0 in some colouring, for `r` can be 0 when `q` or `t` is 1. -/
def anyLast (S : Sy) (T : St) (V : Vw) (t : Nat) : Bool :=
  (fun h => cond (Nat.beq h 0) false (allZero S T.ps (Nat.lor h (clr T.g V.B)))) (clr (Nat.land T.g (wd S t T.ps)) V.F)
/-- The last ray `r` shares a base with `t` and the last ray `q` of `A`, and completes no other right angle. -/
def shared (S : Sy) (A : St) (t : Nat) : Bool :=
  cond (fresh A.tr t (Nat.pred A.k)) (final S (push S A (en S A.ps t (Nat.pred A.k)))) true
/-- The same for a ray `q` of which `V` is the view. -/
def both (S : Sy) (T : St) (q : En) (V : Vw) (t : Nat) : Bool := cond (anyLast S T V t) true (shared S (pushV S T q V) t)

/-- The last two rays complete no right angle and share a base with `t`; `q` is one of the rays which may be the next one. -/
def third (S : Sy) (T : St) (t : Nat) (q : En) : Bool :=
  cond (Nat.beq (Nat.land (pm q T.ps) (Nat.shiftLeft 1 t)) 0) true (both S T q (view S q T.ps) t)
/-- The same for every `t`. -/
def thirdL (S : Sy) (T : St) (q : En) : Bool := allR (bits 32 (view S q T.ps).a) fun t => both S T q (view S q T.ps) t

/-- The loose rays that `q` does not cover. -/
def rest (S : Sy) (T : St) (q : En) : Nat := clr (loose S T) (view S q T.ps).v

/-- The last two rays are `q` and `r`, and `r` completes no right angle of the earlier rays. -/
def share (S : Sy) (T : St) (q : En) : Bool :=
  allR (bits 32 (view S q T.ps).a) fun t => cond (Nat.beq (clr (rest S T q) (Nat.shiftLeft 1 t)) 0) (both S T q (view S q T.ps) t) true

/-- `q` and `r` are the last two rays.  The loose rays which `q` does not cover are at a right angle to `r`; those which
neither covers are at a right angle to both. -/
def pair (S : Sy) (T : St) (q r : En) : Bool :=
  cond (Nat.beq (clr (rest S T q) (pm r T.ps)) 0)
    (cond (Nat.beq (clr (Nat.land (rest S T q) (rest S T r)) (view S q T.ps).a) 0) (final S (push S (push S T q) r)) true) true
/-- Two members of the list are the last two rays. -/
def allPairs (S : Sy) (T : St) (L : List En) : Bool :=
  List.rec true (fun q L ih => cond (allR L (pair S T q)) ih false) L

/-- One more ray, a completion. -/
def last (S : Sy) (T : St) (q : En) : Bool := cond (Nat.beq (rest S T q) 0) (final S (push S T q)) true
/-- The last two rays, `U` the loose rays, at most two. -/
def lastTwo (S : Sy) (T : St) (N L : List En) (U : List Nat) : Bool :=
  and (allPairs S T L) (and (allR L (share S T)) (match U with
    | [] => allR N (thirdL S T)
    | [t] => allR N (third S T t)
    | _ => true))
/-- Three loose rays: one of the last two rays is at a right angle to two of them. -/
def three (S : Sy) (T : St) (L : List En) : Bool :=
  allR L fun q => cond (Nat.beq (drop1 (pm q T.ps)) 0) true
    (cond (last S T q) (cond (share S T q) (allR L (pair S T q)) false) false)
/-- **The end of the search**: one or two more rays; `L` are the completions, `N` the rays which may be the next one. -/
def leaf (S : Sy) (T : St) (N L : List En) : Bool :=
  cond (two (loose S T)) (and (allR L (last S T)) (lastTwo S T N L (bits 32 (loose S T)))) (three S T L)

/-- Try the rays of the list one after the other; the later ones remain possible afterwards. -/
def walk (f : St → List En → Bool) (S : Sy) (T : St) (L : List En) : Bool :=
  List.rec true (fun e es ih => cond ((fun A : St => f A (app es (news S A))) (push S T e)) ih false) L
/-- **The search.** `d` more rays are constructed one after the other; `L` are the rays which may be the next one. -/
def search (S : Sy) (O : List En) : Nat → St → List En → Bool
  | 0, T, L => leaf S T L (app T.qs O)
  | d + 1, T, L => and (allPartners S T) (and (allR (app T.qs O) (last S T)) (walk (search S O d) S T L))

end

end FiveMoreRays.Machine
