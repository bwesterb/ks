import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# The finite calculation: the program

A graph on the eleven bases `0, …, 10` is a list of codes `11 i + j`, `i < j`, one for every edge (a centre in the bases `i` and `j`).
Only functions here; `CheckerSound.lean` proves what they mean.  Everything is arithmetic with natural numbers, for the kernel.
-/

namespace ElevenThrough28

/-- `k n`, with `n` computed first. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

/-! ### Graphs -/

/-- The number of edges at `i`. -/
def deg : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: es, i => (if Nat.beq (c / 11) i || Nat.beq (c % 11) i then 1 else 0) + deg es i

/-- The matrix of the graph: bit `11 i + j`. -/
def mat : List ℕ → ℕ → ℕ
  | [], A => A
  | c :: es, A => force (A ||| (1 <<< c) ||| (1 <<< (11 * (c % 11) + c / 11))) fun A => mat es A

/-- The neighbours of the set `S` (bits), looking at the first `n` vertices. -/
def nbs (A S : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => if S.testBit n then force (acc ||| ((A >>> (11 * n)) % 2048)) fun acc => nbs A S n acc else nbs A S n acc

/-! ### The list of graphs is complete -/

/-- Digit `i` (base 16) of a permutation. -/
def pdig (p i : ℕ) : ℕ := (p >>> (4 * i)) % 16

/-- The digits below `n` are different and less than 11: `acc` collects their bits. -/
def isPerm (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, acc => force (pdig p n) fun d => Nat.blt d 11 && !(acc.testBit d) && force (acc ||| (1 <<< d)) fun acc => isPerm p n acc

/-- The first `w` edges of `t` (base 128) are carried by `p` into the graph with the matrix `A`. -/
def maps (A p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | w + 1, t => force (t % 128) fun c => A.testBit (11 * pdig p (c / 11) + pdig p (c % 11)) && force (t / 128) fun t => maps A p w t

/-- The edges of `t`: `w` digits in base 128. -/
def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | w + 1, t => force (t % 128) fun c => c :: force (t / 128) fun t => dec w t

/-- The graph number `i` of a level: 112 bits. -/
def gr (L i : ℕ) : ℕ := (L >>> (112 * i)) % (2 ^ 112)

/-- The codes are increasing, with `i < j < 11`. -/
def okCodes : ℕ → List ℕ → Bool
  | _, [] => true
  | l, c :: es => Nat.ble l c && Nat.blt (c / 11) (c % 11) && Nat.blt c 121 && okCodes (c + 1) es

/-- All `b < n` (downwards): if `a - b` may be added (bit of `F` is 0), the next entry of `T` (52 bits: number of the graph, permutation) shows
that the larger graph is one of the first `N` of the list `L`; `K` continues with the rest. -/
def addB (A L N w a F : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, T, K => K T
  | b + 1, T, K =>
    if Nat.ble b a || F.testBit b then addB A L N w a F b T K
    else force (T % 2 ^ 44) fun p => force ((T >>> 44) % 256) fun i =>
      Nat.blt i N && isPerm p 11 0 && (force (A ||| (1 <<< (11 * a + b)) ||| (1 <<< (11 * b + a))) fun A' => force (gr L i) fun t => maps A' p (w + 1) t) &&
        force (T >>> 52) fun T => addB A L N w a F b T K

/-- The vertices with three neighbours. -/
def full (es : List ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => if Nat.ble 3 (deg es n) then force (acc ||| (1 <<< n)) fun acc => full es n acc else full es n acc

/-- All `a < n`. -/
def addA (A L N w D : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | a + 1, T =>
    if D.testBit a then addA A L N w D a T
    else force (nbs A (1 <<< a) 11 0) fun N1 => force (nbs A N1 11 0) fun N2 => force (nbs A N2 11 0) fun N3 =>
      force (N1 ||| N2 ||| N3 ||| D) fun F => addB A L N w a F 11 T fun T => addA A L N w D a T

/-- One graph `g` (packed) with `w` edges and its entries `T`. -/
def stepOk (L N w g T : ℕ) : Bool :=
  force (mat (dec w g) 0) fun A => force (full (dec w g) 11 0) fun D => addA A L N w D 11 T

/-- The graphs number `i, i+1, …` of the level `L0` have all their extensions in the level `L1`. -/
def levelOk (L0 L1 N w : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, T :: Ts => stepOk L1 N w (gr L0 i) T && levelOk L0 L1 N w (i + 1) Ts

/-- The graphs below `n` of a level are lists of codes. -/
def codesOk (L w : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => okCodes 0 (dec w (gr L i)) && codesOk L w i

/-! ### The conditions on the degrees of the centres -/

/-- The rows `(m, q, P)` of a centre; `a ≥ b`: the numbers of its centre mates in its two bases.  `P = R - 73990 m - 36995 q - 44920 z`. -/
def rows : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, 0 => [(0, 0, 15750), (1, 0, 98640), (1, 1, 67320), (2, 0, 168280), (2, 1, 134960), (2, 2, 108140), (3, 0, 139520), (3, 1, 126100),
      (4, 0, 88560)]
  | 1, 0 => [(0, 0, 152229), (1, 0, 194720), (1, 1, 171400), (2, 0, 217560), (2, 1, 203040), (3, 0, 148660)]
  | 1, 1 => [(0, 0, 217160), (1, 0, 303800), (1, 1, 270480), (2, 0, 231340)]
  | 2, 0 => [(0, 0, 217160), (1, 0, 244150), (1, 1, 204480), (2, 0, 242620)]
  | 2, 1 => [(0, 0, 324240), (1, 0, 331380)]
  | 2, 2 => [(0, 0, 434320)]
  | _, _ => []

/-- What the table row is worth for the base conditions; digits: `∑ k`, `∑ (z+q)`, number of centres with no side ray, with one, with `k ≤ 2`, `q < m`. -/
def val (z m q : ℕ) : ℕ → ℕ
  | 0 => z + m + q
  | 1 => z + q
  | 2 => if Nat.beq (m + z) 1 then 1 else 0
  | 3 => if Nat.beq (m + z) 2 then 1 else 0
  | _ => if Nat.ble (z + m + q) 2 && Nat.blt q m then 1 else 0

/-- Place `t = 5 i + f` for the base `i`, `t = 55` for the total of the last digit. -/
def place (c z m q t : ℕ) : ℕ :=
  if Nat.beq t 55 then val z m q 4
  else if Nat.beq (t / 5) (c / 11) || Nat.beq (t / 5) (c % 11) then val z m q (t % 5) else 0

/-- The packed contribution of a centre. -/
def pack (c z m q : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | t + 1, acc => force (acc + place c z m q t * 32 ^ t) fun acc => pack c z m q t acc

/-- An arbitrary number below `2 ^ 59`: the last 64 bits of the packed sums.  The kernel hashes a number by its last 64 bits; without this the
sums of different assignments have equal hashes, and the check is a hundred times slower. -/
def mix (c m q : ℕ) : ℕ := ((c + 1) * 1000003 * (m * 7919 + q * 104729 + 1) * 6364136223846793) % 2 ^ 59

/-- A row with its contribution. -/
structure Opt where
  m : ℕ
  q : ℕ
  p : ℕ
  low : ℕ
  inc : ℕ

/-- All rows of a list, computed. -/
def mkOpts (c z : ℕ) : List (ℕ × ℕ × ℕ) → (List Opt → Bool) → Bool
  | [], K => K []
  | (m, q, p) :: r, K => force (pack c z m q 56 0 * 2 ^ 64 + mix c m q) fun x => force (if Nat.ble (z + m + q) 2 then 1 else 0) fun l =>
      mkOpts c z r fun r => K (⟨m, q, p, l, x⟩ :: r)

/-- The largest `P`. -/
def maxP : List Opt → ℕ → ℕ
  | [], a => a
  | o :: r, a => force (if Nat.ble a o.p then o.p else a) fun a => maxP r a

/-- An edge with its rows, the largest `P` and the largest number of `k ≤ 2` of the edges from here on. -/
structure Lev where
  opts : List Opt
  sufP : ℕ
  sufL : ℕ

/-- The table of all edges `es` of the graph `g`. -/
def mkLevs (g : List ℕ) : List ℕ → (List Lev → ℕ → ℕ → Bool) → Bool
  | [], K => K [] 0 0
  | c :: es, K => force (deg g (c / 11) - 1) fun a => force (deg g (c % 11) - 1) fun b => force (a + b) fun z =>
      mkOpts c z (if Nat.ble b a then rows a b else rows b a) fun o => mkLevs g es fun r p l =>
        force (maxP o 0 + p) fun p' => force ((if Nat.ble z 2 then 1 else 0) + l) fun l' => K (⟨o, p', l'⟩ :: r) p' l'

/-- The least possible number of missing contacts of a base with two centres: `K` their `k`; `n0`, `n1` the numbers of centres with no side
ray and with one; `(mc, qc)` the private ray. -/
def need (n0 n1 mc : ℕ) : ℕ :=
  if Nat.blt 0 n0 || Nat.beq mc 0 then 4
  else force (n1 + if Nat.beq mc 1 then 1 else 0) fun n => if Nat.ble 2 n then 3 else if Nat.beq n 1 then 2 else 0

/-- The minimum over the possible degrees of the private ray. -/
def two (K n0 n1 : ℕ) (cov low : Bool) : ℕ :=
  if (cov && Nat.ble (K + 3 + need n0 n1 3) 10) || (low && Nat.ble (K + 3 + need n0 n1 2) 10) then 7 - K
  else if Nat.ble (K + 2 + need n0 n1 2) 10 || Nat.ble (K + 2 + need n0 n1 1) 10 then 8 - K
  else if Nat.ble (K + 1 + need n0 n1 1) 10 then 9 - K
  else if Nat.ble (K + need n0 n1 0) 10 then 10 - K else 99

/-- Digit `f` of the base `i`. -/
def dg (x i f : ℕ) : ℕ := (x >>> (64 + 5 * (5 * i + f))) % 32

/-- The least number of missing contacts at the base `i` of degree `d`. -/
def least (w x i d : ℕ) : ℕ :=
  if Nat.beq d 3 then 13 - dg x i 0
  else two (dg x i 0) (dg x i 2) (dg x i 3) (Nat.ble w (dg x i 1)) (Nat.blt (dg x i 4) (dg x 11 0))

/-- The sum of the least numbers over the vertices of the list `V` with bit in `W`; also the set of those with a positive number. -/
def total (w x W : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | [], t, p, K => K t p
  | (i, d) :: V, t, p, K => if W.testBit i then
      force (least w x i d) fun g => force (t + g) fun t => force (if Nat.beq g 0 then p else p ||| (1 <<< i)) fun p => total w x W V t p K
      else total w x W V t p K

/-- The number of `j < n` in `W` with bit `11 i + j` of `Al`. -/
def cntJ (Al W i : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc => if W.testBit j && Al.testBit (11 * i + j) then force (acc + 1) fun acc => cntJ Al W i j acc else cntJ Al W i j acc

/-- The number of pairs `j < i < n` in `W` that may miss. -/
def cntI (Al W : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => if W.testBit i then force (cntJ Al W i i acc) fun acc => cntI Al W i acc else cntI Al W i acc

/-- The bound (4) for the set of a sum `T` of least numbers with `e` pairs that may miss, and `L` missing contacts outside. -/
def bound (L T e : ℕ) : ℕ := L + if Nat.ble ((T + 1) / 2) (T - e) then T - e else (T + 1) / 2

/-- Pairs of vertices that may miss: different, not adjacent, without a common neighbour. -/
def allow (A : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => force (nbs A (1 <<< i) 11 0) fun N => force (nbs A N 11 0) fun N2 =>
      force (acc ||| ((2047 - (N ||| N2 ||| (1 <<< i))) <<< (11 * i))) fun acc => allow A i acc

/-- The bases of degree at least two, with the degree. -/
def big (g : List ℕ) : ℕ → List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool
  | 0, acc, K => K acc
  | i + 1, acc, K => force (deg g i) fun d => if Nat.ble 2 d then big g i ((i, d) :: acc) K else big g i acc K

/-- The number of elements of `S` below `n`. -/
def card (S : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => if S.testBit i then force (acc + 1) fun acc => card S i acc else card S i acc

/-- The number of edges inside `S`. -/
def inside (S : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | c :: es, acc => if S.testBit (c / 11) && S.testBit (c % 11) then force (acc + 1) fun acc => inside S es acc else inside S es acc

/-- No vertex of degree three has all its neighbours in `S`. -/
def noTrans (A S : ℕ) (g : List ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => (!(Nat.beq (deg g i) 3) || !(Nat.beq (nbs A (1 <<< i) 11 0 ||| S) S)) && noTrans A S g i

/-- The number of contacts that are missing in the selection `S`, by 057g, h, k, i. -/
def amount (g : List ℕ) (A S : ℕ) : ℕ :=
  if noTrans A S g 11 then
    force (card S 11 0) fun n => force (inside S g 0) fun e =>
      if Nat.beq n 7 then 2 - e else if Nat.beq e 0 then (if Nat.beq n 8 then 4 else if Nat.beq n 9 then 6 else 0) else 0
  else 0

/-! #### Pairs of centres -/

/-- `c`, `c'` may be an extra pair: the four pairs of their bases may miss. -/
def far (Al c c' : ℕ) : Bool :=
  Al.testBit (11 * (c / 11) + c' / 11) && Al.testBit (11 * (c / 11) + c' % 11) && Al.testBit (11 * (c % 11) + c' / 11) &&
    Al.testBit (11 * (c % 11) + c' % 11)

/-- The possible centres `(c', k')` for a pair with the centre `c` of `k`. -/
def cands (Al c k : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | (c', _, k') :: r => if Nat.ble (k + k') 7 && far Al c c' then c' :: cands Al c k r else cands Al c k r

/-- The number of centres that can only be paired with `c'`. -/
def forced (Al c' : ℕ) (all : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (c, _, k) :: r => (match cands Al c k all with
      | [d] => if Nat.beq d c' then 1 else 0
      | _ => 0) + forced Al c' all r

/-- Every centre of the list has a possible partner. -/
def pairs1 (Al : ℕ) (all : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (c, _, k) :: r => !(cands Al c k all).isEmpty && pairs1 Al all r

/-- No centre is the only possible partner of too many. -/
def pairs2 (Al : ℕ) (all : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (c, q, _) :: r => Nat.ble (forced Al c all all) q && pairs2 Al all r

/-- The centres `(c, q, k)` with `q > 0`. -/
def mkAll : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | (c, z) :: cz, (m, q) :: sel => if Nat.beq q 0 then mkAll cz sel else (c, q, z + m + q) :: mkAll cz sel
  | _, _ => []

/-- The list with all numbers computed. -/
def out : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → Bool) → Bool
  | [], K => K []
  | (c, q, k) :: r, K => force c fun c => force q fun q => force k fun k => out r fun r => K ((c, q, k) :: r)

/-- The sum of `q`. -/
def sumQ : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (_, q, _) :: r => q + sumQ r

/-! #### The search -/

/-- The data of one graph. -/
structure Dat where
  w : ℕ
  Al : ℕ
  V : List (ℕ × ℕ)
  V2 : ℕ
  /-- missing contacts among all bases, among those outside `V2`, and the pairs of `V2` that may miss -/
  L0 : ℕ
  L2 : ℕ
  e2 : ℕ
  /-- further sets `W` with the missing contacts outside -/
  Ws : List (ℕ × ℕ)

/-- One of the sets works: `r < 73990 bound`. -/
def anyW (D : Dat) (x r : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (W, L) :: Ws => (total D.w x W D.V 0 0 fun t _ => force (cntI D.Al W 11 0) fun e => Nat.blt r (73990 * bound L t e)) || anyW D x r Ws

/-- A final assignment: `r` is the right side of (2) less the constants, `x` the packed sums, `sel` the choices `(m, q)`, `fin` a list of the
outputs `(choices, U)`. -/
def leaf (D : Dat) (cz : List (ℕ × ℕ)) (fin : List (List (ℕ × ℕ) × ℕ)) (r x : ℕ) (sel : List (ℕ × ℕ)) : Bool :=
  Nat.blt r (73990 * D.L0) ||
  total D.w x 2047 D.V 0 0 fun t p =>
    Nat.blt r (73990 * bound D.L2 t D.e2) ||
    (force (cntI D.Al p 11 0) fun e => Nat.blt r (73990 * bound D.L2 t e)) ||
    anyW D x r D.Ws ||
    (out (mkAll cz sel) fun all => !(Nat.beq (sumQ all % 2) 0) || !(pairs1 D.Al all all && pairs2 D.Al all all)) ||
    fin.any fun f => (f.1 == sel) && Nat.ble f.2 (bound D.L2 t D.e2 |> fun b => if Nat.ble b D.L0 then D.L0 else b) &&
      Nat.blt r (73990 * f.2 + 73990)
      && Nat.blt r (73990 * f.2 + 88940)

/-- All rows of the first edge, then the others.  `a`: the sum of the `P` so far (with the constants), `l`: the number of `k ≤ 2`. -/
def dfs (D : Dat) (cz : List (ℕ × ℕ)) (fin : List (List (ℕ × ℕ) × ℕ)) (C : ℕ) : List Lev → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | [], a, l, x, sel => force (a + 2860 * (l * (l - 1))) fun a => Nat.blt a C || force (a - C) fun r => leaf D cz fin r x sel.reverse
  | v :: vs, a, l, x, sel =>
    (force (l + v.sufL) fun n => Nat.blt (a + v.sufP + 2860 * (n * (n - 1))) (C + 73990 * D.L0)) ||
      v.opts.all fun o => force (a + o.p) fun a => force (l + o.low) fun l => force (x + o.inc) fun x => dfs D cz fin C vs a l x ((o.m, o.q) :: sel)

/-- The certificate of a graph: a selection, a selection outside `V2`, further sets with a selection outside. -/
abbrev Cert := ℕ × ℕ × List (ℕ × ℕ)

/-- The further sets, with the numbers of missing contacts outside. -/
def mkWs (g : List ℕ) (A : ℕ) : List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool
  | [], K => K []
  | (W, S) :: r, K => force (if Nat.beq (W &&& S) 0 then amount g A S else 0) fun L => mkWs g A r fun r => K ((W, L) :: r)

/-- The bits of the list `V`. -/
def bits : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, _) :: V => (1 <<< i) ||| bits V

/-- The list with all numbers computed. -/
def outL : List ℕ → (List ℕ → Bool) → Bool
  | [], K => K []
  | c :: r, K => force c fun c => outL r fun r => K (c :: r)

/-- The same for pairs. -/
def outP : List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool
  | [], K => K []
  | (c, z) :: r, K => force c fun c => force z fun z => outP r fun r => K ((c, z) :: r)

/-- The edges with their `z`. -/
def withZ (g : List ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | c :: es => (c, (deg g (c / 11) - 1) + (deg g (c % 11) - 1)) :: withZ g es

/-- **The check of one graph.** -/
def graphOk (g : List ℕ) (c : Cert) (fin : List (List (ℕ × ℕ) × ℕ)) : Bool :=
  outL g fun g => force (mat g 0) fun A => force (allow A 11 0) fun Al => force (amount g A c.1) fun L0 => force g.length fun w =>
    force (488280 * w) fun C => mkLevs g g fun vs p l =>
      Nat.blt (1602085 + p + 2860 * (l * (l - 1))) (C + 73990 * L0) ||
      big g 11 [] fun V => force (bits V) fun V2 => force (if Nat.beq (V2 &&& c.2.1) 0 then amount g A c.2.1 else 0) fun L2 =>
        force (cntI Al V2 11 0) fun e2 => mkWs g A c.2.2 fun Ws => outP (withZ g g) fun cz =>
          dfs ⟨w, Al, V, V2, L0, L2, e2, Ws⟩ cz fin C vs 1602085 0 0 []

/-- The graphs number `i, i+1, …` of the level `L`. -/
def graphsOk (L w : ℕ) (fin : ℕ → List (List (ℕ × ℕ) × ℕ)) : ℕ → List Cert → Bool
  | _, [] => true
  | i, c :: cs => graphOk (dec w (gr L i)) c (fin i) && graphsOk L w fin (i + 1) cs

end ElevenThrough28
