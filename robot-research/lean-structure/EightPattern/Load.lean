import EightPattern.Sound
import Lean

/-!
# Reading the tables

Two commands turn the text of the table files into definitions and theorems.  They are not trusted: every theorem is checked by the kernel, and the
kernel evaluates the checks `rootOK` and `treeOK`.

* `closed_tables k "…"`: closed tables number `k`, `k + 1`, …, one a line: `R s w` (`s = 1`: the certificate `w` is a strict one).
  Adds `g k : Root` and `g_good k`.
* `closed_tree m`: the binary tree `NB` of the tables `0, …, m - 1`, and `NB_good`.
* `unit_tree k "…"`: line 1 is the table of unit `k`, each further line a piece: `z t tree`; the last piece is the whole unit.  Adds `u k : Root`,
  `u_good k`.

A tree is written in Polish notation: `z`; `tijk`, `qijkl`: triangle, cycle of four; `nij` and nine trees; `s` and three trees; `ga b c d;`: closed
table number `a` (`ua …`: unit number `a`, `S…`: the pattern `shown8`) with orders `b`, `c` (inverse) and `d`; `pk;`: piece number `k` of this unit.
-/

namespace EightPattern
open Lean Elab Command

namespace Load

def nat (n : ℕ) : Expr := mkRawNatLit n
def bool (b : Bool) : Expr := if b then mkConst ``true else mkConst ``false
def tt : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)

def hexVal (c : Char) : ℕ := if c.isDigit then c.toNat - 48 else c.toNat - 87

structure P where
  s : ByteArray
  i : ℕ

abbrev M := StateT P (Except String)
def next : M Char := do
  let p ← get
  if h : p.i < p.s.size then set { p with i := p.i + 1 }; return Char.ofUInt8 p.s[p.i] else throw "end of the text"
def dig : M ℕ := return hexVal (← next)
/-- A number in base 16, up to a blank or a semicolon. -/
partial def num (a : ℕ := 0) : M ℕ := do
  let c ← next
  if c == ' ' || c == ';' || c == '\n' then return a else num (16 * a + hexVal c)

def entries (R : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun i => (List.range 8).filterMap fun j =>
    let d := (R >>> (3 * (9 * i + j))) % 8
    if i ≠ j ∧ d ≠ 0 then some (i, j, d) else none

def mkList (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a b => mkApp3 (mkConst ``List.cons [0]) ty a b) (mkApp (mkConst ``List.nil [0]) ty)

def ensE (R : ℕ) : Expr := mkList (mkConst ``En) ((entries R).map fun (i, j, d) => mkApp3 (mkConst ``En.mk) (nat i) (nat j) (nat d))

/-- The slots in use. -/
def useOf (t : ℕ) : ℕ := (entries t).foldl (fun U (i, _, d) => if d < 4 then U ||| (1 <<< (3 * i + d - 1)) else U) 0

partial def tree : M Expr := do
  let c ← next
  match c with
  | 'z' => return mkConst ``Tree.z
  | 't' => return mkApp3 (mkConst ``Tree.t) (nat (← dig)) (nat (← dig)) (nat (← dig))
  | 'q' => return mkApp4 (mkConst ``Tree.q) (nat (← dig)) (nat (← dig)) (nat (← dig)) (nat (← dig))
  | 'g' => let k ← num; return mkApp4 (mkConst ``Tree.r) (nat (2 * k + 1)) (nat (← num)) (nat (← num)) (nat (← num))
  | 'u' => let k ← num; return mkApp4 (mkConst ``Tree.r) (nat (2 * k + 2)) (nat (← num)) (nat (← num)) (nat (← num))
  | 'S' => return mkApp4 (mkConst ``Tree.r) (nat 0) (nat (← num)) (nat (← num)) (nat (← num))
  | 'p' => return mkApp (mkConst ``Tree.p) (nat (← num))
  | 's' => return mkApp3 (mkConst ``Tree.s) (← tree) (← tree) (← tree)
  | 'n' => do
    let mut e := mkApp2 (mkConst ``Tree.n) (nat (← dig)) (nat (← dig))
    for _ in [0:9] do e := mkApp e (← tree)
    return e
  | c => throw s!"unexpected {c}"

def run {α : Type} (m : M α) (s : String) : CommandElabM α :=
  match (m.run ⟨s.toUTF8, 0⟩) with
  | .ok (a, _) => return a
  | .error e => throwError e

def thm (n : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .thmDecl { name := n, levelParams := [], type, value }
def df (n : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }

def gN (k : ℕ) : Name := .num `EightPattern.g k
def gG (k : ℕ) : Name := .num `EightPattern.g_good k
def uN (k : ℕ) : Name := .num `EightPattern.u k
def uG (k : ℕ) : Name := .num `EightPattern.u_good k
def bN (k : ℕ) : Name := .num `EightPattern.nb k
def bG (k : ℕ) : Name := .num `EightPattern.nb_good k

def root (u : Bool) (R : ℕ) : Expr := mkApp3 (mkConst ``Root.mk) (bool u) (nat R) (ensE R)

/-- The tree of all tables, in the order of `BT.get`: the table `k` is above the tables `k + s` and `k + 2 s`, where `s = stride k`. -/
def stride (k : ℕ) : ℕ := 2 ^ Nat.log2 (k + 1)

/-- The part below `k` of the tree of the tables `0, …, m - 1`, with the proof that they are closed. -/
partial def heap (n g : ℕ → Name) (m k : ℕ) : Expr × Expr :=
  if k < m then
    let (a, ha) := heap n g m (k + stride k)
    let (b, hb) := heap n g m (k + 2 * stride k)
    (mkApp3 (mkConst ``BT.n) (mkConst (n k)) a b, mkApp6 (mkConst ``good_n) (mkConst (n k)) a b (mkConst (g k)) ha hb)
  else (mkConst ``BT.e, mkConst ``good_e)

def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")
def lines (s : String) : List String := (s.splitOn "\n").filter (· ≠ "")

elab "closed_tables " k:num s:str : command => do
  let mut i := k.getNat
  for l in lines s.getString do
    let [r, b, w] := words l | throwError "three numbers expected"
    let R ← run num (r ++ ";")
    let W ← run num (w ++ ";")
    df (gN i) (mkConst ``Root) (root false R)
    thm (gG i) (mkApp (mkConst ``Root.Good) (mkConst (gN i)))
      (mkApp4 (mkConst ``good_of_cert) (mkConst (gN i)) (bool (b == "1")) (nat W) tt)
    i := i + 1

elab "closed_tree " m:num : command => do
  let m := m.getNat
  for j in [0:m] do
    let k := m - 1 - j
    let sub := fun i => if i < m then (mkConst (bN i), mkConst (bG i)) else (mkConst ``BT.e, mkConst ``good_e)
    let (a, ha) := sub (k + stride k)
    let (b, hb) := sub (k + 2 * stride k)
    df (bN k) (mkConst ``BT) (mkApp3 (mkConst ``BT.n) (mkConst (gN k)) a b)
    thm (bG k) (mkApp (mkConst ``BT.Good) (mkConst (bN k))) (mkApp6 (mkConst ``good_n) (mkConst (gN k)) a b (mkConst (gG k)) ha hb)

/-- Pieces `z t tree`, each checked with the closed tables, the units below `k`, and the pieces before it; the name of the last one and its table. -/
def pieces (k : ℕ) (pre : Name) (ls : List String) : CommandElabM (Name × ℕ) := do
  let (ub, hub) := heap uN uG k 0
  let bn := .str pre "B"
  let bg := .str pre "B_good"
  df bn (mkConst ``BT) (mkApp3 (mkConst ``BT.n) (mkConst ``shownRoot) (mkConst (bN 0)) ub)
  thm bg (mkApp (mkConst ``BT.Good) (mkConst bn)) (mkApp6 (mkConst ``good_n) (mkConst ``shownRoot) (mkConst (bN 0)) ub (mkConst ``shown_good) (mkConst (bG 0)) hub)
  let pr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
  let mut done : Array (ℕ × ℕ × Name) := #[]
  for l in ls do
    let [z, t, refs, tr] := words (l.replace "_" "\x01") | throwError "four words expected"
    let z ← run num (z ++ ";")
    let t ← run num (t ++ ";")
    let T ← run tree (tr.replace "\x01" " ")
    let mut L := mkApp (mkConst ``List.nil [0]) pr
    let mut hL := mkConst ``bad_nil
    for r in ((refs.splitOn ",").filterMap String.toNat?).reverse do
      let some (z', t', n) := done[r]? | throwError "unknown piece"
      hL := mkApp5 (mkConst ``bad_cons) (nat z') (nat t') L (mkConst n) hL
      L := mkApp3 (mkConst ``List.cons [0]) pr (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (nat z') (nat t')) L
    let n := .num (.str pre "p") done.size
    thm n (mkApp2 (mkConst ``Bad8) (nat z) (nat t))
      (mkAppN (mkConst ``tree_bad) #[mkConst bn, mkConst bg, L, hL, T, nat z, nat t, nat (useOf t), tt])
    done := done.push (z, t, n)
  let some (_, t, n) := done.back? | throwError "no piece"
  return (n, t)

elab "unit_tree " k:num s:str : command => do
  let k := k.getNat
  let (n, R) ← pieces k (.num `EightPattern.unit k) (lines s.getString)
  df (uN k) (mkConst ``Root) (root true R)
  thm (uG k) (mkApp (mkConst ``Root.Good) (mkConst (uN k))) (mkApp4 (mkConst ``unit_good) (nat R) (ensE R) tt (mkConst n))

/-- The last tree, for the table `start`: adds `EightPattern.last`. -/
elab "last_tree " k:num s:str : command => do
  let (n, t) ← pieces k.getNat `EightPattern.lastTree (lines s.getString)
  thm `EightPattern.last (mkApp2 (mkConst ``Bad8) (nat 2) (nat t)) (mkConst n)

/-- The closed table of unit `k`, and the theorem about it. -/
elab "unit% " k:num : term => return mkConst (uN k.getNat)
elab "unit_good% " k:num : term => return mkConst (uG k.getNat)

end Load
end EightPattern
