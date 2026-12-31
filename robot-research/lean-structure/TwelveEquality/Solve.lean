import TwelveEquality.Chain
import TwelveEquality.Certificates

/-!
# The command `only_known n₀ n₁ n₂ n₃`

It writes the clauses of one instance to a file, runs the SAT solver `cadical` that is part of the Lean
distribution, reads its proof (LRAT) and turns it into Lean definitions that the kernel checks: one
constant for every clause used.  Nothing here has to be trusted.
-/

open Lean Elab Command Meta

namespace TwelveEquality.Solve

open TwelveInterior (Row Cand Inst Tb pos cyc oc)

/-- Literals are `2 v` and `2 v + 1` here (`v`: number of the variable). -/
abbrev Cl := Array Nat

inductive Src
  | ax (d : Desc)
  | row (a S : Nat)

instance : Inhabited Src := ⟨.row 0 0⟩

structure State where
  C : Nat
  vars : Array Nat := #[]            -- codes
  idx : Std.HashMap Nat Nat := {}
  cls : Array Cl := #[]
  src : Array Src := #[]

abbrev M := StateM State

def var (n : Nat) : M Nat := do
  match (← get).idx[n]? with
  | some k => return k
  | none =>
    modifyGet fun s => (s.vars.size, { s with vars := s.vars.push n, idx := s.idx.insert n s.vars.size })

def ax (d : Desc) : M Unit := do
  let c := (← get).C
  let ls ← (d.lits c).mapM fun l => return 2 * (← var (l / 2)) + l % 2
  modify fun s => { s with cls := s.cls.push ls.toArray, src := s.src.push (.ax d) }

def perms : List (List Nat) :=
  let r := [0, 1, 2, 3]
  r.flatMap fun a => r.flatMap fun b => r.flatMap fun c => r.filterMap fun d =>
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then some [a, b, c, d] else none

/-- All lists of `k` different members. -/
def arr : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, l => l.flatMap fun a => (arr k (l.filter (· ≠ a))).map (a :: ·)

instance : Inhabited Desc := ⟨.used 0⟩
instance : Inhabited KnownCert := ⟨⟨[], 0, 0, [], 0, [], [], []⟩⟩

/-- One copy of a certificate: the exchange number `gi` of the octants, and the ray `v` goes to the digit number
`v` of `mp` in base 16. -/
def copyOf (d : Desc) (gi mp : Nat) : Desc :=
  let g := perms[gi]!
  let m := fun v => mp / 16 ^ v % 16
  let lb := fun i => g[0]! ^^^ g[i]!
  let o : Bool := lb 2 == cyc (lb 1)
  let r1 := fun (z : ℤ × Row) => match z.2 with
    | .q i x y => ((if o == pos g[0]! (lb i) then z.1 else -z.1), Row.q (lb i) (m x) (m y))
    | .e b x y => (z.1, Row.e (b == o) (m x) (m y))
  match d with
  | .lin l => .lin (l.map r1)
  | .comp b x y b' x' y' m1 l1 m2 l2 => .comp (b == o) (m x) (m y) (b' == o) (m x') (m y') m1 (l1.map r1) m2 (l2.map r1)
  | .chain F r l dm =>
    let df := fun (d : Df) => (⟨d.b == o, m d.x, m d.y, d.b' == o, m d.x', m d.y'⟩ : Df)
    .chain (F.map fun a => (r1 (1, a)).2) (r.map fun s => ⟨df s.d, s.n₁, s.n₂, s.l.map r1, s.dm⟩) (l.map r1) dm
  | .imp k i x y l => match r1 (k, .q i x y) with
    | (k', .q i' x' y') => .imp k' i' x' y' (l.map r1)
    | _ => d
  | _ => d

/-- All orders of a list. -/
def orders (l : List Nat) : List (List Nat) := arr l.length l

/-- The numbers `g`, `σ`, and the rays of the list for given exponents of `|s|`, `|t|` (plus 2). -/
def findPlace (c : Nat) (a b : Nat → Nat) : Option (Bool × Nat × Nat × List Nat) := Id.run do
  for L in [false, true] do
    for σ in List.range 6 do
      for g in List.range 4 do
        let zs := (List.range 12).map fun v => (theList L).findIdx? fun z => parOk (2 * g) σ (oc c v) (a v) (b v) z
        if zs.all Option.isSome then return some (L, 2 * g, σ, zs.map (·.getD 0))
  return none

/-- A copy of a `known` clause; `gi`, `mp` as in `copyOf`. -/
def knownCopy (c : Nat) (k : KnownCert) (gi mp : Nat) : Option Desc := Id.run do
  let g := perms[gi]!
  let lb := fun i => g[0]! ^^^ g[i]!
  let o : Bool := lb 2 == cyc (lb 1)
  let inv := fun j => if lb 1 == j then 1 else if lb 2 == j then 2 else 3
  -- new `lⱼ` of the image of `v` is `± l_(inv j)` of `v`
  let sgn : ℤ := if o then 1 else -1
  let m := (Array.range 12).map fun v => mp / 16 ^ v % 16
  let w := (List.range 12).foldl (fun w v => w.set! m[v]! v) (Array.replicate 12 0)
  -- `vᵢ` of the old ray is `±` the new `v`
  let qs := k.F.map fun r => match r with
    | .q i x y => ((if o == pos g[0]! (lb i) then (1 : ℤ) else -1), Row.q (lb i) m[x]! m[y]!)
    | .e b x y => ((1 : ℤ), Row.e b m[x]! m[y]!)
  let F := qs.map (·.2)
  let fx := fun (l : List ℤ) => (l.zip qs).map fun (a, z) => a * z.1
  let (x, y) := (m[k.x]!, m[k.y]!)
  -- if the orientation changes, the two exponents change places; both are `-log 2`
  let swap := fun (cc : ℤ) (l : List ℤ) => if o then l else (l.zip k.m0).map fun (a, b) => k.d0 * a - cc * b
  let fd : ℤ := if o then 1 else k.d0
  let m0 := fx (if o then k.m0 else k.m0.map (-·))
  let ex := fun z j => sgn * (k.ex[w[z]!]!)[inv j - 1]!
  let a := fun z => (2 - ex z 3).toNat
  let b := fun z => (2 + ex z 2).toNat
  let some (L, gg, σ, zs) := findPlace c a b | return none
  let co := (List.range 12).map fun z =>
    let (k3, c3, m3) := (k.co[w[z]!]!)[inv 3 - 1]!
    let (k2, c2, m2) := (k.co[w[z]!]!)[inv 2 - 1]!
    { ks := -sgn * fd * k3, cs := fd * c3, ms := fx (swap c3 m3), kt := sgn * fd * k2, ct := fd * c2, mt := fx (swap c2 m2),
      a := a z, b := b z, z := zs[z]! : Co }
  return some (.known L gg σ x y F k.d0 m0 co)

/-- All clauses of the instance. -/
def generate (crt : Cert) : M Unit := do
  let c := (← get).C
  let R := List.range 12
  let ob := cands c
  for d in ob do discard <| var d.n
  let df := pairs.filter fun e => oc c e.1 != oc c e.2
  for i in [1, 2, 3] do
    for (x, y) in pairs do
      ax (.tot i x y); ax (.q1 i x y); ax (.q2 i x y); ax (.q3 i x y)
    for x in R do for y in R do for z in R do
      if x ≠ y ∧ y ≠ z ∧ x ≠ z then ax (.tr i x y z)
  for (x, y) in df do
    ax (.g1 true x y); ax (.g1 false x y); ax (.d1 x y); ax (.d2 x y); ax (.d3 x y)
  let dv := fun x y => oc c x != oc c y
  for (a, b) in pairs do
    for (e, f) in pairs do
      if a < e ∧ b ≠ e ∧ b ≠ f ∧ a ≠ f && dv a e && dv a f && dv b e && dv b f then ax (.g2 a b e f)
    for i in [1, 2, 3] do
      if pos (oc c a) i == pos (oc c b) i then
        for z in R do if dv a z && dv b z then ax (.g4 i a b z)
    if !dv a b then
      ax (.g5a 1 2 a b); ax (.g5a 1 3 a b); ax (.g5a 2 3 a b)
      for (u, v) in [(a, b), (b, a)] do
        ax (.g5b 1 2 3 u v); ax (.g5b 1 3 2 u v); ax (.g5b 2 3 1 u v); ax (.g5c u v)
      if b = a + 1 then ax (.sym a b)
  for x in R do ax (.used x)
  for d in ob do
    let n := d.n
    let u := n / 16 % 16; let v := n / 256 % 16; let w := n / 4096 % 16; let z := n / 65536 % 16
    match n % 16 with
    | 4 => ax (.t1 u v w); ax (.t2 u v w); ax (.t3 u v w)
    | 5 => ax (.m1 u v w); ax (.m2 u v w)
    | 6 => ax (.o1 u v w z); ax (.o2 u v w z); ax (.o3 u v w z)
    | _ => pure ()
  let sz := (List.range 4).map fun o => R.filter fun x => oc c x == o
  let mut seen : Std.HashSet (List Nat) := {}
  for (k, gi, mp) in crt.copies do
    let d' := copyOf (crt.certs[k]!) gi mp
    let ls ← (d'.lits c).mapM fun l => return 2 * (← var (l / 2)) + l % 2
    let key := (ls.toArray.qsort (· < ·)).toList.eraseDups
    unless seen.contains key do
      seen := seen.insert key
      modify fun s => { s with cls := s.cls.push key.toArray, src := s.src.push (.ax d') }
  if sz.map List.length = [3, 3, 3, 3] then
    for (k, gi, mp) in crt.known do
      let some d' := knownCopy c (knowns[k]!) gi mp | continue
      let ls ← (d'.lits c).mapM fun l => return 2 * (← var (l / 2)) + l % 2
      let key := (ls.toArray.qsort (· < ·)).toList.eraseDups
      unless seen.contains key do
        seen := seen.insert key
        modify fun s => { s with cls := s.cls.push key.toArray, src := s.src.push (.ax d') }
  let obA := ob.toArray
  for a in [1, 2, 3] do
    for S in List.range (2 ^ 12) do
      let mut r : Cl := #[]
      for h : k in [0:obA.size] do
        if obA[k].applies a S then r := r.push (2 * k)
      modify fun s => { s with cls := s.cls.push r, src := s.src.push (.row a S) }

/-! ### Building terms -/

def nat (n : Nat) : Expr := mkRawNatLit n
def boolE (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)
def intE (z : ℤ) : Expr := match z with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (nat n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (nat n)
def listE (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [Level.zero]) ty a r) (mkApp (mkConst ``List.nil [Level.zero]) ty)
def natT : Expr := mkConst ``Nat
def rowT : Expr := mkConst ``Row
def pairT : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Int) rowT
def rowE : Row → Expr
  | .q i x y => mkApp3 (mkConst ``Row.q) (nat i) (nat x) (nat y)
  | .e b x y => mkApp3 (mkConst ``Row.e) (boolE b) (nat x) (nat y)
def rowsE (l : List (ℤ × Row)) : Expr :=
  listE pairT (l.map fun z => mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Int) rowT (intE z.1) (rowE z.2))
def intsE (l : List ℤ) : Expr := listE (mkConst ``Int) (l.map intE)
def coE (d : Co) : Expr := mkAppN (mkConst ``Co.mk)
  #[intE d.ks, intE d.cs, intsE d.ms, intE d.kt, intE d.ct, intsE d.mt, nat d.a, nat d.b, nat d.z]
def dfE (d : Df) : Expr := mkAppN (mkConst ``Df.mk) #[boolE d.b, nat d.x, nat d.y, boolE d.b', nat d.x', nat d.y']
def stE (s : St) : Expr := mkAppN (mkConst ``St.mk) #[dfE s.d, intE s.n₁, intE s.n₂, rowsE s.l, intsE s.dm]
def descE : Desc → Expr
  | .tot i x y => mkAppN (mkConst ``Desc.tot) #[nat i, nat x, nat y]
  | .q1 i x y => mkAppN (mkConst ``Desc.q1) #[nat i, nat x, nat y]
  | .q2 i x y => mkAppN (mkConst ``Desc.q2) #[nat i, nat x, nat y]
  | .q3 i x y => mkAppN (mkConst ``Desc.q3) #[nat i, nat x, nat y]
  | .tr i x y z => mkAppN (mkConst ``Desc.tr) #[nat i, nat x, nat y, nat z]
  | .g1 b x y => mkAppN (mkConst ``Desc.g1) #[boolE b, nat x, nat y]
  | .d1 x y => mkAppN (mkConst ``Desc.d1) #[nat x, nat y]
  | .d2 x y => mkAppN (mkConst ``Desc.d2) #[nat x, nat y]
  | .d3 x y => mkAppN (mkConst ``Desc.d3) #[nat x, nat y]
  | .g2 a b e f => mkAppN (mkConst ``Desc.g2) #[nat a, nat b, nat e, nat f]
  | .g4 i x y z => mkAppN (mkConst ``Desc.g4) #[nat i, nat x, nat y, nat z]
  | .g5a i j x y => mkAppN (mkConst ``Desc.g5a) #[nat i, nat j, nat x, nat y]
  | .g5b i j k x y => mkAppN (mkConst ``Desc.g5b) #[nat i, nat j, nat k, nat x, nat y]
  | .g5c x y => mkAppN (mkConst ``Desc.g5c) #[nat x, nat y]
  | .sym x y => mkAppN (mkConst ``Desc.sym) #[nat x, nat y]
  | .t1 x y z => mkAppN (mkConst ``Desc.t1) #[nat x, nat y, nat z]
  | .t2 x y z => mkAppN (mkConst ``Desc.t2) #[nat x, nat y, nat z]
  | .t3 x y z => mkAppN (mkConst ``Desc.t3) #[nat x, nat y, nat z]
  | .m1 x y z => mkAppN (mkConst ``Desc.m1) #[nat x, nat y, nat z]
  | .m2 x y z => mkAppN (mkConst ``Desc.m2) #[nat x, nat y, nat z]
  | .o1 y z u w => mkAppN (mkConst ``Desc.o1) #[nat y, nat z, nat u, nat w]
  | .o2 y z u w => mkAppN (mkConst ``Desc.o2) #[nat y, nat z, nat u, nat w]
  | .o3 y z u w => mkAppN (mkConst ``Desc.o3) #[nat y, nat z, nat u, nat w]
  | .lin l => mkApp (mkConst ``Desc.lin) (rowsE l)
  | .comp b x y b' x' y' m l m' l' => mkAppN (mkConst ``Desc.comp)
      #[boolE b, nat x, nat y, boolE b', nat x', nat y', intE m, rowsE l, intE m', rowsE l']
  | .chain F r l dm => mkAppN (mkConst ``Desc.chain)
      #[listE rowT (F.map rowE), listE (mkConst ``St) (r.map stE), rowsE l, intsE dm]
  | .used x => mkApp (mkConst ``Desc.used) (nat x)
  | .imp k i x y l => mkAppN (mkConst ``Desc.imp) #[intE k, nat i, nat x, nat y, rowsE l]
  | .known L g σ x y F d0 m0 co => mkAppN (mkConst ``Desc.known)
      #[boolE L, nat g, nat σ, nat x, nat y, listE rowT (F.map rowE), intE d0, intsE m0, listE (mkConst ``Co) (co.map coE)]

/-- The tree of `codes`, by the bits from the lowest. -/
partial def buildTree (codes : List Nat) : Expr :=
  match codes with
  | [] => mkApp (mkConst ``Tb.leaf) (nat 0)
  | [a] => mkApp (mkConst ``Tb.leaf) (nat a)
  | l =>
    let z := l.zipIdx
    mkApp2 (mkConst ``Tb.node) (buildTree (z.filterMap fun (a, i) => if i % 2 = 0 then some a else none))
      (buildTree (z.filterMap fun (a, i) => if i % 2 = 1 then some a else none))

def addD (n : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
def addT (n : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type, value })

def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
def eqTrue (b : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) b (mkConst ``Bool.true)
def natRfl (n : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) natT n

/-- Run the solver: hints and literals of all clauses it derives, in order.  Numbers from 1. -/
def runSolver (n : Nat) (cls : Array Cl) (opts : Array String) : IO (Array (Nat × List Int × Array Nat)) :=
  IO.FS.withTempDir fun dir => do
    let cnf := dir / "a.cnf"; let lrat := dir / "a.lrat"
    IO.FS.withFile cnf .write fun h => do
      h.putStrLn s!"p cnf {n} {cls.size}"
      for c in cls do
        h.putStrLn (" ".intercalate (c.toList.map fun l => if l % 2 = 0 then s!"{l / 2 + 1}" else s!"-{l / 2 + 1}") ++ " 0")
    let exe := (← Lean.findSysroot) / "bin" / "cadical"
    let r ← IO.Process.output { cmd := exe.toString, args := opts ++ #["-q", "--lrat", "--no-binary", cnf.toString, lrat.toString] }
    unless r.exitCode == 20 do throw <| IO.userError s!"no refutation found: {(r.stdout ++ r.stderr).take 100}"
    let mut out := #[]
    let h ← IO.FS.Handle.mk lrat .read
    let mut go := true
    while go do
      let line ← h.getLine
      if line.isEmpty then go := false
      else
        let w := line.trimAsciiEnd.toString.splitOn " "
        match w with
        | i :: r@(a :: _) =>
          if a ≠ "d" then
            let v := r.map String.toInt!
            let (ls, hs) := v.span (· ≠ 0)
            out := out.push (i.toNat!, ls, ((hs.drop 1).dropLast.map Int.toNat).toArray)
        | _ => pure ()
    return out

/-- Everything for one instance; the result is the theorem `name.none`.  Part `part` of `parts`: the steps are
divided over several modules, each importing the one before, to save memory.  The solver is deterministic, so
every module finds the same proof; if not, a constant is missing and the kernel complains. -/
def instanceProof (crt : Cert) (name : Name) (n0 n1 n2 n3 : Nat) (pt parts : Nat) (opts : Array String) : CommandElabM Unit := do
  let octL := List.replicate n0 0 ++ List.replicate n1 1 ++ List.replicate n2 2 ++ List.replicate n3 3
  let C := octL.zipIdx.foldl (fun s (c, i) => s + c * 4 ^ i) 0
  let t0 ← IO.monoMsNow
  let (_, st) := ((generate crt).run { C }).run
  let n := st.vars.size
  let nc := st.cls.size
  let t1 ← IO.monoMsNow
  -- an empty clause among the clauses is a refutation by itself
  let pf ← match st.cls.findIdx? (·.isEmpty) with
    | some k => pure #[(nc + 1, ([] : List Int), #[k + 1])]
    | none => runSolver n st.cls opts
  let t2 ← IO.monoMsNow
  -- which clauses are needed
  let some last := pf.back? | throwError "empty proof"
  unless last.2.1.isEmpty do throwError "the last clause is not empty"
  let mut need : Array Bool := Array.replicate (last.1 + 1) false
  need := need.set! last.1 true
  for k in [0:pf.size] do
    let (i, _, hs) := pf[pf.size - 1 - k]!
    if need[i]! then for h in hs do need := need.set! h true
  let mut total := 0
  for (i, _, hs) in pf do if need[i]! then total := total + hs.size
  let bitOf := fun (l : Nat) => l / 2 + (if l % 2 = 0 then 0 else n)
  let bitI := fun (l : Int) => if l > 0 then l.toNat - 1 else (-l).toNat - 1 + n
  let inst := name ++ `inst
  let instC := mkConst inst
  liftCoreM do
    let ob := cands C
    let obE := listE (mkConst ``Cand) (ob.zipIdx.map fun (d, k) => mkAppN (mkConst ``Cand.mk) #[nat d.l, nat d.I, nat d.O, nat k])
    if pt = 1 then addD inst (mkConst ``Inst) (mkAppN (mkConst ``Inst.mk) #[nat C, nat n, buildTree st.vars.toList, obE])
    if pt = 1 then addT (name ++ `obs) (eqTrue (mkApp (mkConst ``okObs) instC)) rflTrue
    let pfT := mkApp (mkConst ``Pf) instC
    let linkT ← mkArrow pfT pfT
    let B := nat (2 ^ n)
    let link := fun (A : Nat) (hA : Expr) => mkAppN (mkConst ``Pf.use)
      #[instC, nat n, B, nat A, natRfl (nat n), natRfl B, hA]
    let nm := fun (i : Nat) => name.str s!"c{i}"
    let mut cs : Array Expr := Array.replicate (last.1 + 1) (mkConst name)   -- shared, to save memory
    let mut used := 0
    for i in [1:nc+1] do
      if need[i]! then
        used := used + 1
        let c := st.cls[i-1]!
        let A := c.foldl (fun s l => s ||| (1 <<< bitOf l)) 0
        let hA := match st.src[i-1]! with
          | .row a S => mkAppN (mkConst ``val_row) #[instC, mkConst (name ++ `obs), nat a, nat S, nat A, rflTrue]
          | .ax d =>
            let ls := (d.lits C).map fun l => bitOf (2 * (st.idx[l / 2]!) + l % 2)
            mkAppN (mkConst ``val_ax) #[instC, descE d, listE natT (ls.map nat), nat A, rflTrue]
        if pt = 1 then addD (nm i) linkT (link A hA)
        cs := cs.set! i (mkConst (nm i))
    let t3 ← IO.monoMsNow
    let stop := mkApp (mkConst ``Pf.stop) instC
    let mut hints := 0
    let mut lems := 0
    for (i, ls, hs) in pf do
      if need[i]! then
        let here := total * (pt - 1) ≤ hints * parts && hints * parts < total * pt
        lems := lems + 1; hints := hints + hs.size
        let q := hs.foldr (fun h r => mkApp cs[h]! r) stop
        if !here then
          cs := cs.set! i (mkConst (nm i))
        else if i = last.1 then
          addT (name ++ `none) (mkForall `p .default (← mkArrow natT (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Real) (mkConst ``Real)))
            (← mkArrow (mkApp2 (mkConst ``World) (mkApp (mkConst ``oc) (nat C)) (.bvar 0)) (mkApp (mkConst ``Known) (.bvar 1))))
            (mkApp3 (mkConst ``Pf.none) instC q rflTrue)
        else
          let A := ls.foldl (fun s l => s ||| (1 <<< bitI l)) 0
          addD (nm i) linkT (link A (mkAppN (mkConst ``Pf.val) #[instC, nat A, q, rflTrue]))
          cs := cs.set! i (mkConst (nm i))
    let t4 ← IO.monoMsNow
    logInfo m!"{n0} {n1} {n2} {n3} (part {pt} of {parts}): {n} variables, {nc} clauses, used {used}; {lems} derived clauses, {hints} steps; ms: {t1-t0} {t2-t1} {t3-t2} {t4-t3}"

unsafe def certOfImpl (n : Name) : CoreM Cert := do
  if (← getEnv).contains n then evalConstCheck Cert ``Cert n else return ⟨#[], [], []⟩
/-- The certificates `certn₀_n₁_n₂_n₃`; none if there is no such constant. -/
@[implemented_by certOfImpl] opaque certOf (n : Name) : CoreM Cert

syntax (name := onlyKnown) "only_known " num num num num (" part " num " of " num)? str* : command

@[command_elab onlyKnown] def elabOnlyKnown : CommandElab := fun stx => do
  let g := fun i => stx[i].isNatLit?.getD 0
  let q := fun i => stx[5][i].isNatLit?.getD 1
  let opts := stx[6].getArgs.map fun s => s.isStrLit?.getD ""
  let name := (← getCurrNamespace).str s!"w{g 1}_{g 2}_{g 3}_{g 4}"
  let crt ← liftCoreM (certOf ((← getCurrNamespace).str s!"cert{g 1}_{g 2}_{g 3}_{g 4}"))
  instanceProof crt name (g 1) (g 2) (g 3) (g 4) (q 1) (q 3) opts

end TwelveEquality.Solve
