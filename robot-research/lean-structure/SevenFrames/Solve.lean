import SevenFrames.Certs

/-!
# Refutations as chains of clauses, and the command `no_seven`

The command writes the clauses of a case to a file, runs the SAT solver `cadical` that is part of the Lean distribution, reads
its proof (LRAT) and turns it into Lean definitions that the kernel checks: one constant for every clause used.  Neither the
solver nor this translation has to be trusted.  (After `TwelveInterior.Solve` and `SixResidual.Solve`.)
-/

namespace SevenFrames
open TwelveInterior (True' AllFalse step step_sound clause_of)

/-- The patterns that are left out: none if all bases are disjoint. -/
def XC (P : Pat) : List ℕ := bif P.sh then shownTabs else []

variable {P : Pat}

/-- The clause `A` holds in every world of the case. -/
def Val (P : Pat) (A : ℕ) : Prop := ∀ G sl, World P (XC P) G sl → True' N (Hold G sl) A

theorem val_ax (P : Pat) (d : Desc) (A : ℕ) (h : d.check P (XC P) A = true) : Val P A :=
  fun _ _ hp => check_true certSound hp d A h

/-- A refutation: if `f F = true`, the literals in `F` are not all false (in no world of the case). -/
structure Pf (P : Pat) where
  f : ℕ → Bool
  ok : ∀ G sl, World P (XC P) G sl → ∀ F, f F = true → ¬AllFalse N (Hold G sl) F

/-- The end of a chain. -/
def Pf.stop (P : Pat) : Pf P := ⟨fun _ => false, fun _ _ _ _ h => absurd h (by simp)⟩

theorem use_ok {n B A : ℕ} (hn : N = n) (hB : 2 ^ n = B) (hA : Val P A) (q : Pf P) :
    ∀ G sl, World P (XC P) G sl → ∀ F, step n B A q.f F = true → ¬AllFalse N (Hold G sl) F :=
  fun G sl hp F h => by subst hn hB; exact step_sound (hA G sl hp) (q.ok G sl hp) h

/-- **One link**: use the valid clause `A`, then go on. -/
def Pf.use (n B A : ℕ) (hn : N = n) (hB : 2 ^ n = B) (hA : Val P A) (q : Pf P) : Pf P :=
  ⟨step n B A q.f, use_ok hn hB hA q⟩

/-- A chain that starts with the negation of `A` proves `A`. -/
theorem Pf.val (A : ℕ) (q : Pf P) (h : q.f A = true) : Val P A := fun G sl hp => clause_of (q.ok G sl hp A h)

/-- The case does not occur. -/
def Empty' (P : Pat) : Prop := ∀ G sl, ¬World P (XC P) G sl

/-- The empty clause: there is no such world. -/
theorem Pf.none (q : Pf P) (h : q.f 0 = true) : Empty' P :=
  fun G sl hp => q.ok G sl hp 0 h fun l hl => by simp at hl

/-- `2 ^ N`, as a constant. -/
def pow : ℕ := 2 ^ 10227
theorem pow_eq : 2 ^ 10227 = pow := rfl
theorem N_eq : N = 10227 := rfl

end SevenFrames

open Lean Elab Command Meta

namespace SevenFrames.Solve
open SevenFrames

/-- The clauses of a case; the last component is the name of a certificate. -/
def generate (P : Pat) (certs : Array (Name × Cert)) : Array (List Nat × Desc × Name) := Id.run do
  let mut ds : Array Desc := #[]
  let R := List.range 7
  let T := [0, 1, 2]
  let E := [0, 1]
  let Bo := [false, true]
  let dj := P.dj
  for i in R do for j in R do
    if dj i j then
      ds := ds.push (.sl1 i j)
      for a in T do for b in T do if a < b then ds := ds.push (.sl2 i j a b)
  for i in R do for j in R do
    if i < j then
      for a in T do for b in T do
        let x := ry i a; let y := ry j b
        if dj i j then
          ds := (((ds.push (.pm x y)).push (.nzr x y)).push (.nzr y x)).push (.zr x y 0) |>.push (.zr x y 1)
        else if a = 0 ∧ b = 0 then ds := (ds.push (.sh1 0)).push (.sh1 1)
        else if a = 0 ∨ b = 0 then ds := (ds.push (.sh0 x y 0)).push (.sh0 x y 1)
        else ds := (ds.push (.shn x y)).push (.pm x y)
        for h in E do
          for f in E do for g in E do ds := ds.push (.ci x y h f g)
          for e in E do for u in Bo do for w in Bo do ds := ds.push (.ce x y h e u w)
        for k in T do for e in E do ds := ds.push (.cof x y k e)
  for x in List.range 21 do for y in List.range 21 do
    if x < y then
      for j in R do
        if bs x ≠ j ∧ bs y ≠ j then
          for c in T do
            for f in E do for g in E do ds := ds.push (.ti x (ry j c) y f g)
            for e in E do for u in Bo do for w in Bo do ds := ds.push (.te x (ry j c) y e u w)
          for k in List.range (if bs x = bs y then 3 else 4) do for e in E do ds := ds.push (.par x y j k e)
  for i in R do for j in R do for k in R do
    if i < j ∧ i ≠ k ∧ j ≠ k ∧ dj i j ∧ dj i k ∧ dj j k then
      for a in T do for b in T do ds := ds.push (.tri i j k a b)
  for i in R do for j in R do for k in R do for l in R do
    if i < j ∧ i < k ∧ i < l ∧ j < l ∧ k ≠ j ∧ k ≠ l && dj i j && dj j k && dj k l && dj l i && dj i k && dj j l then
      for a in T do for b in T do for c in T do for d in T do ds := ds.push (.quad i j k l a b c d)
  if P.sh then
    for i in List.range 5 do for a in T do
      for d in Bo do for e in Bo do ds := ds.push (.shs i a d e)
      for e in E do for d in Bo do ds := ds.push (.shv (ry i a) e d)
  for i in List.range (if P.sh then 5 else 7) do
    ds := ds.push (.use0 i)
    for j in R do if i ≠ j then ds := ds.push (.use i j)
  for f in P.facts do ds := ds.push (.fact f)
  if P.ml < 6 then
    for i in R do
      for L in (R.filter (· ≠ i)).sublistsLen (P.ml + 1) do for a in T do ds := ds.push (.load i a L)
  for j in R do for b in E do
    if 0 < j then ds := ((ds.push (.g0 j b true)).push (.g0 j b false)).push (.g1 j b)
  for t in XC P do ds := ds.push (.exc t)
  let mut out := #[]
  for d in ds do out := out.push ((d.lits P).map Ltl.code, d, .anonymous)
  for (n, c) in certs do out := out.push (((Desc.log c).lits P).map Ltl.code, .log c, n)
  return out

/-! ### Building terms -/

def nat (n : Nat) : Expr := mkRawNatLit n
def natT : Expr := mkConst ``Nat
def boolE (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)
def listE (l : List Nat) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [Level.zero]) natT (nat a) r) (mkApp (mkConst ``List.nil [Level.zero]) natT)
def pairE (A B a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) A B a b
def prodT (A B : Expr) : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) A B
def descE (nm : Name) : Desc → Expr
  | .sl1 i j => mkAppN (mkConst ``Desc.sl1) #[nat i, nat j]
  | .sl2 i j a b => mkAppN (mkConst ``Desc.sl2) #[nat i, nat j, nat a, nat b]
  | .pm x y => mkAppN (mkConst ``Desc.pm) #[nat x, nat y]
  | .nzr x y => mkAppN (mkConst ``Desc.nzr) #[nat x, nat y]
  | .zr x y e => mkAppN (mkConst ``Desc.zr) #[nat x, nat y, nat e]
  | .ti x z y f g => mkAppN (mkConst ``Desc.ti) #[nat x, nat z, nat y, nat f, nat g]
  | .te x z y e u w => mkAppN (mkConst ``Desc.te) #[nat x, nat z, nat y, nat e, boolE u, boolE w]
  | .ci x y h f g => mkAppN (mkConst ``Desc.ci) #[nat x, nat y, nat h, nat f, nat g]
  | .ce x y h e u w => mkAppN (mkConst ``Desc.ce) #[nat x, nat y, nat h, nat e, boolE u, boolE w]
  | .par x y j k e => mkAppN (mkConst ``Desc.par) #[nat x, nat y, nat j, nat k, nat e]
  | .cof x y k e => mkAppN (mkConst ``Desc.cof) #[nat x, nat y, nat k, nat e]
  | .tri i j k a b => mkAppN (mkConst ``Desc.tri) #[nat i, nat j, nat k, nat a, nat b]
  | .quad i j k l a b c d => mkAppN (mkConst ``Desc.quad) #[nat i, nat j, nat k, nat l, nat a, nat b, nat c, nat d]
  | .shs i a d e => mkAppN (mkConst ``Desc.shs) #[nat i, nat a, boolE d, boolE e]
  | .shv x e d => mkAppN (mkConst ``Desc.shv) #[nat x, nat e, boolE d]
  | .sh1 e => mkAppN (mkConst ``Desc.sh1) #[nat e]
  | .sh0 x y e => mkAppN (mkConst ``Desc.sh0) #[nat x, nat y, nat e]
  | .shn x y => mkAppN (mkConst ``Desc.shn) #[nat x, nat y]
  | .use0 i => mkAppN (mkConst ``Desc.use0) #[nat i]
  | .use i j => mkAppN (mkConst ``Desc.use) #[nat i, nat j]
  | .fact (b, i, j, a) => mkApp (mkConst ``Desc.fact) (pairE (mkConst ``Bool) (prodT natT (prodT natT natT)) (boolE b)
      (pairE natT (prodT natT natT) (nat i) (pairE natT natT (nat j) (nat a))))
  | .load i a L => mkAppN (mkConst ``Desc.load) #[nat i, nat a, listE L]
  | .g0 j b d => mkAppN (mkConst ``Desc.g0) #[nat j, nat b, boolE d]
  | .g1 j b => mkAppN (mkConst ``Desc.g1) #[nat j, nat b]
  | .exc t => mkAppN (mkConst ``Desc.exc) #[nat t]
  | .log _ => mkApp (mkConst ``Desc.log) (mkConst nm)

def addD (n : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
def addT (n : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type, value })
def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Run the solver: hints and literals of all clauses it derives, in order.  Numbers from 1. -/
def runSolver (n : Nat) (cls : Array (List Nat × Desc × Name)) : IO (Array (Nat × List Int × Array Nat)) :=
  IO.FS.withTempDir fun dir => do
    let cnf := dir / "a.cnf"; let lrat := dir / "a.lrat"
    IO.FS.withFile cnf .write fun h => do
      h.putStrLn s!"p cnf {n} {cls.size}"
      for (c, _) in cls do
        h.putStrLn (" ".intercalate (c.map fun l => if l < n then s!"{l + 1}" else s!"-{l - n + 1}") ++ " 0")
    let exe := (← Lean.findSysroot) / "bin" / "cadical"
    let r ← IO.Process.output { cmd := exe.toString, args := #["-q", "--lrat", "--no-binary", cnf.toString, lrat.toString] }
    unless r.exitCode == 20 do throw <| IO.userError s!"no refutation found: {r.exitCode} {r.stderr}"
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

/-- The proof for one case; the result is the theorem `none_<case>`. -/
def caseProof (s : String) (P : Pat) (certs : List Cert) : CommandElabM Unit := do
  let patN := `SevenFrames ++ Name.mkSimple s
  let name := `SevenFrames ++ Name.mkSimple ("no" ++ s)
  let t0 ← IO.monoMsNow
  let cls := generate P (certs.zipIdx.map fun (c, k) => (`SevenFrames ++ Name.mkSimple s!"{s}_{k}", c)).toArray
  let n := N
  let nc := cls.size
  let t1 ← IO.monoMsNow
  let pf ← runSolver n cls
  let t2 ← IO.monoMsNow
  let some last := pf.back? | throwError "empty proof"
  unless last.2.1.isEmpty do throwError "the last clause is not empty"
  let mut need : Array Bool := Array.replicate (last.1 + 1) false
  need := need.set! last.1 true
  for k in [0:pf.size] do
    let (i, _, hs) := pf[pf.size - 1 - k]!
    if need[i]! then for h in hs do need := need.set! h true
  let bitI := fun (l : Int) => if l > 0 then l.toNat - 1 else (-l).toNat - 1 + n
  let PE := mkConst patN
  liftCoreM do
    let pfT := mkApp (mkConst ``Pf) PE
    let linkT ← mkArrow pfT pfT
    let link := fun (A : Nat) (hA : Expr) => mkAppN (mkConst ``Pf.use)
      #[PE, nat n, mkConst ``pow, nat A, mkConst ``N_eq, mkConst ``pow_eq, hA]
    let nm := fun (i : Nat) => name.str s!"c{i}"
    let mut cs : Array Expr := Array.replicate (last.1 + 1) (mkConst name)
    let mut used := 0
    let mut uc := 0
    for i in [1:nc+1] do
      if need[i]! then
        used := used + 1
        let (c, d, cn) := cls[i-1]!
        if cn != .anonymous then uc := uc + 1
        let A := c.foldl (fun s l => s ||| (1 <<< l)) 0
        addD (nm i) linkT (link A (mkAppN (mkConst ``val_ax) #[PE, descE cn d, nat A, rflTrue]))
        cs := cs.set! i (mkConst (nm i))
    let t3 ← IO.monoMsNow
    let stop := mkApp (mkConst ``Pf.stop) PE
    let mut hints := 0
    let mut lems := 0
    for (i, ls, hs) in pf do
      if need[i]! then
        lems := lems + 1; hints := hints + hs.size
        let q := hs.foldr (fun h r => mkApp cs[h]! r) stop
        if i = last.1 then
          addT name (mkApp (mkConst ``Empty') PE) (mkApp3 (mkConst ``Pf.none) PE q rflTrue)
        else
          let A := ls.foldl (fun s l => s ||| (1 <<< bitI l)) 0
          addD (nm i) linkT (link A (mkAppN (mkConst ``Pf.val) #[PE, nat A, q, rflTrue]))
          cs := cs.set! i (mkConst (nm i))
    let t4 ← IO.monoMsNow
    logInfo m!"{s}: {nc} clauses, used {used} ({uc} certificates); {lems} derived clauses, {hints} steps; ms: {t1-t0} {t2-t1} {t3-t2} {t4-t3}"

syntax (name := noSeven) "no_seven " str* : command

@[command_elab noSeven] def elabNoSeven : CommandElab := fun stx => do
  for s in stx[1].getArgs do
    let s := s.isStrLit?.getD ""
    let some (_, P, cs) := certsOf.find? (·.1 = s) | throwError "unknown case {s}"
    caseProof s P cs

end SevenFrames.Solve
