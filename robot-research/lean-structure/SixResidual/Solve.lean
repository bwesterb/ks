import SixResidual.Certs

/-!
# Refutations as chains of clauses, and the command `no_choice`

The command writes the clauses of a pattern to a file, runs the SAT solver `cadical` that is part of the Lean
distribution, reads its proof (LRAT) and turns it into Lean definitions that the kernel checks: one constant for every
clause used.  Neither the solver nor this translation has to be trusted.  (After `TwelveInterior.Solve`.)
-/

namespace SixSearch
open TwelveInterior

variable {P : Pat}

/-- The clause `A` holds in every world of the pattern. -/
def Val (P : Pat) (A : ℕ) : Prop := ∀ p, World P p → True' N (Hold p) A

theorem val_ax (P : Pat) (d : Desc) (A : ℕ) (h : (d.good P && Nat.beq (maskOf (d.lits P.C)) A) = true) : Val P A := by
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h, rfl⟩ := h
  exact fun p hp => mask_true hp d h

theorem val_cert (n A : ℕ) (h : (Nat.blt n nCert && Nat.beq (maskOf (certL n)) A) = true) : Val P3 A := by
  rw [Bool.and_eq_true, Nat.beq_eq, blt_iff] at h
  obtain ⟨h, rfl⟩ := h
  intro p hp
  obtain ⟨l, hl, h⟩ := certL_true hp n h
  exact ⟨l, testBit_maskOf.2 hl, h⟩

/-- A refutation: if `f F = true`, the literals in `F` are not all false (in no world of the pattern). -/
structure Pf (P : Pat) where
  f : ℕ → Bool
  ok : ∀ p, World P p → ∀ F, f F = true → ¬AllFalse N (Hold p) F

/-- The end of a chain. -/
def Pf.stop (P : Pat) : Pf P := ⟨fun _ => false, fun _ _ _ h => absurd h (by simp)⟩

theorem use_ok {n B A : ℕ} (hn : N = n) (hB : 2 ^ n = B) (hA : Val P A) (q : Pf P) :
    ∀ p, World P p → ∀ F, step n B A q.f F = true → ¬AllFalse N (Hold p) F :=
  fun p hp F h => by subst hn hB; exact step_sound (hA p hp) (q.ok p hp) h

/-- **One link**: use the valid clause `A`, then go on. -/
def Pf.use (n B A : ℕ) (hn : N = n) (hB : 2 ^ n = B) (hA : Val P A) (q : Pf P) : Pf P :=
  ⟨step n B A q.f, use_ok hn hB hA q⟩

/-- A chain that starts with the negation of `A` proves `A`. -/
theorem Pf.val (A : ℕ) (q : Pf P) (h : q.f A = true) : Val P A := fun p hp => clause_of (q.ok p hp A h)

/-- The empty clause: there is no such world. -/
theorem Pf.none (q : Pf P) (h : q.f 0 = true) (p : ℕ → ℝ × ℝ) : ¬World P p :=
  fun hp => q.ok p hp 0 h fun l hl => by simp at hl

/-- `2 ^ N`, as a constant. -/
def pow : ℕ := 2 ^ 3825
theorem pow_eq : 2 ^ 3825 = pow := rfl
theorem N_eq : N = 3825 := rfl

end SixSearch

open Lean Elab Command Meta

namespace SixSearch.Solve
open TwelveInterior

inductive Src
  | ax (d : Desc)
  | cert (n : Nat)
deriving Inhabited

/-- All clauses of the pattern. -/
def generate (P : Pat) (certs : Bool) : Array (List Nat × Src) := Id.run do
  let C := P.C
  let R := List.range P.n
  let S := List.range (2 * P.n)
  let mut out : Array (List Nat × Src) := #[]
  let mut ds : Array Desc := #[]
  let dv := fun x y => oc C x != oc C y
  for i in [1, 2, 3] do
    for X in S do
      for Y in S do
        if X ≠ Y then
          if X < Y then ds := ds.push (.tot i X Y)
          ds := ds.push (.sum i X Y)
          ds := ds.push (.sum0 i X Y)
          for Z in S do
            if Z ≠ X ∧ Z ≠ Y then ds := ds.push (.tr i X Y Z)
  let mut pr : Array (Nat × Nat) := #[]
  for x in R do
    for y in R do
      if x < y then
        if dv x y then pr := pr.push (x, y); ds := (ds.push (.g1a x y)).push (.g1b x y)
        if P.un x y then ds := ds.push (.unit x y)
        for i in [1, 2, 3] do
          ds := ((ds.push (.q1 i x y)).push (.q2 i x y)).push (.q3 i x y)
          if sy C i x y then
            for z in R do if dv x z && dv y z then ds := ds.push (.g4 i x y z)
        if !dv x y then
          ds := (((ds.push (.e1 1 x y)).push (.e1 2 x y)).push (.e1 3 x y)).push (.e2 x y)
          for z in R do if dv x z then ds := (ds.push (.esub x y z)).push (.esub y x z)
        for u in R do
          for w in R do
            if u < w ∧ x < u ∧ u ≠ y ∧ w ≠ y && dv x u && dv x w && dv y u && dv y w then ds := ds.push (.g2 x y u w)
  if P.sd then ds := ds.push .side
  for h : a in [0:pr.size] do
    for h' : b in [a+1:pr.size] do
      let (x, y) := pr[a]
      let (z, w) := pr[b]'(Membership.get_elem_helper h' rfl)
      if dl C x y = dl C z w then
        for i in [1, 2, 3] do for m in [1, 2, 3] do
          if i ≠ m then
            for s in [false, true] do for h in [0, 1, 2, 3] do
              ds := (ds.push (.mono x y z w i m s h)).push (.mono x y w z i m s h)
  let t := fun k => (List.range 3).map (3 * k + ·)
  for a in [1, 2, 3] do
    for x0 in t 0 do for x1 in t 1 do for x2 in t 2 do for x3 in t 3 do
      for x4 in t 4 do if x4 < P.n then ds := ds.push (.row a [x0, x1, x2, x3, x4] false)
      if P.sd && a ≠ 1 then ds := ds.push (.row a [x0, x1, x2, x3] true)
  for d in ds do out := out.push (d.lits C, .ax d)
  if certs then for n in List.range nCert do out := out.push (certL n, .cert n)
  return out

/-! ### Building terms -/

def nat (n : Nat) : Expr := mkRawNatLit n
def natT : Expr := mkConst ``Nat
def boolE (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)
def listE (l : List Nat) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [Level.zero]) natT (nat a) r) (mkApp (mkConst ``List.nil [Level.zero]) natT)
def descE : Desc → Expr
  | .tot i x y => mkAppN (mkConst ``Desc.tot) #[nat i, nat x, nat y]
  | .tr i x y z => mkAppN (mkConst ``Desc.tr) #[nat i, nat x, nat y, nat z]
  | .sum i x y => mkAppN (mkConst ``Desc.sum) #[nat i, nat x, nat y]
  | .sum0 i x y => mkAppN (mkConst ``Desc.sum0) #[nat i, nat x, nat y]
  | .g1a x y => mkAppN (mkConst ``Desc.g1a) #[nat x, nat y]
  | .g1b x y => mkAppN (mkConst ``Desc.g1b) #[nat x, nat y]
  | .unit x y => mkAppN (mkConst ``Desc.unit) #[nat x, nat y]
  | .side => mkConst ``Desc.side
  | .q1 i x y => mkAppN (mkConst ``Desc.q1) #[nat i, nat x, nat y]
  | .q2 i x y => mkAppN (mkConst ``Desc.q2) #[nat i, nat x, nat y]
  | .q3 i x y => mkAppN (mkConst ``Desc.q3) #[nat i, nat x, nat y]
  | .e1 i x y => mkAppN (mkConst ``Desc.e1) #[nat i, nat x, nat y]
  | .e2 x y => mkAppN (mkConst ``Desc.e2) #[nat x, nat y]
  | .esub x y z => mkAppN (mkConst ``Desc.esub) #[nat x, nat y, nat z]
  | .g4 i x y z => mkAppN (mkConst ``Desc.g4) #[nat i, nat x, nat y, nat z]
  | .g2 x y u w => mkAppN (mkConst ``Desc.g2) #[nat x, nat y, nat u, nat w]
  | .mono x y z w i m s h => mkAppN (mkConst ``Desc.mono) #[nat x, nat y, nat z, nat w, nat i, nat m, boolE s, nat h]
  | .row a xs h => mkAppN (mkConst ``Desc.row) #[nat a, listE xs, boolE h]

def addD (n : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
def addT (n : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type, value })
def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Run the solver: hints and literals of all clauses it derives, in order.  Numbers from 1. -/
def runSolver (n : Nat) (cls : Array (List Nat × Src)) (opts : Array String) : IO (Array (Nat × List Int × Array Nat)) :=
  IO.FS.withTempDir fun dir => do
    let cnf := dir / "a.cnf"; let lrat := dir / "a.lrat"
    IO.FS.withFile cnf .write fun h => do
      h.putStrLn s!"p cnf {n} {cls.size}"
      for (c, _) in cls do
        h.putStrLn (" ".intercalate (c.map fun l => if l < n then s!"{l + 1}" else s!"-{l - n + 1}") ++ " 0")
    let exe := (← Lean.findSysroot) / "bin" / "cadical"
    let r ← IO.Process.output { cmd := exe.toString, args := opts ++ #["-q", "--lrat", "--no-binary", cnf.toString, lrat.toString] }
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

/-- The proof for one pattern; the result is the theorem `name.none`. -/
def patternProof (name patN : Name) (P : Pat) (certs : Bool) (opts : Array String) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  let cls := generate P certs
  let n := N
  let nc := cls.size
  let t1 ← IO.monoMsNow
  let pf ← runSolver n cls opts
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
    for i in [1:nc+1] do
      if need[i]! then
        used := used + 1
        let (c, src) := cls[i-1]!
        let A := c.foldl (fun s l => s ||| (1 <<< l)) 0
        let hA := match src with
          | .ax d => mkAppN (mkConst ``val_ax) #[PE, descE d, nat A, rflTrue]
          | .cert k => mkAppN (mkConst ``val_cert) #[nat k, nat A, rflTrue]
        addD (nm i) linkT (link A hA)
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
          addT (name ++ `none) (mkForall `p .default (← mkArrow natT (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Real) (mkConst ``Real)))
            (mkNot (mkApp2 (mkConst ``World) PE (.bvar 0)))) (mkApp3 (mkConst ``Pf.none) PE q rflTrue)
        else
          let A := ls.foldl (fun s l => s ||| (1 <<< bitI l)) 0
          addD (nm i) linkT (link A (mkAppN (mkConst ``Pf.val) #[PE, nat A, q, rflTrue]))
          cs := cs.set! i (mkConst (nm i))
    let t4 ← IO.monoMsNow
    logInfo m!"{patN}: {nc} clauses, used {used}; {lems} derived clauses, {hints} steps; ms: {t1-t0} {t2-t1} {t3-t2} {t4-t3}"

syntax (name := noChoice) "no_choice " ident str* : command

@[command_elab noChoice] def elabNoChoice : CommandElab := fun stx => do
  let opts := stx[2].getArgs.map fun s => s.isStrLit?.getD ""
  match stx[1].getId with
  | `P2 => patternProof `SixSearch.side ``P2 P2 false opts
  | `P3 => patternProof `SixSearch.triple ``P3 P3 true opts
  | _ => throwError "P2 or P3"

end SixSearch.Solve
