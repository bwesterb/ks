import EssentialBases.PatternData
import SixResidual.Solve

/-!
# The command `no_family`

As `no_choice` of `SixResidual.Solve`: it writes the clauses of a pattern to a file, runs the SAT solver `cadical` of the Lean
distribution, and turns its proof into Lean definitions that the kernel checks, one constant for every clause used.
Neither the solver nor the translation has to be trusted.
-/

open TwelveInterior SixSearch

namespace EssentialBases.Srch

/-- The clause `A` holds in every `W P`. -/
def Val (P : Pt) (A : ℕ) : Prop := ∀ p, W P p → True' N (Hold p) A

theorem val_ax (P : Pt) (c : Cl) (A : ℕ) (h : (c.good P && Nat.beq (maskOf (c.lits P)) A) = true) : Val P A := by
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h, rfl⟩ := h
  exact fun p hp => cl_mask hp c h

theorem val_cert (n A : ℕ) (h : (Nat.blt n 3 && Nat.beq (maskOf (certL n)) A) = true) : Val peresP A := by
  rw [Bool.and_eq_true, Nat.beq_eq, blt_iff] at h
  obtain ⟨h, rfl⟩ := h
  intro p hp
  obtain ⟨l, hl, h⟩ := certL_true hp.old n h
  exact ⟨l, testBit_maskOf.2 hl, h⟩

/-- A refutation: if `f F = true`, the literals in `F` are not all false (in no `W P`). -/
structure Pf (P : Pt) where
  f : ℕ → Bool
  ok : ∀ p, W P p → ∀ F, f F = true → ¬AllFalse N (Hold p) F

/-- The end of a chain. -/
def Pf.stop (P : Pt) : Pf P := ⟨fun _ => false, fun _ _ _ h => absurd h (by simp)⟩

theorem use_ok {P : Pt} {n B A : ℕ} (hn : N = n) (hB : 2 ^ n = B) (hA : Val P A) (q : Pf P) :
    ∀ p, W P p → ∀ F, step n B A q.f F = true → ¬AllFalse N (Hold p) F :=
  fun p hp F h => by subst hn hB; exact step_sound (hA p hp) (q.ok p hp) h

/-- **One link**: use the valid clause `A`, then go on. -/
def Pf.use (P : Pt) (n B A : ℕ) (hn : N = n) (hB : 2 ^ n = B) (hA : Val P A) (q : Pf P) : Pf P :=
  ⟨step n B A q.f, use_ok hn hB hA q⟩

/-- A chain that starts with the negation of `A` proves `A`. -/
theorem Pf.val (P : Pt) (A : ℕ) (q : Pf P) (h : q.f A = true) : Val P A := fun p hp => clause_of (q.ok p hp A h)

/-- The empty clause. -/
theorem Pf.none (P : Pt) (q : Pf P) (h : q.f 0 = true) (p : ℕ → ℝ × ℝ) : ¬W P p :=
  fun hp => q.ok p hp 0 h fun l hl => by simp at hl

open Lean Elab Command Meta SixSearch.Solve

inductive Src
  | ax (c : Cl) | cert (n : Nat)
deriving Inhabited

/-- All clauses of the pattern. -/
def generate (P : Pt) (certs : Bool) : Array (List Nat × Src) := Id.run do
  let C := P.C
  let R := List.range P.n
  let S := List.range (2 * P.n)
  let mut ds : Array SixSearch.Desc := #[]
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
  for h : a in [0:pr.size] do
    for h' : b in [a+1:pr.size] do
      let (x, y) := pr[a]
      let (z, w) := pr[b]'(Membership.get_elem_helper h' rfl)
      if dl C x y = dl C z w then
        for i in [1, 2, 3] do for m in [1, 2, 3] do
          if i ≠ m then
            for s in [false, true] do for h in [0, 1, 2, 3] do
              ds := (ds.push (.mono x y z w i m s h)).push (.mono x y w z i m s h)
  let mut cs : Array Cl := ds.map Cl.base
  for (xs, i) in P.B do
    for x in xs do for y in xs do if x < y then
      cs := cs.push (.unit x y)
      if i ≠ 0 then cs := cs.push (.side i x y)
  for a in [1, 2, 3] do
    let mut L : List (List Nat) := [[]]
    for (xs, i) in P.B.reverse do
      let ch := xs ++ if i ≠ 0 ∧ i ≠ a then [15 * i + xs.headD 0] else []
      L := ch.flatMap fun s => L.map (s :: ·)
    for l in L do cs := cs.push (.row a l)
  for k in List.range P.G.length do cs := cs.push (.goal k)
  let mut out : Array (List Nat × Src) := cs.map fun c => (c.lits P, .ax c)
  if certs then for n in List.range 3 do out := out.push (certL n, .cert n)
  return out

def clE : Cl → Expr
  | .base d => mkApp (mkConst ``Cl.base) (descE d)
  | .unit x y => mkAppN (mkConst ``Cl.unit) #[nat x, nat y]
  | .side i x y => mkAppN (mkConst ``Cl.side) #[nat i, nat x, nat y]
  | .row a xs => mkAppN (mkConst ``Cl.row) #[nat a, listE xs]
  | .goal k => mkApp (mkConst ``Cl.goal) (nat k)

/-- The proof for one pattern; the result is the theorem `name.none`. -/
def patternProof (name patN : Name) (P : Pt) (certs : Bool) (opts : Array String) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  let cls := (generate P certs).map fun (c, s) => (c, (Solve.Src.cert 0, s))
  let n := N
  let nc := cls.size
  let t1 ← IO.monoMsNow
  let pf ← runSolver n (cls.map fun (c, s) => (c, s.1)) opts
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
      #[PE, nat n, mkConst ``SixSearch.pow, nat A, mkConst ``SixSearch.N_eq, mkConst ``SixSearch.pow_eq, hA]
    let nm := fun (i : Nat) => name.str s!"c{i}"
    let mut cs : Array Expr := Array.replicate (last.1 + 1) (mkConst name)
    let mut used := 0
    for i in [1:nc+1] do
      if need[i]! then
        used := used + 1
        let (c, _, src) := cls[i-1]!
        let A := c.foldl (fun s l => s ||| (1 <<< l)) 0
        let hA := match src with
          | .ax d => mkAppN (mkConst ``val_ax) #[PE, clE d, nat A, rflTrue]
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
            (mkNot (mkApp2 (mkConst ``W) PE (.bvar 0)))) (mkApp3 (mkConst ``Pf.none) PE q rflTrue)
        else
          let A := ls.foldl (fun s l => s ||| (1 <<< bitI l)) 0
          addD (nm i) linkT (link A (mkAppN (mkConst ``Pf.val) #[PE, nat A, q, rflTrue]))
          cs := cs.set! i (mkConst (nm i))
    let t4 ← IO.monoMsNow
    logInfo m!"{patN}: {nc} clauses, used {used}; {lems} derived clauses, {hints} steps; ms: {t1-t0} {t2-t1} {t3-t2} {t4-t3}"

syntax (name := noFamily) "no_family " ident str* : command

@[command_elab noFamily] def elabNoFamily : CommandElab := fun stx => do
  let opts := stx[2].getArgs.map fun s => s.isStrLit?.getD ""
  match stx[1].getId with
  | `peresP => patternProof `EssentialBases.Srch.peres ``peresP peresP true opts
  | `cubicP => patternProof `EssentialBases.Srch.cubic ``cubicP cubicP false opts
  | _ => throwError "peresP or cubicP"

end EssentialBases.Srch
