import HigherCounts.Data

/-!
# The degree tables of 066h, for the kernel

Codes, extra degrees `m` and numbers `q` are lists, one entry per centre.
-/

namespace HigherCounts

/-! ### The savings, minimised for each number of private rays with one extra neighbour -/

/-- The savings of one base with `0, 1, …` such rays. -/
def slot (b : Bool) (k : ℕ × ℕ × ℕ) : List ℕ := (List.range (3 - k.1 + 1)).map fun j => BlockedCandidates.tab b k.1 k.2.1 k.2.2 j

/-- The least sum of the savings of the twelve bases, for each total. -/
def least (b : Bool) (ks : List (ℕ × ℕ × ℕ)) : List ℕ := BlockedCandidates.minT 22 (ks.map (slot b))

/-! ### The lists of extra degrees -/

/-- The lower bound for `m`. -/
def lo (c : ℕ) : ℕ := if c = 0 then 2 else if c = 11 then 0 else 1
/-- The centre mates. -/
def zc (c : ℕ) : ℕ := c / 10 + c % 10

/-- All lists `m` with `lo ≤ m` and `m + z ≤ 4`. -/
def mlists : List ℕ → List (List ℕ)
  | [] => [[]]
  | c :: cs => (List.range (5 - zc c - lo c)).flatMap fun a => (mlists cs).map fun l => (a + lo c) :: l

/-- All lists `q` with `q ≤ m` and `z + m + q ≤ 4`. -/
def qlists : List ℕ → List ℕ → List (List ℕ)
  | c :: cs, m :: ms => (List.range (min m (4 - m - zc c) + 1)).flatMap fun a => (qlists cs ms).map fun l => a :: l
  | _, _ => [[]]

/-- Sums over the centres. -/
def s2 (f : ℕ → ℕ → ℕ) (cs ms : List ℕ) : ℕ := (List.zipWith f cs ms).sum
def s3 (f : ℕ → ℕ → ℕ → ℕ) (cs ms qs : List ℕ) : ℕ := (List.zipWith (fun c p => f c p.1 p.2) cs (List.zip ms qs)).sum

/-- `U` of 056r. -/
def uprice (c m : ℕ) : ℕ := BlockedCandidates.price (c / 10) (c % 10) m
/-- The capped degree at a centre in a base of three centres. -/
def rcap (c m : ℕ) : ℕ := if c / 10 = 2 then min m 2 else 0

/-- The two inequalities of 056r for `M`, the sums `U`, `R`, `Z` over the centres, `d` over the private rays, `H`; `D = 44 + H - d`. -/
def two (S1 S2 : List ℕ) (M U R Z d H : ℕ) : Bool :=
  Nat.ble (10 ^ 7 + 129284 * H + S1.getD (44 + H - d) 0) (155524 * d + U) &&
  Nat.ble (25 * 10 ^ 7 + 63500 * H + 17 * S2.getD (44 + H - d) 0 + 456000 * R) (3636250 * d + 17 * U + 8 * (446582 * M + 122963 * Z))

/-- The pairs `m`, `H` that survive at `E` extra pairs, for the lists `ms`. -/
def rowsOf (cs : List ℕ) (S1 S2 : List ℕ) (E : ℕ) (ls : List (List ℕ)) : List (List ℕ × ℕ) :=
  ls.flatMap fun ms =>
    let M := ms.sum
    let U := s2 uprice cs ms
    let d := 2 * E - M
    if Nat.ble (10 ^ 7 + 129284 * (d - 44)) (155524 * d + U) && Nat.ble 22 d then
      let R := s2 rcap cs ms
      ((List.range (d - 21)).filter fun H => Nat.ble d (44 + H) && two S1 S2 M U R (cs.map zc).sum d H).map fun H => (ms, H)
    else []

/-! ### The conditions for `q` -/

/-- Even sum, no entry above half of it, and the consequence of 066g. -/
def fits (cs ms qs : List ℕ) : Bool :=
  let Q := qs.sum
  Nat.beq (Q % 2) 0 && qs.all (fun q => Nat.ble (2 * q) Q) &&
    Nat.ble (s3 (fun c m q => if c = 0 ∨ (c = 10 ∧ m = 1) then 0 else q) cs ms qs) (s3 (fun c _ q => if c = 0 then q else 0) cs ms qs)

/-- Twice the upper bound of 066h, section 4, without its negative terms. -/
def upper (T : ℕ → ℕ → ℕ → ℕ) (cs ms qs : List ℕ) (H : ℕ) : ℕ :=
  2 * s3 T cs ms qs + 14777940 + 155680 * H
/-- The negative terms. -/
def lower (cs ms qs : List ℕ) (E H : ℕ) : ℕ :=
  31700 * (E + ms.sum) + 15850 * (qs.sum + (cs.map zc).sum) + 267720 * (44 + H + ms.sum - 2 * E)

/-- The prices of the text (section 2). -/
def text (c m q : ℕ) : ℕ := match c, m, q with
  | 0, 2, 0 => 434000 | 0, 2, 1 => 446000 | 0, 2, 2 => 461000 | 0, 3, 0 => 542820 | 0, 3, 1 => 575300 | 0, 4, 0 => 627600
  | 10, 1, 0 => 374400 | 10, 1, 1 => 388500 | 10, 2, 0 => 531350 | 10, 2, 1 => 562400 | 10, 3, 0 => 596000
  | 11, 0, 0 => 307000 | 11, 1, 0 => 517900 | 11, 1, 1 => 538500 | 11, 2, 0 => 589900
  | 20, 1, 0 => 461900 | 20, 1, 1 => 470000 | 20, 2, 0 => 601480
  | _, _, _ => 0

example : 2 * (15850 * (66 - 7) + 94500 + 22 * 289060) = 14777940 := by decide

def codesOf (L : Bases) : List ℕ := (cen L).map (code L)
def keysOf (L : Bases) : List (ℕ × ℕ × ℕ) := L.map (key L)

/-- The conditions of section 3 for line 52: `h` the sum of `q` over the codes 20, `a` over the codes 00.  `false`: the case `a ≤ 6`; `true`: the case `a = 7`. -/
def sect3 (b : Bool) (cs ms qs : List ℕ) : Bool :=
  let h := s3 (fun c _ q => if c = 0 then 0 else q) cs ms qs
  let a := s3 (fun c _ q => if c = 0 then q else 0) cs ms qs
  if b then Nat.beq h 1 && Nat.beq a 7
  else Nat.ble h 1 && Nat.ble a 6 && (!Nat.beq a 6 || Nat.beq (s3 (fun c _ q => if c = 0 ∧ q = 0 then 1 else 0) cs ms qs) 0)

/-- What remains to be checked for `q`: every row without the conditions of section 3 (`none`), or one of their two cases. -/
def cond (o : Option Bool) (cs ms qs : List ℕ) : Bool := fits cs ms qs && match o with
  | none => true
  | some b => sect3 b cs ms qs

/-- Twice the saving on the special edge. -/
def bonus : Option Bool → ℕ
  | some true => 28000
  | _ => 0

/-- **The check** at `E` extra pairs: in every surviving row `H ≤ 1`, and the upper bound is less than `10⁷`. -/
def check (T : ℕ → ℕ → ℕ → ℕ) (os : List (Option Bool)) (L : Bases) (E : ℕ) : Bool :=
  (rowsOf (codesOf L) (least false (keysOf L)) (least true (keysOf L)) E (mlists (codesOf L))).all fun r => Nat.ble r.2 1 &&
    (qlists (codesOf L) r.1).all fun q => os.all fun o => !cond o (codesOf L) r.1 q ||
      Nat.blt (upper T (codesOf L) r.1 q r.2) (20000000 + lower (codesOf L) r.1 q E r.2 + bonus o)

/-! ### The table of section 1 -/

/-- Sorted within each code. -/
def sorted : List ℕ → List ℕ → Bool
  | c :: c' :: cs, m :: m' :: ms => (!Nat.beq c c' || Nat.ble m m') && sorted (c' :: cs) (m' :: ms)
  | _, _ => true

/-- The surviving rows, sorted within each code: the enumeration of the text. -/
def rows (L : Bases) (E : ℕ) : List (List ℕ × ℕ) :=
  rowsOf (codesOf L) (least false (keysOf L)) (least true (keysOf L)) E ((mlists (codesOf L)).filter (sorted (codesOf L)))

/-- The least value of `10⁷` minus the upper bound, over all rows and all `q` that satisfy one of the conditions `os`, doubled. -/
def slack (T : ℕ → ℕ → ℕ → ℕ) (os : List (Option Bool)) (L : Bases) (E : ℕ) : ℕ :=
  ((rows L E).flatMap fun r => os.flatMap fun o => ((qlists (codesOf L) r.1).filter (cond o (codesOf L) r.1)).map fun q =>
    20000000 + lower (codesOf L) r.1 q E r.2 + bonus o - upper T (codesOf L) r.1 q r.2).foldl min 20000000

/-- The conditions used on the line `i`. -/
def conds (i : ℕ) : List (Option Bool) := if i = 52 then [some false, some true] else [none]
/-- The count `E` tested on the line `i`. -/
def tested (i : ℕ) : ℕ := if i = 45 ∨ i = 52 ∨ i = 53 then 28 else 27

set_option maxRecDepth 100000 in
/-- **The table of 066h, section 1**, with the prices of section 2: the number of surviving rows, how many of them have `H = 1`, and twice the least deficit. -/
theorem table : seven.map (fun i => ((rows (line i) (tested i)).length, ((rows (line i) (tested i)).filter fun r => Nat.beq r.2 1).length,
      ((rows (line i) (tested i)).all fun r => Nat.ble r.2 1), slack text (conds i) (line i) (tested i))) =
    [(3, 0, true, 2 * 63090), (11, 1, true, 2 * 6140), (1, 0, true, 2 * 134130), (11, 1, true, 2 * 13390), (6, 0, true, 2 * 25290),
      (10, 2, true, 2 * 850), (4, 0, true, 2 * 46990)] := by decide +kernel

/-- 46 rows. -/
theorem rows_total : (seven.map fun i => (rows (line i) (tested i)).length).sum = 46 := by
  have h := congrArg (fun l => (l.map Prod.fst).sum) table
  simpa [List.map_map, Function.comp_def] using h

end HigherCounts
