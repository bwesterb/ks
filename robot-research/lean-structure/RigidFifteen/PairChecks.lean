import RigidFifteen.PairData
import RigidFifteen.Place

/-! # The finite checks of 049zzg, by the kernel -/

namespace RigidFifteen

def looseL : List ℕ := [3, 4, 7, 8, 10, 12]
def bodyL : List ℕ := [4, 6, 10, 12]

def ptB (i : ℕ) : Fin 3 → Z3 := ptsB.getD i ![(1,0,0), (0,0,0), (0,0,0)]
def ptY (i : ℕ) : Fin 3 → ℤ := ptsY.getD i ![1, 0, 0]
def dotZ (p q : Fin 3 → ℤ) : ℤ := p 0 * q 0 + p 1 * q 1 + p 2 * q 2

/-- An integer times an element of `ℤ[t]`. -/
def smZ (n : ℤ) (p : Z3) : Z3 := (n * p.1, n * p.2.1, n * p.2.2)

def idB (i a : ℕ) : ℕ := (matB >>> (8 * (30 * i + a))) &&& 255
def idY (i a : ℕ) : ℕ := (matY >>> (8 * (25 * i + a))) &&& 255
def valN (k : ℕ) : Z3 × ℕ := vals.getD k ((0,0,0), 1)

/-- The metric cross product: at right angles to both. -/
def ncr (p q : Fin 3 → Z3) : Fin 3 → Z3 := ![mulZ (0,1,0) (crossZ p q 0), crossZ p q 1, mulZ (0,1,0) (crossZ p q 2)]

/-! ### The two systems -/

theorem ptB_table : ∀ i : Fin 15, ptB i = table i := by decide +kernel
theorem ptY_poles : ∀ i : Fin 13, ptY i = poles i := by decide +kernel
theorem ptB_ne : ∀ i : Fin 30, ∃ k, ptB i k ≠ 0 := by decide +kernel
theorem ptY_ne : ∀ i : Fin 25, ptY i ≠ 0 := by decide +kernel

/-- Each right angle has its common normal in the list. -/
theorem thirdB : ∀ i j : Fin 15, i ≠ j → form (ptB i) (ptB j) = 0 → ∃ m : Fin 30, form (ptB m) (ptB i) = 0 ∧ form (ptB m) (ptB j) = 0 := by decide +kernel
theorem thirdY : ∀ i j : Fin 13, i ≠ j → dotZ (ptY i) (ptY j) = 0 → ∃ m : Fin 25, dotZ (ptY m) (ptY i) = 0 ∧ dotZ (ptY m) (ptY j) = 0 := by decide +kernel

theorem termB_all : ∀ l : Fin 15, l.val ∈ looseL → ∀ j : Fin 15, l ≠ j → form (ptB l) (ptB j) = 0 → ∀ m : Fin 30, form (ptB m) (ptB l) = 0 → form (ptB m) (ptB j) = 0 → m.val ∈ termB l := by decide +kernel
theorem termY_all : ∀ l : Fin 13, l.val ∈ bodyL → ∀ j : Fin 13, l ≠ j → dotZ (ptY l) (ptY j) = 0 → ∀ m : Fin 25, dotZ (ptY m) (ptY l) = 0 → dotZ (ptY m) (ptY j) = 0 → m.val ∈ termY l := by decide +kernel

/-- No body diagonal is in a base of the thirteen. -/
theorem body_free : ∀ l : Fin 13, l.val ∈ bodyL → ∀ i : Fin 13, l ≠ i → dotZ (ptY l) (ptY i) = 0 → ∀ j : Fin 13, l ≠ j → dotZ (ptY l) (ptY j) = 0 → i ≠ j → dotZ (ptY i) (ptY j) ≠ 0 := by decide +kernel

/-- No loose label is in a base of the fifteen. -/
theorem loose_free' : (looseL.all fun l => (List.range 15).all fun i => (List.range 15).all fun j => l == i || l == j || i == j || form (ptB l) (ptB i) != 0 || form (ptB l) (ptB j) != 0 || form (ptB i) (ptB j) != 0) = true := by
  decide +kernel

def detI (p q r : Fin 3 → ℤ) : ℤ := crZ p q 0 * r 0 + crZ p q 1 * r 1 + crZ p q 2 * r 2
theorem detY : ∀ i j k : Fin 13, i < j → j < k → detI (ptY i) (ptY j) (ptY k) ≠ 0 ∨ ∃ m : Fin 13, dotZ (ptY m) (ptY i) = 0 ∧ dotZ (ptY m) (ptY j) = 0 := by decide +kernel

/-- Two body diagonals have an old common normal. -/
theorem two_bodies : ∀ i : Fin 13, i.val ∈ bodyL → ∀ j : Fin 13, j.val ∈ bodyL → i ≠ j → ∃ m : Fin 13, dotZ (ptY m) (ptY i) = 0 ∧ dotZ (ptY m) (ptY j) = 0 := by decide +kernel

/-! ### Squared cosines -/

theorem cosB_check : ∀ i a : Fin 30, idB i a < 126 ∧ smZ (valN (idB i a)).2 (mulZ (form (ptB i) (ptB a)) (form (ptB i) (ptB a))) = mulZ (valN (idB i a)).1 (mulZ (form (ptB i) (ptB i)) (form (ptB a) (ptB a))) := by decide +kernel
theorem cosY_check : ∀ i a : Fin 25, idY i a < 126 ∧ (valN (idY i a)).1.2 = 0 ∧ ((valN (idY i a)).2 : ℤ) * (dotZ (ptY i) (ptY a) * dotZ (ptY i) (ptY a)) = (valN (idY i a)).1.1 * (dotZ (ptY i) (ptY i) * dotZ (ptY a) (ptY a)) := by decide +kernel
theorem vals_pos : ∀ k : Fin 126, 0 < (valN k).2 := by decide +kernel
theorem vals_ne : ((List.range 126).all fun a => (List.range 126).all fun b => a == b || smZ (valN b).2 (valN a).1 != smZ (valN a).2 (valN b).1) = true := by decide +kernel

/-- Check 1 of the text, and the set `W`: no squared cosine in the first list is `w/36` for these `w`, but all those between the lists of two body diagonals are. -/
def wW : List ℤ := [1, 4, 8, 16, 25, 32]
def wIds : List ℕ := [6, 8, 10, 12, 13, 14]
theorem wB : ((List.range 30).all fun i => (List.range 30).all fun a => !wIds.contains (idB i a)) = true := by decide +kernel
theorem wY : (bodyL.all fun y => bodyL.all fun z => y == z || (y :: termY y).all fun a => (z :: termY z).all fun b => wIds.contains (idY a b)) = true := by decide +kernel
theorem w_vals : ∀ k ∈ wIds, ∃ w ∈ wW, (valN k).1.2 = 0 ∧ 36 * (valN k).1.1 = w * (valN k).2 := by decide +kernel

/-- The squared cosine of `p`, `q` is none of the `w/36`. -/
def nW (p q : Fin 3 → Z3) : Bool :=
  let a := smZ 36 (mulZ (form p q) (form p q))
  let b := mulZ (form p p) (form q q)
  wW.all fun w => a != smZ w b

/-- Check 2 of the text. -/
theorem check2 : ((List.range 15).all fun a => (List.range 15).all fun b => b ≤ a || ((List.range 15).any fun m => form (ptB m) (ptB a) == 0 && form (ptB m) (ptB b) == 0) ||
    let q := ncr (ptB a) (ptB b); let qa := ncr q (ptB a); let qb := ncr q (ptB b)
    (List.range 30).all fun i => nW (ptB i) q && nW (ptB i) qa && nW (ptB i) qb) = true := by decide +kernel

/-! ### The search for coincidences -/

/-- A coincidence: the label it serves, a number in the first system, a number in the second. -/
abbrev Cand := ℕ × ℕ × ℕ

/-- Choose `k` of the labels in turn, a candidate for each, all compatible; is `ok` true for every complete choice?  The first number is the number of labels. -/
def srch (comp : Cand → Cand → Bool) (ok : List Cand → Bool) : ℕ → ℕ → List (List Cand) → List Cand → Bool
  | _, 0, _, acc => ok acc
  | n + 1, k + 1, L :: Ls, acc => (L.all fun c => srch comp ok n k (Ls.map fun M => M.filter (comp c)) (c :: acc)) && srch comp ok n (k + 1) Ls acc
  | _, _ + 1, _, _ => true

/-- The candidates at the label `l` of the first system: a terminal there on a ray of the second system, or `l` itself on a terminal of the second. -/
def cands (term : ℕ → List ℕ) (n' N' l : ℕ) : List Cand := (term l).flatMap (fun m => (List.range n').map fun q => (l, m, q)) ++ (List.range' n' (N' - n')).map fun e => (l, l, e)

def compBB (c d : Cand) : Bool := idB c.2.1 d.2.1 == idB c.2.2 d.2.2
def compBY (c d : Cand) : Bool := idB c.2.1 d.2.1 == idY c.2.2 d.2.2

/-- **No four loose labels of the fifteen are served by a second copy.** -/
theorem searchBB : srch compBB (fun _ => false) 6 4 (looseL.map (cands termB 15 30)) [] = true := by decide +kernel

/-- `9 c(i,k) + 8 c(j,k) ≠ 8` (check 3). -/
def not8 (i j k : ℕ) : Bool :=
  let a := mulZ (form (ptB k) (ptB i)) (form (ptB k) (ptB i)); let b := mulZ (form (ptB k) (ptB k)) (form (ptB i) (ptB i))
  let c := mulZ (form (ptB k) (ptB j)) (form (ptB k) (ptB j)); let d := mulZ (form (ptB k) (ptB k)) (form (ptB j) (ptB j))
  smZ 9 (mulZ a d) + smZ 8 (mulZ c b) != smZ 8 (mulZ b d)

/-- For the coincidence `c0` of the body diagonal `y` and three others: `y` itself lies on a terminal `i`, a neighbour of `y` on a terminal `j`, and check 3 holds at the labels not served. -/
def okBY (c0 : Cand) (acc : List Cand) : Bool :=
  acc.any fun c => c0.2.2 == c0.1 && decide (c.2.2 < 13) && c.2.2 != c0.1 && dotZ (ptY c.2.2) (ptY c0.1) == 0 && looseL.all fun l => (acc.any fun d => d.1 == l) || not8 c0.2.1 c.2.1 l

/-- The coincidences of a body diagonal, first system first. -/
def candsY (y : ℕ) : List Cand := (cands termY 15 30 y).map fun c => (c.1, c.2.2, c.2.1)

theorem searchBY : (bodyL.all fun y => (candsY y).all fun c0 =>
    let Ls := looseL.map fun l => (cands termB 13 25 l).filter (compBY c0)
    srch compBY (okBY c0) 6 3 Ls [] && srch compBY (fun _ => false) 6 4 Ls []) = true := by decide +kernel

/-- The other body diagonal at a face diagonal, and its squared cosine 1/9. -/
theorem other_body : ∀ y : Fin 13, y.val ∈ bodyL → ∀ f : Fin 13, f ≠ y → dotZ (ptY f) (ptY y) = 0 → ∃ z : Fin 13, z.val ∈ bodyL ∧ z ≠ y ∧ z ≠ f ∧ dotZ (ptY z) (ptY f) = 0 ∧
    9 * (dotZ (ptY z) (ptY y) * dotZ (ptY z) (ptY y)) = dotZ (ptY z) (ptY z) * dotZ (ptY y) (ptY y) := by decide +kernel

end RigidFifteen
