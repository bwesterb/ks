import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# A small checker: polynomials in two variables over `ℤ[√2]`, positive on the unit square

A number `a + b √2` is a pair of integers, a polynomial in `Y` a list of numbers (constant term first), a
polynomial in `X` a list of polynomials in `Y`.  `check` splits the unit square in halves along a given tree;
in every leaf the Bernstein coefficients of the listed polynomials are non-negative.  All arithmetic is in ℤ.  `check_sound` says what a successful run proves.
-/

namespace TwoWinners

/-- `a + b √2`. -/
abbrev Num := ℤ × ℤ
/-- Polynomials in `Y`. -/
abbrev Row := List Num
/-- Polynomials in `X` and `Y`. -/
abbrev Pol := List Row

namespace Num
noncomputable def val (a : Num) : ℝ := a.1 + a.2 * √2
def add (a b : Num) : Num := (a.1 + b.1, a.2 + b.2)
def mul (a b : Num) : Num := (a.1 * b.1 + 2 * (a.2 * b.2), a.1 * b.2 + a.2 * b.1)
def dbl (n : ℕ) (a : Num) : Num := (a.1 * 2 ^ n, a.2 * 2 ^ n)
/-- A lower bound for `10¹² (a + b √2)`. -/
def low (a : Num) : ℤ := a.1 * 1000000000000 + (if 0 ≤ a.2 then a.2 * 1414213562373 else a.2 * 1414213562374)

theorem s2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)

theorem val_add (a b : Num) : val (add a b) = val a + val b := by simp only [val, add]; push_cast; ring
theorem val_mul (a b : Num) : val (mul a b) = val a * val b := by
  simp only [val, mul]; push_cast; linear_combination (-(a.2 : ℝ) * b.2) * s2
theorem val_dbl (n : ℕ) (a : Num) : val (dbl n a) = 2 ^ n * val a := by simp only [val, dbl]; push_cast; ring
theorem low_le (a : Num) : (low a : ℝ) ≤ 10 ^ 12 * val a := by
  have h1 : (1.414213562373 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √2 ≤ (1.414213562374 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  unfold low val
  split_ifs with h
  · have : (0:ℝ) ≤ a.2 := by exact_mod_cast h
    push_cast; nlinarith
  · have : (a.2:ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
    push_cast; nlinarith
end Num

open Num

/-! ### Rows -/

noncomputable def ev (y : ℝ) : Row → ℝ
  | [] => 0
  | a :: l => val a + y * ev y l

def radd : Row → Row → Row
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => add a b :: radd l m

def rsmul (a : Num) (l : Row) : Row := l.map (mul a)

def rmul : Row → Row → Row
  | [], _ => []
  | a :: l, m => radd (rsmul a m) ((0, 0) :: rmul l m)

theorem ev_radd (y : ℝ) : ∀ l m, ev y (radd l m) = ev y l + ev y m
  | [], m => by simp [radd, ev]
  | a :: l, [] => by simp [radd, ev]
  | a :: l, b :: m => by simp only [radd, ev, ev_radd y l m, val_add]; ring

theorem ev_rsmul (y : ℝ) (a : Num) : ∀ l, ev y (rsmul a l) = val a * ev y l
  | [] => by simp [rsmul, ev]
  | b :: l => by
      have := ev_rsmul y a l
      simp only [rsmul] at this
      simp only [rsmul, List.map_cons, ev, this, val_mul]; ring

theorem ev_rmul (y : ℝ) : ∀ l m, ev y (rmul l m) = ev y l * ev y m
  | [], m => by simp [rmul, ev]
  | a :: l, m => by
      rw [rmul, ev_radd, ev_rsmul]
      simp only [ev, ev_rmul y l m, val]; push_cast; ring

/-! ### Polynomials in two variables -/

noncomputable def ev2 (x y : ℝ) : Pol → ℝ
  | [] => 0
  | a :: l => ev y a + x * ev2 x y l

def padd : Pol → Pol → Pol
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => radd a b :: padd l m

def psmul (a : Row) (l : Pol) : Pol := l.map (rmul a)

def pmul : Pol → Pol → Pol
  | [], _ => []
  | a :: l, m => padd (psmul a m) ([] :: pmul l m)

theorem ev_padd (x y : ℝ) : ∀ l m, ev2 x y (padd l m) = ev2 x y l + ev2 x y m
  | [], m => by simp [padd, ev2]
  | a :: l, [] => by simp [padd, ev2]
  | a :: l, b :: m => by simp only [padd, ev2, ev_padd x y l m, ev_radd]; ring

theorem ev_psmul (x y : ℝ) (a : Row) : ∀ l, ev2 x y (psmul a l) = ev y a * ev2 x y l
  | [] => by simp [psmul, ev2]
  | b :: l => by
      have := ev_psmul x y a l
      simp only [psmul] at this
      simp only [psmul, List.map_cons, ev2, this, ev_rmul]; ring

theorem ev_pmul (x y : ℝ) : ∀ l m, ev2 x y (pmul l m) = ev2 x y l * ev2 x y m
  | [], m => by simp [pmul, ev2]
  | a :: l, m => by
      rw [pmul, ev_padd, ev_psmul]
      simp only [ev2, ev_pmul x y l m, ev]; ring

/-! ### Expressions -/

/-- Expressions in `X`, `Y` with coefficients in `ℤ[√2]`. -/
inductive Ex
  | c (a b : ℤ)
  | x
  | y
  | add (p q : Ex)
  | mul (p q : Ex)

noncomputable def Ex.val (x y : ℝ) : Ex → ℝ
  | c a b => a + b * √2
  | .x => x
  | .y => y
  | add p q => p.val x y + q.val x y
  | mul p q => p.val x y * q.val x y

def Ex.pol : Ex → Pol
  | c a b => [[(a, b)]]
  | .x => [[], [(1, 0)]]
  | .y => [[(0, 0), (1, 0)]]
  | add p q => padd p.pol q.pol
  | mul p q => pmul p.pol q.pol

theorem Ex.val_pol (x y : ℝ) : ∀ e : Ex, ev2 x y e.pol = e.val x y
  | c a b => by simp [pol, ev2, ev, val, Num.val]
  | .x => by simp [pol, ev2, ev, val, Num.val]
  | .y => by simp [pol, ev2, ev, val, Num.val]
  | add p q => by rw [pol, ev_padd, val_pol x y p, val_pol x y q]; rfl
  | mul p q => by rw [pol, ev_pmul, val_pol x y p, val_pol x y q]; rfl

def deg (P : Pol) : ℕ := P.foldr (fun r n => max r.length n) 0

theorem length_le_deg : ∀ (P : Pol), ∀ r ∈ P, r.length ≤ deg P
  | [], r, h => by simp at h
  | a :: P, r, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact (length_le_deg P r h).trans (le_max_right _ _)

/-! ### Division by powers of `X` -/

/-- Removes the first `n` rows if they are zero. -/
def divX : ℕ → Pol → Option Pol
  | 0, l => some l
  | _ + 1, [] => some []
  | n + 1, a :: l => if a.all fun z => z == (0, 0) then divX n l else none

theorem ev_zero (y : ℝ) : ∀ l : Row, (l.all fun z => z == (0, 0)) = true → ev y l = 0
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      rw [ev, h.1, ev_zero y l h.2]; simp [val]

theorem ev_divX (x y : ℝ) : ∀ (n : ℕ) (l m : Pol), divX n l = some m → ev2 x y l = x ^ n * ev2 x y m
  | 0, l, m, h => by simp only [divX, Option.some.injEq] at h; rw [h]; ring
  | n + 1, [], m, h => by simp only [divX, Option.some.injEq] at h; rw [← h]; simp [ev2]
  | n + 1, a :: l, m, h => by
      rw [divX] at h
      split_ifs at h with h0
      rw [ev2, ev_zero y a h0, ev_divX x y n l m h]; ring

/-! ### Halving the square -/

/-- `p (y + 1)`. -/
def shift : Row → Row
  | [] => []
  | a :: l => let m := shift l; radd [a] (radd m ((0, 0) :: m))

theorem ev_shift (y : ℝ) : ∀ l : Row, ev y (shift l) = ev (y + 1) l
  | [] => rfl
  | a :: l => by
      simp only [shift, ev_radd, ev, ev_shift y l, val]; push_cast; ring

/-- The same in `X`. -/
def halfX : Pol → Pol
  | [] => []
  | a :: l => a.map (dbl l.length) :: halfX l

theorem ev_map_dbl (y : ℝ) (n : ℕ) : ∀ l : Row, ev y (l.map (dbl n)) = 2 ^ n * ev y l
  | [] => by simp [ev]
  | a :: l => by simp only [List.map_cons, ev, ev_map_dbl y n l, val_dbl]; ring

theorem ev_halfX (x y : ℝ) : ∀ l : Pol, 2 * ev2 x y (halfX l) = 2 ^ l.length * ev2 (x / 2) y l
  | [] => by simp [halfX, ev2]
  | a :: l => by
      simp only [halfX, ev2, ev_map_dbl, List.length_cons, pow_succ]
      linear_combination x * ev_halfX x y l

def shiftX : Pol → Pol
  | [] => []
  | a :: l => let m := shiftX l; padd [a] (padd m ([] :: m))

theorem ev_shiftX (x y : ℝ) : ∀ l : Pol, ev2 x y (shiftX l) = ev2 (x + 1) y l
  | [] => rfl
  | a :: l => by simp only [shiftX, ev_padd, ev2, ev_shiftX x y l, ev]; ring

/-- All rows get the same length (needed because `half` scales by the length). -/
def halfRow : ℕ → Row → Row
  | _, [] => []
  | n, a :: l => dbl n a :: halfRow (n - 1) l

theorem ev_halfRow (y : ℝ) : ∀ (n : ℕ) (l : Row), l.length ≤ n + 1 → 2 * ev y (halfRow n l) = 2 ^ (n + 1) * ev (y / 2) l
  | n, [], _ => by simp [halfRow, ev]
  | 0, [a], _ => by simp [halfRow, ev, val_dbl]
  | 0, _ :: _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
      have := ev_halfRow y n l (by simpa using h)
      simp only [halfRow, ev, val_dbl, Nat.add_sub_cancel]
      rw [pow_succ 2 (n + 1)]
      linear_combination y * this

def halfY (P : Pol) : Pol := P.map (halfRow (deg P - 1))
def shiftY (P : Pol) : Pol := P.map shift

theorem ev_map (x y y' k : ℝ) (f : Row → Row) : ∀ P : Pol, (∀ r ∈ P, ev y (f r) = k * ev y' r) →
    ev2 x y (P.map f) = k * ev2 x y' P
  | [], _ => by simp [ev2]
  | a :: P, h => by
      simp only [List.map_cons, ev2, h a (by simp), ev_map x y y' k f P fun r hr => h r (by simp [hr])]; ring

theorem ev_halfY (x y : ℝ) (P : Pol) : ev2 x y (halfY P) = 2 ^ (deg P - 1) * ev2 x (y / 2) P := by
  refine ev_map x y (y / 2) _ _ P fun r hr => ?_
  have h := ev_halfRow y (deg P - 1) r (by have := length_le_deg P r hr; omega)
  rw [pow_succ] at h; linarith

theorem ev_shiftY (x y : ℝ) (P : Pol) : ev2 x y (shiftY P) = ev2 x (y + 1) P := by
  rw [shiftY, ev_map x y (y + 1) 1 shift P fun r _ => by rw [ev_shift, one_mul], one_mul]

/-! ### Positivity: Bernstein coefficients -/

/-- `∑ b_k y^k z^(n-k)`, `n + 1` the length of the list. -/
noncomputable def hom (y z : ℝ) : Row → ℝ
  | [] => 0
  | b :: l => val b * z ^ l.length + y * hom y z l

theorem hom_nonneg {y z : ℝ} (y0 : 0 ≤ y) (z0 : 0 ≤ z) : ∀ l : Row, (l.all fun b => decide (0 ≤ low b)) = true →
    0 ≤ hom y z l
  | [], _ => le_rfl
  | b :: l, h => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : (0:ℝ) ≤ low b := by exact_mod_cast h.1
      have h2 := low_le b
      have h3 : 0 ≤ val b := by linarith
      have := hom_nonneg y0 z0 l h.2
      simp only [hom]; positivity

theorem length_radd : ∀ l m : Row, l.length = m.length → (radd l m).length = l.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: m, h => by simp only [radd, List.length_cons]; rw [length_radd l m (by simpa using h)]

theorem hom_radd (y z : ℝ) : ∀ l m : Row, l.length = m.length → hom y z (radd l m) = hom y z l + hom y z m
  | [], [], _ => by simp [radd, hom]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: m, h => by
      have h : l.length = m.length := by simpa using h
      simp only [radd, hom, hom_radd y z l m h, val_add, length_radd l m h, h]; ring

theorem hom_rsmul (y z : ℝ) (a : Num) : ∀ l, hom y z (rsmul a l) = val a * hom y z l
  | [] => by simp [rsmul, hom]
  | b :: l => by
      have := hom_rsmul y z a l
      simp only [rsmul] at this
      simp only [rsmul, List.map_cons, hom, this, val_mul, List.length_map]; ring

theorem hom_snoc (y z : ℝ) : ∀ l, hom y z (l ++ [(0, 0)]) = z * hom y z l
  | [] => by simp [hom, val]
  | b :: l => by
      simp only [List.cons_append, hom, hom_snoc y z l, List.length_append, List.length_cons, List.length_nil]
      ring

/-- The binomial coefficients. -/
def ones : ℕ → Row
  | 0 => [(1, 0)]
  | n + 1 => radd ((0, 0) :: ones n) (ones n ++ [(0, 0)])

theorem length_ones : ∀ n, (ones n).length = n + 1
  | 0 => rfl
  | n + 1 => by rw [ones, length_radd _ _ (by simp)]; simp [length_ones n]

theorem hom_ones {y z : ℝ} (h : y + z = 1) : ∀ n, hom y z (ones n) = 1
  | 0 => by simp [ones, hom, val]
  | n + 1 => by
      rw [ones, hom_radd _ _ _ _ (by simp), hom_snoc, hom, hom_ones h n]; simp [val, h]

/-- The Bernstein coefficients of a row. -/
def bern : Row → Row
  | [] => []
  | a :: l => radd (rsmul a (ones l.length)) ((0, 0) :: bern l)

theorem length_bern : ∀ l, (bern l).length = l.length
  | [] => rfl
  | a :: l => by
      have : (rsmul a (ones l.length)).length = l.length + 1 := by rw [rsmul, List.length_map, length_ones]
      rw [bern, length_radd _ _ (by rw [this]; simp [length_bern l]), this]; rfl

theorem hom_bern {y z : ℝ} (h : y + z = 1) : ∀ l, hom y z (bern l) = ev y l
  | [] => rfl
  | a :: l => by
      have : (rsmul a (ones l.length)).length = l.length + 1 := by rw [rsmul, List.length_map, length_ones]
      rw [bern, hom_radd _ _ _ _ (by rw [this]; simp [length_bern l]), hom_rsmul, hom_ones h, hom, hom_bern h l, ev]
      simp [val]

/-- Zeros at the end; a higher degree gives better Bernstein coefficients. -/
def pad (n : ℕ) (l : Row) : Row := l ++ List.replicate (n - l.length) (0, 0)

theorem ev_zeros (y : ℝ) : ∀ n : ℕ, ev y (List.replicate n (0, 0)) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, ev, ev_zeros y n]; simp [val]

theorem ev_append_zeros (y : ℝ) (n : ℕ) : ∀ l : Row, ev y (l ++ List.replicate n (0, 0)) = ev y l
  | [] => ev_zeros y n
  | a :: l => by rw [List.cons_append, ev, ev, ev_append_zeros y n l]

def rowOK (n : ℕ) (l : Row) : Bool := (bern (pad n l)).all fun b => decide (0 ≤ low b)

theorem rowOK_sound {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) {n : ℕ} {l : Row} (h : rowOK n l = true) :
    0 ≤ ev y l := by
  rw [← ev_append_zeros y (n - l.length) l, ← hom_bern (z := 1 - y) (by ring)]
  exact hom_nonneg y0 (by linarith) _ h

/-- The same in `X`, with rows as coefficients. -/
noncomputable def homX (y x z : ℝ) : Pol → ℝ
  | [] => 0
  | b :: l => ev y b * z ^ l.length + x * homX y x z l

theorem homX_nonneg {y x z : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) (x0 : 0 ≤ x) (z0 : 0 ≤ z) {n : ℕ} :
    ∀ l : Pol, l.all (rowOK n) = true → 0 ≤ homX y x z l
  | [], _ => le_rfl
  | b :: l, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have := rowOK_sound y0 y1 h.1
      have := homX_nonneg y0 y1 x0 z0 l h.2
      simp only [homX]; positivity

theorem length_padd : ∀ l m : Pol, l.length = m.length → (padd l m).length = l.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: m, h => by simp only [padd, List.length_cons]; rw [length_padd l m (by simpa using h)]

theorem homX_padd (y x z : ℝ) : ∀ l m : Pol, l.length = m.length →
    homX y x z (padd l m) = homX y x z l + homX y x z m
  | [], [], _ => by simp [padd, homX]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: m, h => by
      have h : l.length = m.length := by simpa using h
      simp only [padd, homX, homX_padd y x z l m h, ev_radd, length_padd l m h, h]; ring

theorem homX_map (y x z : ℝ) (r : Row) : ∀ l : Row, homX y x z (l.map fun a => rsmul a r) = ev y r * hom x z l
  | [] => by simp [homX, hom]
  | a :: l => by simp only [List.map_cons, homX, hom, homX_map y x z r l, ev_rsmul, List.length_map]; ring

def bernX : Pol → Pol
  | [] => []
  | r :: l => padd ((ones l.length).map fun a => rsmul a r) ([] :: bernX l)

theorem length_bernX : ∀ l, (bernX l).length = l.length
  | [] => rfl
  | r :: l => by
      rw [bernX, length_padd _ _ (by simp [length_ones, length_bernX l])]; simp [length_ones]

theorem homX_bernX (y : ℝ) {x z : ℝ} (h : x + z = 1) : ∀ l, homX y x z (bernX l) = ev2 x y l
  | [] => rfl
  | r :: l => by
      rw [bernX, homX_padd _ _ _ _ _ (by simp [length_ones, length_bernX l]), homX_map, hom_ones h, homX,
        homX_bernX y h l, ev2]
      simp [ev]

/-- All Bernstein coefficients are non-negative. -/
def posOK (P : Pol) : Bool := (bernX P).all (rowOK (deg P))

theorem posOK_sound {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (P : Pol)
    (h : posOK P = true) : 0 ≤ ev2 x y P := by
  rw [← homX_bernX y (z := 1 - x) (by ring) P]
  exact homX_nonneg y0 y1 x0 (by linarith) _ h

/-! ### The tree -/

/-- `leaf l`: the polynomials with the numbers in `l` are positive here; `sx`, `sy`: split `X` or `Y`. -/
inductive Tree
  | leaf (l : List ℕ)
  | sx (a b : Tree)
  | sy (a b : Tree)

def check (ok : List ℕ → Bool) : Tree → List Pol → Bool
  | .leaf l, P => ok l && l.all fun i => posOK (P.getD i [])
  | .sx a b, P => let Q := P.map halfX; check ok a Q && check ok b (Q.map shiftX)
  | .sy a b, P => let Q := P.map halfY; check ok a Q && check ok b (Q.map shiftY)

theorem gd (f : Pol → Pol) (hf : f [] = []) (Q : List Pol) (i : ℕ) :
    (Q.map f).getD i [] = f (Q.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Q[i]? <;> simp [hf]

/-- **What a successful run proves**: at every point of the unit square, some admissible list `l` of
polynomials is non-negative. -/
theorem check_sound (ok : List ℕ → Bool) : ∀ (t : Tree) (P : List Pol), check ok t P = true →
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → ∃ l, ok l = true ∧ ∀ i ∈ l, 0 ≤ ev2 x y (P.getD i [])
  | .leaf l, P, h, x, y, x0, x1, y0, y1 => by
      simp only [check, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨l, h.1, fun i hi => posOK_sound x0 x1 y0 y1 _ (h.2 i hi)⟩
  | .sx a b, P, h, x, y, x0, x1, y0, y1 => by
      simp only [check, Bool.and_eq_true] at h
      rcases le_total x (1 / 2) with hx | hx
      · obtain ⟨l, h1, h2⟩ := check_sound ok a _ h.1 (2 * x) y (by linarith) (by linarith) y0 y1
        refine ⟨l, h1, fun i hi => ?_⟩
        have := h2 i hi
        rw [gd halfX rfl] at this
        have e := ev_halfX (2 * x) y (P.getD i [])
        rw [show 2 * x / 2 = x by ring] at e
        exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < 2 ^ (P.getD i []).length by positivity)).1 (by linarith)
      · obtain ⟨l, h1, h2⟩ := check_sound ok b _ h.2 (2 * x - 1) y (by linarith) (by linarith) y0 y1
        refine ⟨l, h1, fun i hi => ?_⟩
        have := h2 i hi
        rw [gd shiftX rfl, gd halfX rfl, ev_shiftX] at this
        have e := ev_halfX (2 * x - 1 + 1) y (P.getD i [])
        rw [show (2 * x - 1 + 1) / 2 = x by ring] at e
        exact (mul_nonneg_iff_of_pos_left (show (0:ℝ) < 2 ^ (P.getD i []).length by positivity)).1 (by linarith)
  | .sy a b, P, h, x, y, x0, x1, y0, y1 => by
      simp only [check, Bool.and_eq_true] at h
      rcases le_total y (1 / 2) with hy | hy
      · obtain ⟨l, h1, h2⟩ := check_sound ok a _ h.1 x (2 * y) x0 x1 (by linarith) (by linarith)
        refine ⟨l, h1, fun i hi => ?_⟩
        have := h2 i hi
        rw [gd halfY rfl, ev_halfY, show 2 * y / 2 = y by ring] at this
        exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this
      · obtain ⟨l, h1, h2⟩ := check_sound ok b _ h.2 x (2 * y - 1) x0 x1 (by linarith) (by linarith)
        refine ⟨l, h1, fun i hi => ?_⟩
        have := h2 i hi
        rw [gd shiftY rfl, gd halfY rfl, ev_shiftY, ev_halfY, show (2 * y - 1 + 1) / 2 = y by ring] at this
        exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this

end TwoWinners
