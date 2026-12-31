import EqualPairs.Field

/-!
# Polynomials in three variables, and certificates

READ THIS.  A `P3` is a polynomial in `C` whose coefficients are polynomials in `Y` whose coefficients are polynomials in `X` (constant terms first).  `e3 s p` is its value.
A `Chart` says how all rays of a list follow from five or six of them, which right angles are then left, and what follows from these.  `Line` derives one new equation from known ones: `m K = Σ q_j K_j`, where all
coefficients of `m` are positive.
-/

namespace EqualPairs

abbrev P2 := List (List ℤ)
abbrev P3 := List P2

section
variable {α : Type}

def addG (add : α → α → α) : List α → List α → List α
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => add a b :: addG add l m
def mulG (add mul : α → α → α) (z : α) : List α → List α → List α
  | [], _ => []
  | a :: l, m => addG add (m.map (mul a)) (z :: mulG add mul z l m)
def evG (e : α → ℝ) (t : ℝ) (l : List α) : ℝ := l.foldr (fun a r => e a + t * r) 0

variable {add mul : α → α → α} {z : α} {e : α → ℝ} {t : ℝ}

theorem ev_addG (h : ∀ a b, e (add a b) = e a + e b) : ∀ l m, evG e t (addG add l m) = evG e t l + evG e t m
  | [], m => by simp [addG, evG]
  | a :: l, [] => by simp [addG, evG]
  | a :: l, b :: m => by
    have := ev_addG h l m
    simp only [addG, evG, List.foldr_cons] at this ⊢; rw [this, h]; ring
theorem ev_mapG (h : ∀ a b, e (mul a b) = e a * e b) (a : α) : ∀ m, evG e t (m.map (mul a)) = e a * evG e t m
  | [] => by simp [evG]
  | b :: m => by
    have := ev_mapG h a m
    simp only [evG, List.map_cons, List.foldr_cons] at this ⊢; rw [this, h]; ring
theorem ev_mulG (h : ∀ a b, e (add a b) = e a + e b) (h' : ∀ a b, e (mul a b) = e a * e b) (hz : e z = 0) : ∀ l m, evG e t (mulG add mul z l m) = evG e t l * evG e t m
  | [], m => by simp [mulG, evG]
  | a :: l, m => by
    have := ev_mulG h h' hz l m
    rw [mulG, ev_addG h, ev_mapG h']
    simp only [evG, List.foldr_cons] at this ⊢; rw [this, hz]; ring
theorem ev_zeroG {p : α → Bool} (h : ∀ a, p a = true → e a = 0) : ∀ l : List α, l.all p = true → evG e t l = 0
  | [], _ => rfl
  | a :: l, k => by
    rw [List.all_cons, Bool.and_eq_true] at k
    have := ev_zeroG h l k.2
    simp only [evG, List.foldr_cons] at this ⊢; rw [this, h a k.1]; ring
theorem ev_nonnegG {p : α → Bool} (t0 : 0 ≤ t) (h : ∀ a, p a = true → 0 ≤ e a) : ∀ l : List α, l.all p = true → 0 ≤ evG e t l
  | [], _ => le_rfl
  | a :: l, k => by
    rw [List.all_cons, Bool.and_eq_true] at k
    have := ev_nonnegG t0 h l k.2
    simp only [evG, List.foldr_cons] at this ⊢; exact add_nonneg (h a k.1) (mul_nonneg t0 this)
theorem ev_posG {p q : α → Bool} (t0 : 0 < t) (h : ∀ a, p a = true → 0 ≤ e a) (h' : ∀ a, q a = true → 0 < e a) : ∀ l : List α, l.all p = true → l.any q = true → 0 < evG e t l
  | [], _, k => by simp at k
  | a :: l, k, k' => by
    rw [List.all_cons, Bool.and_eq_true] at k
    rw [List.any_cons, Bool.or_eq_true] at k'
    have n := ev_nonnegG t0.le h l k.2
    rcases k' with k' | k'
    · simp only [evG, List.foldr_cons] at n ⊢; exact add_pos_of_pos_of_nonneg (h' a k') (mul_nonneg t0.le n)
    · have := ev_posG t0 h h' l k.2 k'
      simp only [evG, List.foldr_cons] at this ⊢; exact add_pos_of_nonneg_of_pos (h a k.1) (mul_pos t0 this)
end

/-- Values of `X`, `Y`, `C`. -/
structure Spot where
  X : ℝ
  Y : ℝ
  C : ℝ

noncomputable def e1 (s : Spot) (l : List ℤ) : ℝ := ev s.X l
noncomputable def e2 (s : Spot) : P2 → ℝ := evG (e1 s) s.Y
noncomputable def e3 (s : Spot) : P3 → ℝ := evG (e2 s) s.C

def add2 : P2 → P2 → P2 := addG addL
def mul2 : P2 → P2 → P2 := mulG addL mulL []
def add3 : P3 → P3 → P3 := addG add2
def mul3 : P3 → P3 → P3 := mulG add2 mul2 []

variable (s : Spot)

theorem e3_add (p q : P3) : e3 s (add3 p q) = e3 s p + e3 s q := ev_addG (fun a b => ev_addG (fun a b => ev_addL a b) a b) p q
theorem e3_mul (p q : P3) : e3 s (mul3 p q) = e3 s p * e3 s q :=
  ev_mulG (fun a b => ev_addG (fun a b => ev_addL a b) a b) (fun a b => ev_mulG (fun a b => ev_addL a b) (fun a b => ev_mulL a b) (ev_nil) a b) rfl p q

/-- A constant, and the three variables. -/
def con (k : ℤ) : P3 := [[[k]]]
def pX : P3 := [[[0, 1]]]
def pY : P3 := [[[], [1]]]
def pC : P3 := [[], [[1]]]

@[simp] theorem e3_nil : e3 s [] = 0 := rfl
@[simp] theorem e3_con (k : ℤ) : e3 s (con k) = k := by simp [e3, e2, e1, con, evG]
@[simp] theorem e3_X : e3 s pX = s.X := by simp [e3, e2, e1, pX, evG]
@[simp] theorem e3_Y : e3 s pY = s.Y := by simp [e3, e2, e1, pY, evG]
@[simp] theorem e3_C : e3 s pC = s.C := by simp [e3, e2, e1, pC, evG]

def sub3 (p q : P3) : P3 := add3 p (mul3 (con (-1)) q)
theorem e3_sub (p q : P3) : e3 s (sub3 p q) = e3 s p - e3 s q := by rw [sub3, e3_add, e3_mul, e3_con]; push_cast; ring

/-- The same polynomial. -/
def eq3 (p q : P3) : Bool := (sub3 p q).all fun a => a.all isZero
theorem e3_eq {p q : P3} (h : eq3 p q = true) : e3 s p = e3 s q := by
  rw [← sub_eq_zero, ← e3_sub]
  exact ev_zeroG (fun a ha => ev_zeroG (fun b hb => ev_isZero hb) a ha) _ h

/-- All coefficients nonnegative, some positive, no `C`. -/
def pos3 : P3 → Bool
  | [a] => (a.all fun b => b.all fun k => decide (0 ≤ k)) && a.any fun b => (b.all fun k => decide (0 ≤ k)) && b.any fun k => decide (0 < k)
  | _ => false

theorem ev_eq (X : ℝ) : ∀ l : List ℤ, ev X l = evG (fun k : ℤ => (k : ℝ)) X l
  | [] => by simp [evG]
  | a :: l => by
    have := ev_eq X l
    simp only [evG, List.foldr_cons, ev_cons] at this ⊢; rw [this]

theorem ev_nonneg {X : ℝ} (hX : 0 < X) : ∀ l : List ℤ, (l.all fun k => decide (0 ≤ k)) = true → 0 ≤ ev X l := fun l h => by
  rw [ev_eq]
  exact ev_nonnegG (e := fun k : ℤ => (k : ℝ)) (p := fun k => decide (0 ≤ k)) hX.le (fun k hk => by exact_mod_cast of_decide_eq_true hk) l h

theorem e3_pos (hX : 0 < s.X) (hY : 0 < s.Y) : ∀ {p : P3}, pos3 p = true → 0 < e3 s p
  | [a], h => by
    rw [pos3, Bool.and_eq_true] at h
    have : e3 s [a] = e2 s a := by simp [e3, evG]
    rw [this]
    refine ev_posG hY (fun b hb => ev_nonneg hX b hb) (fun b hb => ?_) a h.1 h.2
    rw [Bool.and_eq_true] at hb
    rw [ev_eq]
    exact ev_posG (e := fun k : ℤ => (k : ℝ)) (p := fun k => decide (0 ≤ k)) (q := fun k => decide (0 < k)) hX (fun k hk => by exact_mod_cast of_decide_eq_true hk) (fun k hk => by exact_mod_cast of_decide_eq_true hk) b hb.1 hb.2
  | [], h => by simp [pos3] at h
  | _ :: _ :: _, h => by simp [pos3] at h

/-! ### Certificates -/

/-- One derived equation `new = 0`: `mult · new = Σ q_j · (equation j)`. -/
structure Line where
  mult : P3
  new : P3
  sum : List (ℕ × P3)

/-- `Σ q_j · (equation j)`. -/
def comb (F : List P3) (c : List (ℕ × P3)) : P3 := c.foldr (fun p r => add3 (mul3 p.2 (F.getD p.1 [])) r) []

/-- All lines are right; returns the list of equations. -/
def run : List P3 → List Line → Option (List P3)
  | F, [] => some F
  | F, l :: L => if pos3 l.mult && eq3 (mul3 l.mult l.new) (comb F l.sum) then run (F ++ [l.new]) L else none

variable {s}

theorem comb_zero {F : List P3} (h : ∀ p ∈ F, e3 s p = 0) : ∀ c, e3 s (comb F c) = 0
  | [] => rfl
  | p :: c => by
    have := comb_zero h c
    have z : e3 s (F.getD p.1 []) = 0 := by
      rw [List.getD_eq_getElem?_getD]
      rcases k : F[p.1]? with _ | q
      · simp
      · exact h q (List.mem_of_getElem? k)
    change e3 s (add3 (mul3 p.2 (F.getD p.1 [])) (comb F c)) = 0
    rw [e3_add, e3_mul, z, this]; ring

theorem run_zero (hX : 0 < s.X) (hY : 0 < s.Y) : ∀ (L : List Line) (F F' : List P3), run F L = some F' → (∀ p ∈ F, e3 s p = 0) → ∀ p ∈ F', e3 s p = 0
  | [], F, F', h, k => by simp only [run, Option.some.injEq] at h; subst h; exact k
  | l :: L, F, F', h, k => by
    rw [run] at h
    split_ifs at h with c
    rw [Bool.and_eq_true] at c
    refine run_zero hX hY L _ F' h fun p hp => ?_
    rcases List.mem_append.1 hp with hp | hp
    · exact k p hp
    · rw [List.mem_singleton] at hp; subst hp
      have e := e3_eq s c.2
      rw [e3_mul, comb_zero k] at e
      exact (mul_eq_zero.1 e).resolve_left (e3_pos s hX hY c.1).ne'

/-- **How a list is solved.** -/
structure Chart where
  /-- rays `i, j, k` (a basis, the axes), `p` at `(1,0,1)`, `q` at `(1,1,0)` in the form `diag (1, Y, X)` -/
  seed : List (Fin 25)
  /-- a sixth ray at `(-X, C, 1)` (at a right angle to `p`: `true`) or `(-Y, 1, C)` (to `q`) -/
  sixth : Option (Fin 25 × Bool)
  rays : List (P3 × P3 × P3)
  /-- `(t, u, v, h)`: ray `t` is the common normal of `u` and `v`; the cross product is `h` times the ray in the table -/
  steps : List (Fin 25 × Fin 25 × Fin 25 × P3)
  /-- the right angles that are used as equations -/
  edges : List (Fin 25 × Fin 25)
  theta : P3
  facts : List Line
  last : List (List (ℕ × P3))

end EqualPairs
