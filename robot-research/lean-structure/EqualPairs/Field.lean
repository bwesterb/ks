import EqualPairs.Statement
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Arithmetic with lists of integers

READ THIS.  `ev_rem`: reduction modulo the equation of `θ` keeps the value; `ev_zero`: a reduced number is zero only if all its coefficients are, if the equation is irreducible.
-/

namespace EqualPairs

open Polynomial

variable {θ : ℝ}

@[simp] theorem ev_nil : ev θ [] = 0 := rfl
@[simp] theorem ev_cons (a : ℤ) (l : List ℤ) : ev θ (a :: l) = a + θ * ev θ l := rfl

def addL : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m
def smL (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)
def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => addL (smL a m) (0 :: mulL l m)

theorem ev_addL : ∀ l m : List ℤ, ev θ (addL l m) = ev θ l + ev θ m
  | [], m => by simp [addL]
  | a :: l, [] => by simp [addL]
  | a :: l, b :: m => by simp only [addL, ev_cons, ev_addL l m]; push_cast; ring
theorem ev_smL (c : ℤ) : ∀ l : List ℤ, ev θ (smL c l) = c * ev θ l
  | [] => by simp [smL]
  | a :: l => by have := ev_smL c l; simp only [smL, List.map_cons, ev_cons] at this ⊢; rw [this]; push_cast; ring
theorem ev_mulL : ∀ l m : List ℤ, ev θ (mulL l m) = ev θ l * ev θ m
  | [], m => by simp [mulL]
  | a :: l, m => by simp only [mulL, ev_addL, ev_smL, ev_cons, ev_mulL l m]; push_cast; ring

theorem ev_append : ∀ l m : List ℤ, ev θ (l ++ m) = ev θ l + θ ^ l.length * ev θ m
  | [], m => by simp
  | a :: l, m => by simp only [List.cons_append, ev_cons, ev_append l m, List.length_cons]; ring

/-- One step of the reduction: the coefficient of `θ^d` is replaced. -/
def step (q : List ℤ) (a : ℤ) (r : List ℤ) : List ℤ :=
  match (a :: r).drop q.length with
  | [c] => addL ((a :: r).take q.length) (smL (-c) q)
  | _ => a :: r

/-- Reduction modulo `q + θ^d`. -/
def rem (q : List ℤ) (l : List ℤ) : List ℤ := l.foldr (step q) []

theorem ev_step {q : List ℤ} (h : ev θ (q ++ [1]) = 0) (a : ℤ) (r : List ℤ) : ev θ (step q a r) = a + θ * ev θ r := by
  unfold step
  split
  · next c hc =>
    have e := ev_append (θ := θ) ((a :: r).take q.length) ((a :: r).drop q.length)
    rw [List.take_append_drop, hc] at e
    have l : ((a :: r).take q.length).length = q.length := by
      have := congrArg List.length hc; rw [List.length_drop, List.length_singleton] at this; rw [List.length_take]; omega
    rw [l] at e
    rw [ev_append] at h
    simp only [ev_cons, ev_nil] at e h
    rw [ev_addL, ev_smL, e]; push_cast at h ⊢; linear_combination -(c : ℝ) * h
  · rfl

theorem ev_rem {q : List ℤ} (h : ev θ (q ++ [1]) = 0) : ∀ l : List ℤ, ev θ (rem q l) = ev θ l
  | [] => rfl
  | a :: l => by
    have := ev_rem h l
    change ev θ (step q a (rem q l)) = _
    rw [ev_step h, this, ev_cons]

/-! ### Zero -/

/-- The polynomial with the given coefficients. -/
noncomputable def poly (l : List ℤ) : ℤ[X] := l.foldr (fun a r => C a + X * r) 0

theorem poly_cons (a : ℤ) (l : List ℤ) : poly (a :: l) = C a + X * poly l := rfl

theorem ev_poly : ∀ l : List ℤ, aeval θ (poly l) = ev θ l
  | [] => by simp [poly]
  | a :: l => by rw [poly_cons, map_add, map_mul, aeval_X, ev_poly l, ev_cons]; simp

theorem poly_deg : ∀ l : List ℤ, (poly l).degree < (l.length : WithBot ℕ) ∨ l = []
  | [] => Or.inr rfl
  | [a] => Or.inl (by rw [poly_cons]; simp only [poly, List.foldr_nil, mul_zero, add_zero]; exact lt_of_le_of_lt degree_C_le (by simp))
  | a :: b :: l => by
    left
    rcases poly_deg (b :: l) with h | h
    · rw [poly_cons]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_le_of_lt degree_C_le (by rw [List.length_cons, List.length_cons]; exact_mod_cast Nat.succ_pos _)) ?_)
      rw [mul_comm, degree_mul_X, List.length_cons]
      push_cast
      exact WithBot.add_lt_add_right (by simp) h
    · cases h

theorem poly_zero : ∀ l : List ℤ, poly l = 0 → ∀ a ∈ l, a = 0
  | [], _ => by simp
  | a :: l, h => by
    rw [poly_cons] at h
    have h0 := congrArg (fun p => coeff p 0) h
    simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero, coeff_zero] at h0
    have h1 : poly l = 0 := by
      rw [h0, C_0, zero_add] at h; exact (mul_eq_zero.1 h).resolve_left X_ne_zero
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [h0, poly_zero l h1 b hb]

/-- **A reduced number is zero only if its coefficients are.** -/
theorem ev_zero {q : List ℤ} (h : ev θ (q ++ [1]) = 0) (m : (poly (q ++ [1])).Monic) (dq : (poly (q ++ [1])).natDegree = q.length) (irr : Irreducible (poly (q ++ [1]))) {l : List ℤ} (hl : l.length ≤ q.length) (e : ev θ l = 0) : ∀ a ∈ l, a = 0 := by
  have irrQ : Irreducible ((poly (q ++ [1])).map (algebraMap ℤ ℚ)) := (m.irreducible_iff_irreducible_map_fraction_map).1 irr
  have mQ := m.map (algebraMap ℤ ℚ)
  have rt : aeval θ ((poly (q ++ [1])).map (algebraMap ℤ ℚ)) = 0 := by rw [aeval_map_algebraMap, ev_poly, h]
  have mp := minpoly.eq_of_irreducible_of_monic irrQ rt mQ
  refine poly_zero l (by_contra fun n => ?_)
  have n' : (poly l).map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 n
  have k := minpoly.degree_le_of_ne_zero ℚ θ n' (by rw [aeval_map_algebraMap, ev_poly, e])
  rw [← mp, m.degree_map, degree_eq_natDegree m.ne_zero, dq] at k
  rcases poly_deg l with d | d
  · have := lt_of_le_of_lt k (lt_of_le_of_lt degree_map_le d)
    have := Nat.cast_lt.1 this
    omega
  · subst d; exact n rfl

/-- All coefficients zero. -/
def isZero (l : List ℤ) : Bool := l.all (· == 0)

theorem ev_isZero : ∀ {l : List ℤ}, isZero l = true → ev θ l = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [ev_cons, ev_isZero (l := l) h.2, h.1]; simp

/-- The equation of `θ` is irreducible. -/
structure Irr (q : List ℤ) : Prop where
  monic : (poly (q ++ [1])).Monic
  degree : (poly (q ++ [1])).natDegree = q.length
  irr : Irreducible (poly (q ++ [1]))

theorem irr_of (p : ℕ) [Fact p.Prime] {q : List ℤ} (hm : (poly (q ++ [1])).Monic) (hd : (poly (q ++ [1])).natDegree = q.length) (h : Irreducible ((poly (q ++ [1])).map (Int.castRingHom (ZMod p)))) : Irr q :=
  ⟨hm, hd, hm.irreducible_of_irreducible_map _ _ h⟩

theorem zero_iff {q l : List ℤ} (I : Irr q) (h : ev θ (q ++ [1]) = 0) (hl : (rem q l).length ≤ q.length) : ev θ l = 0 ↔ isZero (rem q l) = true := by
  rw [← ev_rem h l]
  exact ⟨fun e => List.all_eq_true.2 fun a ha => beq_iff_eq.2 (ev_zero h I.monic I.degree I.irr hl e a ha), ev_isZero⟩

theorem eval_poly (p : ℕ) (r : ZMod p) : ∀ l : List ℤ, eval₂ (Int.castRingHom (ZMod p)) r (poly l) = l.foldr (fun (a : ℤ) s => (a : ZMod p) + r * s) 0
  | [] => by simp [poly]
  | a :: l => by rw [poly_cons, List.foldr_cons, ← eval_poly p r l, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]; rfl

/-- Degree at most three: no root modulo `p`. -/
theorem irr_small (p : ℕ) [Fact p.Prime] {q : List ℤ} (hm : (poly (q ++ [1])).Monic) (hd : (poly (q ++ [1])).natDegree = q.length) (h2 : 2 ≤ q.length) (h3 : q.length ≤ 3)
    (h : ∀ r : ZMod p, (q ++ [1]).foldr (fun (a : ℤ) s => (a : ZMod p) + r * s) 0 ≠ 0) : Irr q := by
  have ed : ((poly (q ++ [1])).map (Int.castRingHom (ZMod p))).natDegree = q.length := by rw [hm.natDegree_map, hd]
  refine irr_of p hm hd ((Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [ed]; exact h2) (by rw [ed]; exact h3)).2 (Multiset.eq_zero_of_forall_notMem fun r hr => h r ?_))
  have := (Polynomial.mem_roots'.1 hr).2
  rw [Polynomial.IsRoot, eval_map] at this
  rw [← eval_poly]; exact this

end EqualPairs
