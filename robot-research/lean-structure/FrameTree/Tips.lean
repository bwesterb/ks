import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The tree of a valuation: points and ends

`K` is a field with a real valued valuation `v` (the value at zero plays no role).  An *end* is a primitive vector of `K²`, a *point* is an end with a height `s ≥ 0`:
the point at height `s` on the way from the root to the end.
-/

namespace FrameTree

/-- A valuation with real values, on the nonzero elements. -/
structure IsVal {K : Type*} [Field K] (v : K → ℝ) : Prop where
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  add : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (v x) (v y) ≤ v (x + y)

section
variable {K : Type*} [Field K] {v : K → ℝ}

/-- The value of `x` is at least `k` (true for `x = 0`). -/
def Ge (v : K → ℝ) (k : ℝ) (x : K) : Prop := x = 0 ∨ k ≤ v x

theorem IsVal.one (hv : IsVal v) : v 1 = 0 := by have := hv.mul 1 1 one_ne_zero one_ne_zero; rw [mul_one] at this; linarith
theorem IsVal.neg_one (hv : IsVal v) : v (-1) = 0 := by
  have := hv.mul (-1) (-1) (by simp) (by simp); rw [neg_mul_neg, mul_one, hv.one] at this; linarith
theorem IsVal.neg (hv : IsVal v) (x : K) : v (-x) = v x := by
  by_cases h : x = 0
  · rw [h, neg_zero]
  · rw [show -x = -1 * x by ring, hv.mul _ _ (by simp) h, hv.neg_one, zero_add]
theorem IsVal.inv (hv : IsVal v) {x : K} (h : x ≠ 0) : v x⁻¹ = -v x := by
  have := hv.mul x x⁻¹ h (inv_ne_zero h); rw [mul_inv_cancel₀ h, hv.one] at this; linarith
theorem IsVal.div (hv : IsVal v) {x y : K} (h : x ≠ 0) (k : y ≠ 0) : v (x / y) = v x - v y := by
  rw [div_eq_mul_inv, hv.mul _ _ h (inv_ne_zero k), hv.inv k]; ring
theorem IsVal.sq (hv : IsVal v) {x : K} (h : x ≠ 0) : v (x ^ 2) = 2 * v x := by rw [pow_two, hv.mul _ _ h h]; ring

theorem Ge.mono {k l : ℝ} {x : K} (h : Ge v k x) (le : l ≤ k) : Ge v l x := h.imp id le.trans
theorem ge_iff {k : ℝ} {x : K} (h : x ≠ 0) : Ge v k x ↔ k ≤ v x := or_iff_right h
theorem ge_self (x : K) : Ge v (v x) x := Or.inr le_rfl
theorem Ge.mul (hv : IsVal v) {k l : ℝ} {x y : K} (h : Ge v k x) (h' : Ge v l y) : Ge v (k + l) (x * y) := by
  by_cases a : x = 0
  · left; rw [a, zero_mul]
  by_cases b : y = 0
  · left; rw [b, mul_zero]
  right; rw [hv.mul _ _ a b]; exact add_le_add ((ge_iff a).1 h) ((ge_iff b).1 h')
theorem Ge.add (hv : IsVal v) {k : ℝ} {x y : K} (h : Ge v k x) (h' : Ge v k y) : Ge v k (x + y) := by
  by_cases a : x = 0
  · rwa [a, zero_add]
  by_cases b : y = 0
  · rwa [b, add_zero]
  by_cases c : x + y = 0
  · exact Or.inl c
  exact Or.inr ((le_min ((ge_iff a).1 h) ((ge_iff b).1 h')).trans (hv.add _ _ a b c))
theorem Ge.neg (hv : IsVal v) {k : ℝ} {x : K} (h : Ge v k x) : Ge v k (-x) := by rw [show -x = -1 * x by ring]; simpa using Ge.mul hv (Or.inr hv.neg_one.ge) h
theorem Ge.sub (hv : IsVal v) {k : ℝ} {x y : K} (h : Ge v k x) (h' : Ge v k y) : Ge v k (x - y) := by rw [sub_eq_add_neg]; exact h.add hv (h'.neg hv)

/-- If the values differ, the sum has the smaller one. -/
theorem IsVal.add_eq (hv : IsVal v) {x y : K} (hx : x ≠ 0) (lt : y = 0 ∨ v x < v y) : x + y ≠ 0 ∧ v (x + y) = v x := by
  by_cases y0 : y = 0
  · rw [y0, add_zero]; exact ⟨hx, rfl⟩
  have lt := lt.resolve_left y0
  have n : x + y ≠ 0 := fun h => by rw [show y = -x by linear_combination h, hv.neg] at lt; exact lt_irrefl _ lt
  refine ⟨n, le_antisymm ?_ ?_⟩
  · by_contra c
    have c := not_le.1 c
    have := hv.add (x + y) (-y) n (neg_ne_zero.2 y0) (by rwa [add_neg_cancel_right])
    rw [add_neg_cancel_right, hv.neg] at this
    exact absurd this (not_le.2 (lt_min c lt))
  · have := hv.add _ _ hx y0 n; rwa [min_eq_left lt.le] at this

/-- The determinant of two vectors. -/
def det (a b : Fin 2 → K) : K := a 0 * b 1 - a 1 * b 0

/-- Coordinates in the valuation ring, one of them a unit. -/
def Prim (v : K → ℝ) (a : Fin 2 → K) : Prop := (∀ i, Ge v 0 (a i)) ∧ ∃ i, a i ≠ 0 ∧ v (a i) = 0

/-- Every nonzero vector is a multiple of a primitive one. -/
theorem exists_prim (hv : IsVal v) {a : Fin 2 → K} (h : a ≠ 0) : ∃ l : K, l ≠ 0 ∧ Prim v fun i => l * a i := by
  have key : ∀ i j : Fin 2, (∀ k, k = i ∨ k = j) → a i ≠ 0 → (a j = 0 ∨ v (a i) ≤ v (a j)) → ∃ l : K, l ≠ 0 ∧ Prim v fun i => l * a i := by
    intro i j cov i0 le
    have u : v ((a i)⁻¹ * a i) = 0 := by rw [inv_mul_cancel₀ i0, hv.one]
    refine ⟨(a i)⁻¹, inv_ne_zero i0, fun k => ?_, i, mul_ne_zero (inv_ne_zero i0) i0, u⟩
    rcases cov k with rfl | rfl
    · exact Or.inr u.ge
    · rcases le with z | z
      · left; change (a i)⁻¹ * a k = 0; rw [z, mul_zero]
      · have := Ge.mul hv (ge_self (v := v) (a i)⁻¹) (ge_self (a k))
        exact this.mono (by rw [hv.inv i0]; linarith)
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := fun h1 => h (by ext i; fin_cases i; exacts [h0, h1])
    exact key 1 0 (by decide) h1 (Or.inl h0)
  by_cases h1 : a 1 = 0
  · exact key 0 1 (by decide) h0 (Or.inl h1)
  rcases le_total (v (a 0)) (v (a 1)) with le | le
  · exact key 0 1 (by decide) h0 (Or.inr le)
  · exact key 1 0 (by decide) h1 (Or.inr le)

/-- **The one algebraic fact**: agreement up to height `k` is transitive. -/
theorem det_trans (hv : IsVal v) {k : ℝ} {a b c : Fin 2 → K} (ha : Prim v a) (hb : Prim v b) (hc : Prim v c) (h : Ge v k (det a b)) (h' : Ge v k (det b c)) : Ge v k (det a c) := by
  obtain ⟨i, i0, iv⟩ := hb.2
  have e : b i * det a c = c i * det a b + a i * det b c := by fin_cases i <;> simp [det] <;> ring
  have g : Ge v k (b i * det a c) := by
    rw [e]
    exact Ge.add hv (((hc.1 i).mul hv h).mono (by linarith)) (((ha.1 i).mul hv h').mono (by linarith))
  rcases g with z | g
  · exact Or.inl ((mul_eq_zero.1 z).resolve_left i0)
  · by_cases z : det a c = 0
    · exact Or.inl z
    · rw [hv.mul _ _ i0 z, iv, zero_add] at g; exact Or.inr g

theorem det_comm (a b : Fin 2 → K) : det b a = -det a b := by simp [det]; ring
theorem det_self (a : Fin 2 → K) : det a a = 0 := by simp [det]; ring
theorem det_ge (hv : IsVal v) {a b : Fin 2 → K} (ha : Prim v a) (hb : Prim v b) : Ge v 0 (det a b) :=
  (((ha.1 0).mul hv (hb.1 1)).sub hv ((ha.1 1).mul hv (hb.1 0))).mono (by norm_num)
end

/-- The ends of the tree. -/
def End {K : Type*} [Field K] (v : K → ℝ) := {a : Fin 2 → K // Prim v a}

/-- **The points of the tree.** -/
structure Pt {K : Type*} [Field K] (v : K → ℝ) where
  c : End v
  s : ℝ
  s0 : 0 ≤ s

variable {K : Type*} [Field K] {v : K → ℝ}

/-- The common height of two ends (on different lines). -/
def ht (a b : End v) : ℝ := v (det a.1 b.1)
open Classical in
/-- The height up to which the way to `p` follows the way to the end `a`. -/
noncomputable def toEnd (p : Pt v) (a : End v) : ℝ := if det p.c.1 a.1 = 0 then p.s else min p.s (v (det p.c.1 a.1))
open Classical in
/-- The common height of two points. -/
noncomputable def meet (p q : Pt v) : ℝ := if det p.c.1 q.c.1 = 0 then min p.s q.s else min (min p.s q.s) (v (det p.c.1 q.c.1))
/-- **The distance.** -/
noncomputable def d (p q : Pt v) : ℝ := p.s + q.s - 2 * meet p q

theorem le_toEnd {k : ℝ} {p : Pt v} {a : End v} : k ≤ toEnd p a ↔ k ≤ p.s ∧ Ge v k (det p.c.1 a.1) := by
  unfold toEnd; split_ifs with h
  · exact ⟨fun k => ⟨k, Or.inl h⟩, fun k => k.1⟩
  · rw [le_min_iff, ge_iff h]
theorem le_meet {k : ℝ} {p q : Pt v} : k ≤ meet p q ↔ (k ≤ p.s ∧ k ≤ q.s) ∧ Ge v k (det p.c.1 q.c.1) := by
  unfold meet; split_ifs with h
  · rw [le_min_iff]; exact ⟨fun k => ⟨k, Or.inl h⟩, fun k => k.1⟩
  · rw [le_min_iff, le_min_iff, ge_iff h]
theorem le_ht {k : ℝ} {a b : End v} (h : det a.1 b.1 ≠ 0) : k ≤ ht a b ↔ Ge v k (det a.1 b.1) := (ge_iff h).symm

theorem ge_comm (hv : IsVal v) {k : ℝ} {a b : Fin 2 → K} : Ge v k (det a b) ↔ Ge v k (det b a) :=
  ⟨fun h => by rw [det_comm]; exact h.neg hv, fun h => by rw [det_comm]; exact h.neg hv⟩

section
variable (hv : IsVal v)
include hv

theorem meet_comm (p q : Pt v) : meet p q = meet q p := by
  refine le_antisymm ?_ ?_ <;> rw [le_meet] <;> have h := le_meet.1 (le_refl (meet p q)) <;> have h' := le_meet.1 (le_refl (meet q p))
  · exact ⟨h.1.symm, (ge_comm hv).1 h.2⟩
  · exact ⟨h'.1.symm, (ge_comm hv).1 h'.2⟩
theorem ht_comm (a b : End v) : ht a b = ht b a := by unfold ht; rw [det_comm, hv.neg]
omit hv in
theorem meet_self (p : Pt v) : meet p p = p.s := by unfold meet; rw [ite_eq_left (det_self _), min_self]
theorem meet_nonneg (p q : Pt v) : 0 ≤ meet p q := le_meet.2 ⟨⟨p.s0, q.s0⟩, det_ge hv p.c.2 q.c.2⟩
omit hv in
theorem meet_le (p q : Pt v) : meet p q ≤ p.s ∧ meet p q ≤ q.s := (le_meet.1 le_rfl).1
omit hv in
theorem toEnd_le (p : Pt v) (a : End v) : toEnd p a ≤ p.s := (le_toEnd.1 le_rfl).1

/-! The ultrametric inequality, for all kinds of triples. -/

theorem um_ppp (p q r : Pt v) : min (meet p q) (meet q r) ≤ meet p r := by
  have h := le_meet.1 (min_le_left (meet p q) (meet q r)); have h' := le_meet.1 (min_le_right (meet p q) (meet q r))
  exact le_meet.2 ⟨⟨h.1.1, h'.1.2⟩, det_trans hv p.c.2 q.c.2 r.c.2 h.2 h'.2⟩
theorem um_ppe (p q : Pt v) (a : End v) : min (toEnd p a) (toEnd q a) ≤ meet p q := by
  have h := le_toEnd.1 (min_le_left (toEnd p a) (toEnd q a)); have h' := le_toEnd.1 (min_le_right (toEnd p a) (toEnd q a))
  exact le_meet.2 ⟨⟨h.1, h'.1⟩, det_trans hv p.c.2 a.2 q.c.2 h.2 ((ge_comm hv).1 h'.2)⟩
theorem um_pep (p q : Pt v) (a : End v) : min (meet p q) (toEnd q a) ≤ toEnd p a := by
  have h := le_meet.1 (min_le_left (meet p q) (toEnd q a)); have h' := le_toEnd.1 (min_le_right (meet p q) (toEnd q a))
  exact le_toEnd.2 ⟨h.1.1, det_trans hv p.c.2 q.c.2 a.2 h.2 h'.2⟩
theorem um_pee (p : Pt v) {a b : End v} (h : det a.1 b.1 ≠ 0) : min (toEnd p b) (ht b a) ≤ toEnd p a := by
  have k := le_toEnd.1 (min_le_left (toEnd p b) (ht b a))
  have h' := (le_ht (by rw [det_comm]; exact neg_ne_zero.2 h)).1 (min_le_right (toEnd p b) (ht b a))
  exact le_toEnd.2 ⟨k.1, det_trans hv p.c.2 b.2 a.2 k.2 h'⟩
theorem um_epe (p : Pt v) {a b : End v} (h : det a.1 b.1 ≠ 0) : min (toEnd p a) (toEnd p b) ≤ ht a b := by
  have k := le_toEnd.1 (min_le_left (toEnd p a) (toEnd p b)); have h' := le_toEnd.1 (min_le_right (toEnd p a) (toEnd p b))
  exact (le_ht h).2 (det_trans hv a.2 p.c.2 b.2 ((ge_comm hv).1 k.2) h'.2)
theorem um_eee {a b c : End v} (h : det a.1 b.1 ≠ 0) (h' : det b.1 c.1 ≠ 0) (k : det a.1 c.1 ≠ 0) : min (ht a b) (ht b c) ≤ ht a c :=
  (le_ht k).2 (det_trans hv a.2 b.2 c.2 ((le_ht h).1 (min_le_left _ _)) ((le_ht h').1 (min_le_right _ _)))
end

/-- From the twelve inequalities of four tips to the four-point inequality. -/
theorem four {m12 m13 m14 m23 m24 m34 : ℝ} (a1 : min m12 m23 ≤ m13) (a2 : min m13 m23 ≤ m12) (a3 : min m12 m13 ≤ m23) (b1 : min m12 m24 ≤ m14) (b2 : min m14 m24 ≤ m12) (b3 : min m12 m14 ≤ m24)
    (c1 : min m13 m34 ≤ m14) (c2 : min m14 m34 ≤ m13) (c3 : min m13 m14 ≤ m34) (d1 : min m23 m34 ≤ m24) (d2 : min m24 m34 ≤ m23) (d3 : min m23 m24 ≤ m34) :
    min (m13 + m24) (m14 + m23) ≤ m12 + m34 ∧ min (m12 + m34) (m14 + m23) ≤ m13 + m24 ∧ min (m12 + m34) (m13 + m24) ≤ m14 + m23 := by
  simp only [min_le_iff] at *
  refine ⟨?_, ?_, ?_⟩ <;> grind

end FrameTree
