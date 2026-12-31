import FiveMoreRays.Facts
import FiveOnAPlane.Main

/-! # The vectors of the four systems in the coordinates of the tables -/

open scoped InnerProductSpace
open TriangleRules BowTies ThreeOnAPlane

namespace FiveMoreRays.Machine

lemma val_eq {q : ℤ} (h : 0 ≤ q) (x : ℤ√q) : Zsqrtd.toReal h x = x.re + x.im * √(q : ℝ) := by
  simp [Zsqrtd.toReal, Zsqrtd.lift]

lemma nonsq2 : ∀ n : ℤ, (2 : ℤ) ≠ n * n := fun n hn => by
  have h1 : n < 2 := by nlinarith
  have h2 : -2 < n := by nlinarith
  interval_cases n <;> omega
lemma nonsq5 : ∀ n : ℤ, (5 : ℤ) ≠ n * n := fun n hn => by
  have h1 : n < 3 := by nlinarith
  have h2 : -3 < n := by nlinarith
  interval_cases n <;> omega
lemma nonsq13 : ∀ n : ℤ, (13 : ℤ) ≠ n * n := fun n hn => by
  have h1 : n < 4 := by nlinarith
  have h2 : -4 < n := by nlinarith
  interval_cases n <;> omega

/-- What the four theorems need about the vectors `X`. -/
def Same (d : Data) (h : 0 ≤ d.q) (n : ℕ) (X : ℕ → E) : Prop :=
  ∀ i < n, ∃ c : ℝ, c ≠ 0 ∧ X i = c • axes (fun k => Zsqrtd.toReal h (d.ax k)) fun k => Zsqrtd.toReal h (d.c i k)

/-! ### The forms are positive -/

lemma qA : ((daA.q : ℤ) : ℝ) = 2 := by norm_num [daA]
lemma posA (h : 0 ≤ daA.q) : ∀ k, 0 < Zsqrtd.toReal h (daA.ax k) := by
  have := FifteenActive.sqrt2_gt
  intro k; rw [val_eq, qA]; fin_cases k <;> simp [daA, axA]; linarith
lemma qB : ((daB.q : ℤ) : ℝ) = 2 := by norm_num [daB]
lemma posB (h : 0 ≤ daB.q) : ∀ k, 0 < Zsqrtd.toReal h (daB.ax k) := by
  intro k; rw [val_eq, qB]; fin_cases k <;> simp [daB, axB]
lemma qC : ((daC.q : ℤ) : ℝ) = 5 := by norm_num [daC]
lemma posC (h : 0 ≤ daC.q) : ∀ k, 0 < Zsqrtd.toReal h (daC.ax k) := by
  have := ThreeOnAPlane.sqrt5_gt
  intro k; rw [val_eq, qC]; fin_cases k <;> simp [daC, axC] <;> linarith
lemma qD : ((daD.q : ℤ) : ℝ) = 13 := by norm_num [daD]
lemma posD (h : 0 ≤ daD.q) : ∀ k, 0 < Zsqrtd.toReal h (daD.ax k) := by
  have := FiveOnAPlane.sqrt13_gt
  intro k; rw [val_eq, qD]; fin_cases k <;> simp [daD, axD] <;> linarith

/-! ### The coordinates -/

theorem sameA (h : 0 ≤ daA.q) : Same daA h 20 FifteenActive.ex := by
  have key : ∀ i < 20, ((FifteenActive.exZ i 0).b = 0 ∧ (FifteenActive.exZ i 0).d = 0 ∧ (FifteenActive.exZ i 1).a = 0 ∧ (FifteenActive.exZ i 1).c = 0 ∧
        (FifteenActive.exZ i 2).b = 0 ∧ (FifteenActive.exZ i 2).d = 0 ∧
        daA.c i 0 = ⟨(FifteenActive.exZ i 0).a - (FifteenActive.exZ i 0).c, (FifteenActive.exZ i 0).c⟩ ∧
        daA.c i 1 = ⟨(FifteenActive.exZ i 1).b - (FifteenActive.exZ i 1).d, (FifteenActive.exZ i 1).d⟩ ∧
        daA.c i 2 = ⟨(FifteenActive.exZ i 2).a - (FifteenActive.exZ i 2).c, (FifteenActive.exZ i 2).c⟩) ∨
      ((FifteenActive.exZ i 0).a = 0 ∧ (FifteenActive.exZ i 0).c = 0 ∧ (FifteenActive.exZ i 1).b = 0 ∧ (FifteenActive.exZ i 1).d = 0 ∧
        (FifteenActive.exZ i 2).a = 0 ∧ (FifteenActive.exZ i 2).c = 0 ∧
        daA.c i 0 = ⟨3 * (FifteenActive.exZ i 0).d - (FifteenActive.exZ i 0).b, (FifteenActive.exZ i 0).b - 2 * (FifteenActive.exZ i 0).d⟩ ∧
        daA.c i 1 = ⟨(FifteenActive.exZ i 1).a - (FifteenActive.exZ i 1).c, (FifteenActive.exZ i 1).c⟩ ∧
        daA.c i 2 = ⟨3 * (FifteenActive.exZ i 2).d - (FifteenActive.exZ i 2).b, (FifteenActive.exZ i 2).b - 2 * (FifteenActive.exZ i 2).d⟩) := by
    decide +kernel
  have r2 := FifteenActive.root_sq
  have r0 := FifteenActive.root_pos
  have s2 : √(2 : ℝ) = FifteenActive.root ^ 2 + 1 := by rw [r2]; ring
  have s2' : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r4 := FifteenActive.root_four
  have a0 : √(Zsqrtd.toReal h (daA.ax 0)) = 1 := by rw [val_eq, qA]; simp [daA, axA]
  have a1 : √(Zsqrtd.toReal h (daA.ax 1)) = FifteenActive.root := by
    rw [val_eq, qA, FifteenActive.root]; congr 1; simp [daA, axA]; ring
  have a2 : √(Zsqrtd.toReal h (daA.ax 2)) = 1 := by rw [val_eq, qA]; simp [daA, axA]
  intro i hi
  rcases key i hi with ⟨b0, d0, a1', c1, b2, d2, e0, e1, e2⟩ | ⟨a0', c0, b1, d1, a2', c2, e0, e1, e2⟩
  · have v0 : Zsqrtd.toReal h (daA.c i 0) = (FifteenActive.exZ i 0).val := by
      rw [e0, val_eq, qA, s2]; simp only [FifteenActive.Z4.val, b0, d0]; push_cast; ring
    have v1 : Zsqrtd.toReal h (daA.c i 1) * FifteenActive.root = (FifteenActive.exZ i 1).val := by
      rw [e1, val_eq, qA, s2]; simp only [FifteenActive.Z4.val, a1', c1]; push_cast; ring
    have v2 : Zsqrtd.toReal h (daA.c i 2) = (FifteenActive.exZ i 2).val := by
      rw [e2, val_eq, qA, s2]; simp only [FifteenActive.Z4.val, b2, d2]; push_cast; ring
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    ext k
    fin_cases k <;> simp [-Zsqrtd.toReal_apply, FifteenActive.ex, axes, a0, a1, a2, v0, v1, v2]
  · have v0 : Zsqrtd.toReal h (daA.c i 0) = FifteenActive.root * (FifteenActive.exZ i 0).val := by
      rw [e0, val_eq, qA, s2]; simp only [FifteenActive.Z4.val, a0', c0]; push_cast
      linear_combination (-(FifteenActive.exZ i 0).d : ℝ) * r4
    have v1 : Zsqrtd.toReal h (daA.c i 1) = (FifteenActive.exZ i 1).val := by
      rw [e1, val_eq, qA, s2]; simp only [FifteenActive.Z4.val, b1, d1]; push_cast; ring
    have v2 : Zsqrtd.toReal h (daA.c i 2) = FifteenActive.root * (FifteenActive.exZ i 2).val := by
      rw [e2, val_eq, qA, s2]; simp only [FifteenActive.Z4.val, a2', c2]; push_cast
      linear_combination (-(FifteenActive.exZ i 2).d : ℝ) * r4
    refine ⟨FifteenActive.root⁻¹, inv_ne_zero r0.ne', ?_⟩
    rw [eq_inv_smul_iff₀ r0.ne']
    ext k
    fin_cases k <;> simp [-Zsqrtd.toReal_apply, FifteenActive.ex, axes, a0, a1, a2, v0, v1, v2, mul_comm]

theorem sameB (h : 0 ≤ daB.q) : Same daB h 20 TwoZeros.vec20 := by
  have key : ∀ i < 20, ∀ k, daB.c i k = ⟨(TwoZeros.coords i k).a, (TwoZeros.coords i k).b⟩ := by decide +kernel
  have a : ∀ k, √(Zsqrtd.toReal h (daB.ax k)) = 1 := by intro k; rw [val_eq, qB]; fin_cases k <;> simp [daB, axB]
  intro i hi
  have v : ∀ k, Zsqrtd.toReal h (daB.c i k) = (TwoZeros.coords i k).val := by
    intro k; rw [key i hi, val_eq, qB]; rfl
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  ext k
  fin_cases k <;> simp [-Zsqrtd.toReal_apply, TwoZeros.vec20, axes, a, v]


theorem sameC (h : 0 ≤ daC.q) : Same daC h 20 exB := by
  have key : ∀ i < 20, ∀ k, daC.c i k = ⟨(coordsB i k).a, (coordsB i k).b⟩ := by decide +kernel
  have a0 : √(Zsqrtd.toReal h (daC.ax 0)) = axis0 := by rw [val_eq, qC, axis0]; congr 1; simp [daC, axC]
  have a1 : √(Zsqrtd.toReal h (daC.ax 1)) = axis1 := by rw [val_eq, qC, axis1]; congr 1; simp [daC, axC]; ring
  have a2 : √(Zsqrtd.toReal h (daC.ax 2)) = 1 := by rw [val_eq, qC]; simp [daC, axC]
  intro i hi
  have v : ∀ k, Zsqrtd.toReal h (daC.c i k) = (coordsB i k).val := by
    intro k; rw [key i hi, val_eq, qC]; rfl
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  ext k
  fin_cases k <;> simp [-Zsqrtd.toReal_apply, exB, axes, a0, a1, a2, v]


theorem sameD (h : 0 ≤ daD.q) : Same daD h 21 FiveOnAPlane.ex13 := by
  have key : ∀ i < 21, ∀ k, daD.c i k = ⟨2 * (SeventeenActive.grZ i k).a + (SeventeenActive.grZ i k).b, (SeventeenActive.grZ i k).b⟩ := by
    decide +kernel
  have a0 : √(Zsqrtd.toReal h (daD.ax 0)) = √3 := by rw [val_eq, qD]; congr 1; simp [daD, axD]
  have a1 : √(Zsqrtd.toReal h (daD.ax 1)) = √(6 * SeventeenActive.theta) := by
    rw [val_eq, qD]; congr 1; simp [daD, axD, SeventeenActive.theta]; ring
  have a2 : √(Zsqrtd.toReal h (daD.ax 2)) = √(4 * SeventeenActive.theta - 6) := by
    rw [val_eq, qD]; congr 1; simp [daD, axD, SeventeenActive.theta]; ring
  intro i hi
  have v : ∀ k, Zsqrtd.toReal h (daD.c i k) = 2 * (SeventeenActive.grZ i k).val := by
    intro k; rw [key i hi, val_eq, qD]; simp only [SeventeenActive.Zt.val, SeventeenActive.theta]; push_cast; ring
  refine ⟨1 / 2, by norm_num, ?_⟩
  ext k
  fin_cases k <;> simp [-Zsqrtd.toReal_apply, FiveOnAPlane.ex13, axes, a0, a1, a2, v] <;> ring

end FiveMoreRays.Machine
