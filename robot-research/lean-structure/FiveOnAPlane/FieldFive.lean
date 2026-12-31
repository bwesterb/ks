import FiveOnAPlane.ExampleFive

/-! # The algebra of the text and the field `ℚ(√13)` (math-model 053b, section 2 and 3) -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive ThreeOnAPlane CosineField

namespace FiveOnAPlane

/-! ### Section 2 as it is written -/

theorem sqrt13_sq : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
theorem sqrt13_gt : 18 / 5 < Real.sqrt 13 := by
  have := sqrt13_sq; have h0 := Real.sqrt_nonneg 13; nlinarith
theorem sqrt13_lt : Real.sqrt 13 < 361 / 100 := by
  have := sqrt13_sq; have h0 := Real.sqrt_nonneg 13; nlinarith

/-- The cross product in coordinates. -/
def cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
/-- The dot product in coordinates. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- **The displayed coordinates of section 2**: with `3 = (1,0,x)`, `6 = (0,1,y)`, and every further ray the common
perpendicular of the two rays that the text names, the vectors of the text for 8, 12, 5, 13, 9, the normals 17, 18, 19, 20 and
the common perpendicular `v` of 17 and 18 have the right angles that define them. -/
theorem text_coordinates (x y : ℝ) :
    let X := x ^ 2; let Y := y ^ 2; let A := 1 + Y
    let r3 := ![1, 0, x]; let r6 := ![0, 1, y]; let r10 := cross ![1, 0, 0] r6; let r11 := cross r3 r10
    let r8 := ![x, (1 + X) * y, -1]; let r12 := ![A, x * y, x * Y]; let r5 := ![-(x * y), A, 0]
    let r13 := ![x * Y * A, X * y * Y, -(X * Y) - A ^ 2]; let r9 := ![-(y * (X + A)), x, -(x * y * Y)]
    let r14 := cross r9 r13; let r7 := cross r6 r14
    let r17 := ![x, 0, -1]; let r18 := ![-A, -(x * y), 0]; let v := ![-(x * y), A, -(X * y)]
    let r19 := ![x * (A + X * Y - X * Y ^ 2), y * Y * (X * Y + A), -(Y * (X * Y + A))]
    let r20 := ![x * (1 - (X + 1) * Y ^ 2), y * (X + 1) * A, X ^ 2 * Y + X * A ^ 2 + Y * A]
    (dot3 r8 r3 = 0 ∧ dot3 r8 r11 = 0) ∧ (dot3 r12 r10 = 0 ∧ dot3 r12 r11 = 0) ∧
    (dot3 r5 ![0, 0, 1] = 0 ∧ dot3 r5 r12 = 0) ∧ (dot3 r13 r5 = 0 ∧ dot3 r13 r12 = 0) ∧
    (dot3 r9 r8 = 0 ∧ dot3 r9 r13 = 0) ∧ (dot3 r17 ![0, 1, 0] = 0 ∧ dot3 r17 r3 = 0) ∧
    (dot3 r18 ![0, 0, 1] = 0 ∧ dot3 r18 r5 = 0) ∧ (dot3 v r17 = 0 ∧ dot3 v r18 = 0) ∧
    (dot3 r19 r6 = 0 ∧ dot3 r19 r7 = 0) ∧ (dot3 r20 r8 = 0 ∧ dot3 r20 r9 = 0) ∧
    dot3 r19 v = y * (X ^ 2 * Y * (2 * Y - 1) + X * (Y ^ 3 + 2 * Y ^ 2 - 1) + Y * A ^ 2) ∧
    dot3 r20 v = -(y * (X + 1)) * (X ^ 2 * Y + X * A - A ^ 2) := by
  intro X Y A r3 r6 r10 r11 r8 r12 r5 r13 r9 r14 r7 r17 r18 v r19 r20
  simp only [r3, r6, r10, r11, r8, r12, r5, r13, r9, r14, r7, r17, r18, v, r19, r20, A, X, Y, dot3, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

/-- **The two equations of section 2 have one solution**: `Y = 4 - √13`, `X = (2√13 - 4)/3`. -/
theorem text_algebra {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (ha : X ^ 2 * Y * (2 * Y - 1) + X * (Y ^ 3 + 2 * Y ^ 2 - 1) + Y * (1 + Y) ^ 2 = 0)
    (hb : X ^ 2 * Y + X * (1 + Y) - (1 + Y) ^ 2 = 0) :
    (1 / 3 < Y ∧ Y < 1) ∧ Y = 4 - Real.sqrt 13 ∧ X = (2 * Real.sqrt 13 - 4) / 3 := by
  have e : X * Y * (Y - 1) + (3 * Y - 1) * (1 + Y) = 0 := by
    have : (1 + Y) * (X * Y * (Y - 1) + (3 * Y - 1) * (1 + Y)) = 0 := by linear_combination ha - (2 * Y - 1) * hb
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have hXY : 0 < X * Y := mul_pos hX hY
  have y1 : Y < 1 := by
    by_contra h
    push Not at h
    have : 0 ≤ X * Y * (Y - 1) := mul_nonneg hXY.le (by linarith)
    have : 0 < (3 * Y - 1) * (1 + Y) := mul_pos (by linarith) (by linarith)
    linarith
  have y0 : 1 / 3 < Y := by
    by_contra h
    push Not at h
    have : X * Y * (Y - 1) < 0 := mul_neg_of_pos_of_neg hXY (by linarith)
    have : (3 * Y - 1) * (1 + Y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have q : Y ^ 2 - 8 * Y + 3 = 0 := by
    have : ((1 + Y) ^ 2 * Y) * (Y ^ 2 - 8 * Y + 3) = 0 := by
      linear_combination (-(Y * (Y - 1) ^ 2)) * hb + (X * Y * (Y - 1) - (3 * Y - 1) * (1 + Y) + (1 + Y) * (Y - 1)) * e
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have hs := sqrt13_sq
  have h1 := sqrt13_gt
  have hy : Y = 4 - Real.sqrt 13 := by
    have : (Y - (4 - Real.sqrt 13)) * (Y - (4 + Real.sqrt 13)) = 0 := by linear_combination q - hs
    linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
  refine ⟨⟨y0, y1⟩, hy, ?_⟩
  have h2 := sqrt13_lt
  have k : (4 - Real.sqrt 13) * (Real.sqrt 13 - 3) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  apply mul_left_cancel₀ k
  rw [hy] at e
  linear_combination -e + (2 * Real.sqrt 13 / 3 - 3) * hs

/-! ### The field -/

theorem inner_ex13 (i j : ℕ) : ⟪ex13 i, ex13 j⟫_ℝ = (dotT (grZ i) (grZ j)).val := by
  rw [← gr_ex13, ← gr_ex13, gr, gr, frame13_ok.2.inner]
  simp only [dotT, Zt.val_add, Zt.val_mul]
  simp only [Zt.val]; push_cast; ring

theorem theta_eq : theta = (1 + Real.sqrt 13) / 2 := rfl

/-- **The squared cosine of the rays 0 and 3** is `1/(1 + X)` with the `X` of the text. -/
theorem cos13 : cosSq (ex13 0) (ex13 3) = 1 / (1 + (2 * Real.sqrt 13 - 4) / 3) := by
  have h1 := sqrt13_gt
  have hs := sqrt13_sq
  rw [cosSq_eq, inner_ex13, inner_ex13, inner_ex13,
    show dotT (grZ 0) (grZ 3) = ⟨3, 0⟩ by decide, show dotT (grZ 0) (grZ 0) = ⟨3, 0⟩ by decide,
    show dotT (grZ 3) (grZ 3) = ⟨-3, 4⟩ by decide]
  simp only [Zt.val, theta_eq]
  push_cast
  rw [div_eq_div_iff (by apply ne_of_gt; nlinarith) (by apply ne_of_gt; linarith)]
  ring

theorem sqrt13_mem {Y : Type} {y : Y → E} {l : ℕ → Y} (h : IsCopy y 21 ex13 l) : Real.sqrt 13 ∈ cosField y := by
  obtain ⟨-, L, hL⟩ := h
  have e := cosSq_copy L (hL 0 (by omega)) (hL 3 (by omega))
  rw [cos13] at e
  have h := cosSq_mem y (l 0) (l 3)
  rw [e] at h
  have k : ∀ n : ℕ, (n : ℝ) ∈ cosField y := fun n => natCast_mem _ n
  have h1 := sqrt13_gt
  have : Real.sqrt 13 = ((3 : ℕ) * (1 / (1 + (2 * Real.sqrt 13 - 4) / 3))⁻¹ + (1 : ℕ)) / (2 : ℕ) := by
    rw [one_div, inv_inv]; push_cast; ring
  rw [this]
  exact div_mem (add_mem (mul_mem (k 3) (inv_mem h)) (k 1)) (k 2)

/-- **The field of the squared cosines of any copy is `ℚ(√13)`.** -/
theorem field13 {Y : Type} {y : Y → E} {l : ℕ → Y} (h : IsCopy y 21 ex13 l) :
    cosField y = Subfield.closure {Real.sqrt 13} := by
  apply le_antisymm
  · rw [cosField_copy h, Subfield.closure_le]
    rintro _ ⟨i, -, j, -, rfl⟩
    have s : theta ∈ Subfield.closure {Real.sqrt 13} := by
      have s13 : Real.sqrt 13 ∈ Subfield.closure {Real.sqrt 13} := Subfield.subset_closure rfl
      exact div_mem (add_mem (one_mem _) s13) (ofNat_mem _ 2)
    have m : ∀ i j : ℕ, ⟪ex13 i, ex13 j⟫_ℝ ∈ Subfield.closure {Real.sqrt 13} := fun i j => by
      rw [inner_ex13]; exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) s)
    change cosSq _ _ ∈ _
    rw [cosSq_eq]
    exact div_mem (pow_mem (m _ _) 2) (mul_mem (m _ _) (m _ _))
  · rw [Subfield.closure_le, Set.singleton_subset_iff]
    exact sqrt13_mem h

theorem raysFive_copy : ∃ l : ℕ → Fin 21, IsCopy raysFive 21 ex13 l ∧ l '' ({16, 17, 18, 19, 20} : Finset ℕ) =
    {16, 17, 18, 19, 20} := ⟨_, copy_self 21 (by norm_num) ex13, by ext w; simp⟩

theorem raysFive_field : cosField raysFive = Subfield.closure {Real.sqrt 13} := field13 raysFive_copy.choose_spec.1

theorem sqrt13_not_rat : Real.sqrt 13 ∉ ratField := Nat.Prime.irrational_sqrt (p := 13) (by norm_num)

end FiveOnAPlane
