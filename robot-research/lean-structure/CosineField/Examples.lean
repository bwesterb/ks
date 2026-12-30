import CosineField.Main
import Exchange.Examples

/-!
# Controls

* `ck_sharp`: the 31 rays of Conway and Kochen are a Kochen-Specker system with `F = ℚ`, and the
  degree of `K(B)` over `F` is 1, 2 and 4 in three of its bases: all values of `degree` occur, in
  one system.
* `uncolourable_needed`: five rays with a colouring for which (1) and (3) are false.
-/

open scoped InnerProductSpace
open TriangleRules Exchange.Examples

namespace CosineField.Examples

/-- The rational numbers as a subfield of the real numbers. -/
noncomputable def Q : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange

theorem mem_Q {r : ℝ} : r ∈ Q ↔ ∃ q : ℚ, (q : ℝ) = r := Iff.rfl

theorem Q_le (F : Subfield ℝ) : Q ≤ F := by
  rintro r ⟨q, rfl⟩; exact SubfieldClass.ratCast_mem F q

theorem not_mem_Q {r : ℝ} (h : Irrational r) : r ∉ Q := h

/-! ### The 31 rays of Conway and Kochen -/

theorem ck_field : cosField ck = Q := by
  apply le_antisymm _ (Q_le _)
  refine Subfield.closure_le.2 ?_
  rintro r ⟨v, w, rfl⟩
  refine ⟨(dot (z v) (z w) : ℚ) ^ 2 / (dot (z v) (z v) * dot (z w) (z w)), ?_⟩
  unfold cosSq ck
  rw [norm_vec, norm_vec, inner_vec]; simp

/-- (1,0,0), (0,1,0), (0,0,1). -/
def b1 : Fin 3 → Fin 31 := ![15, 3, 0]
/-- (0,0,1), (1,1,0), (1,-1,0). -/
def b2 : Fin 3 → Fin 31 := ![0, 20, 10]
/-- (0,1,-1), (1,1,1), (2,-1,-1). -/
def b3 : Fin 3 → Fin 31 := ![2, 21, 26]

theorem ck_axes {b : Fin 3 → Fin 31} (h : ∀ i j, i ≠ j → dot (z (b i)) (z (b j)) = 0) :
    IsAxes (ck ∘ b) := ⟨fun _ => ck_isKS.ne_zero _, fun _ _ hij => ck_orth.2 (h _ _ hij)⟩

theorem ck_coord (b : Fin 3 → Fin 31) (u : Fin 31) (i : Fin 3) :
    coord (ck ∘ b) (ck u) i = dot (z u) (z (b i)) / √(dot (z (b i)) (z (b i)) : ℝ) := by
  unfold coord ck
  rw [Function.comp_apply, inner_vec, ← norm_vec, Real.sqrt_sq (norm_nonneg _)]

theorem ck_interior {b : Fin 3 → Fin 31} {u : Fin 31} (h : ∀ i, dot (z u) (z (b i)) ≠ 0) :
    Interior (ck ∘ b) (ck u) := by
  intro i h0
  have hb : ck (b i) ≠ 0 := ck_isKS.ne_zero _
  unfold coord at h0
  rcases div_eq_zero_iff.1 h0 with h1 | h1
  · exact h i (ck_orth.1 h1)
  · exact hb (norm_eq_zero.1 h1)

theorem deg1 : (cosField ck).relfinrank (coordField ck (ck ∘ b1)) = 1 := by
  rw [coordField_eq ck_isKS (ck_axes (by decide +kernel)) (u := 21) (ck_interior (by decide +kernel)),
    ck_field]
  simp only [ck_coord]
  have h : ∀ i, dot (z 21) (z (b1 i)) = 1 ∧ dot (z (b1 i)) (z (b1 i)) = 1 := by decide +kernel
  simp only [h]
  apply degree_one <;> simp [Q.one_mem]

theorem deg2 : (cosField ck).relfinrank (coordField ck (ck ∘ b2)) = 2 := by
  rw [coordField_eq ck_isKS (ck_axes (by decide +kernel)) (u := 16) (ck_interior (by decide +kernel)),
    ck_field]
  simp only [ck_coord]
  have h : dot (z 16) (z (b2 0)) = 1 ∧ dot (z 16) (z (b2 1)) = 1 ∧ dot (z 16) (z (b2 2)) = 1 ∧
    dot (z (b2 0)) (z (b2 0)) = 1 ∧ dot (z (b2 1)) (z (b2 1)) = 2 ∧
    dot (z (b2 2)) (z (b2 2)) = 2 := by decide +kernel
  simp only [h]
  have e : ((1 : ℤ) : ℝ) / √((1 : ℤ) : ℝ) / (((1 : ℤ) : ℝ) / √((2 : ℤ) : ℝ)) = √2 := by simp
  rw [e, div_self (by simp)]
  refine degree_two ?_ (not_mem_Q irrational_sqrt_two) Q.one_mem
  rw [Real.sq_sqrt (by norm_num)]; exact ⟨2, by simp⟩

theorem deg4 : (cosField ck).relfinrank (coordField ck (ck ∘ b3)) = 4 := by
  rw [coordField_eq ck_isKS (ck_axes (by decide +kernel)) (u := 3) (ck_interior (by decide +kernel)),
    ck_field]
  simp only [ck_coord]
  have h : dot (z 3) (z (b3 0)) = 1 ∧ dot (z 3) (z (b3 1)) = 1 ∧ dot (z 3) (z (b3 2)) = -1 ∧
    dot (z (b3 0)) (z (b3 0)) = 2 ∧ dot (z (b3 1)) (z (b3 1)) = 3 ∧
    dot (z (b3 2)) (z (b3 2)) = 6 := by decide +kernel
  simp only [h]
  have h6 : √(6 : ℝ) = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have p2 : √(2 : ℝ) ≠ 0 := by simp
  have p3 : √(3 : ℝ) ≠ 0 := by simp
  have e1 : ((1 : ℤ) : ℝ) / √((2 : ℤ) : ℝ) / (((-1 : ℤ) : ℝ) / √((6 : ℤ) : ℝ)) = -√3 := by
    push_cast; rw [h6]; field_simp
  have e2 : ((1 : ℤ) : ℝ) / √((3 : ℤ) : ℝ) / (((-1 : ℤ) : ℝ) / √((6 : ℤ) : ℝ)) = -√2 := by
    push_cast; rw [h6]; field_simp
  rw [e1, e2]
  refine degree_four ?_ ?_ ?_ ?_ ?_
  · rw [neg_sq, Real.sq_sqrt (by norm_num)]; exact ⟨3, by simp⟩
  · rw [neg_sq, Real.sq_sqrt (by norm_num)]; exact ⟨2, by simp⟩
  · exact not_mem_Q (irrational_neg_iff.2 (by norm_num))
  · exact not_mem_Q (irrational_neg_iff.2 irrational_sqrt_two)
  · rw [neg_mul_neg, mul_comm, ← h6]; exact not_mem_Q (by norm_num)

/-- **Sharpness.**  One system, `F = ℚ`, and the degree is 1, 2 and 4 in three of its bases. -/
theorem ck_sharp : IsKS ck ∧ cosField ck = Q ∧
    (IsAxes (ck ∘ b1) ∧ (cosField ck).relfinrank (coordField ck (ck ∘ b1)) = 1) ∧
    (IsAxes (ck ∘ b2) ∧ (cosField ck).relfinrank (coordField ck (ck ∘ b2)) = 2) ∧
    (IsAxes (ck ∘ b3) ∧ (cosField ck).relfinrank (coordField ck (ck ∘ b3)) = 4) :=
  ⟨ck_isKS, ck_field, ⟨ck_axes (by decide +kernel), deg1⟩, ⟨ck_axes (by decide +kernel), deg2⟩,
    ⟨ck_axes (by decide +kernel), deg4⟩⟩

/-! ### Five rays with a colouring -/

/-- (1,0,0), (0,1,0), (0,0,1), (1,1,1), (1,-1,√2). -/
noncomputable def five : Fin 5 → E :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 1, 1], !₂[1, -1, √2]]

def ax : Fin 3 → Fin 5 := ![0, 1, 2]

set_option linter.unusedTactic false in
theorem five_field : cosField five ≤ Q := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have a : ∀ v w, ⟪five v, five w⟫_ℝ ^ 2 ∈ Q := by
    intro v w
    rw [mem_Q, inner_eq]
    fin_cases v <;> fin_cases w <;> simp [five, h2, h2'] <;>
      first | (refine ⟨0, ?_⟩; norm_num; done) | (refine ⟨1, ?_⟩; norm_num; done) | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨9, ?_⟩; norm_num; done) | (refine ⟨16, ?_⟩; norm_num; done)
  have b : ∀ v, ‖five v‖ ^ 2 ∈ Q := by
    intro v
    rw [← real_inner_self_eq_norm_sq, mem_Q, inner_eq]
    fin_cases v <;> simp [five, h2'] <;>
      first | (refine ⟨1, ?_⟩; norm_num; done) | (refine ⟨3, ?_⟩; norm_num; done) | (refine ⟨4, ?_⟩; norm_num; done)
  refine Subfield.closure_le.2 ?_
  rintro r ⟨v, w, rfl⟩
  exact Q.div_mem (a v w) (Q.mul_mem (b v) (b w))

/-- **False for sets with a colouring.**  Five rays, the axes and two interior rays; all squared
cosines are rational, but the quotient in (3) is `1/√2` and `K(B)` is larger than `F(u₁/u₃, u₂/u₃)`. -/
theorem uncolourable_needed : (∀ v, five v ≠ 0) ∧ IsAxes (five ∘ ax) ∧
    Interior (five ∘ ax) (five 3) ∧ Interior (five ∘ ax) (five 4) ∧
    ¬(coord (five ∘ ax) (five 4) 0 / coord (five ∘ ax) (five 4) 2) /
      (coord (five ∘ ax) (five 3) 0 / coord (five ∘ ax) (five 3) 2) ∈ cosField five ∧
    coordField five (five ∘ ax) ≠ adjoinTwo (cosField five)
      (coord (five ∘ ax) (five 3) 0 / coord (five ∘ ax) (five 3) 2)
      (coord (five ∘ ax) (five 3) 1 / coord (five ∘ ax) (five 3) 2) := by
  have n : ∀ i, ‖(five ∘ ax) i‖ = 1 := by
    intro i
    have : ‖(five ∘ ax) i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq]; fin_cases i <;> simp [five, ax]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have c3 : ∀ i, coord (five ∘ ax) (five 3) i = 1 := by
    intro i; rw [coord, n, div_one, inner_eq]; fin_cases i <;> simp [five, ax]
  have c4 : coord (five ∘ ax) (five 4) 0 = 1 ∧ coord (five ∘ ax) (five 4) 1 = -1 ∧
      coord (five ∘ ax) (five 4) 2 = √2 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [coord, n, div_one, inner_eq] <;> simp [five, ax]
  have irr : (1 / √(2 : ℝ)) ∉ Q := fun h => not_mem_Q irrational_sqrt_two (by
    simpa using Q.inv_mem h)
  have i4 : Interior (five ∘ ax) (five 4) := by
    intro i; fin_cases i
    · simp [c4.1]
    · simp [c4.2.1]
    · simp [c4.2.2]
  refine ⟨?_, ⟨fun i h => ?_, ?_⟩, fun i => by simp [c3], i4, ?_, ?_⟩
  · intro v h
    have : ⟪five v, five v⟫_ℝ = 0 := by rw [h, inner_zero_left]
    have h2' : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [inner_eq] at this
    revert this
    fin_cases v <;> simp [five, h2'] <;> norm_num
  · have := n i; rw [h, norm_zero] at this; exact zero_ne_one this
  · intro i j hij
    rw [inner_eq]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [five, ax]
  · rw [c3, c3, c4.1, c4.2.2, div_one, div_one]
    exact fun h => irr (five_field h)
  · intro h
    have m : 1 / √(2 : ℝ) ∈ coordField five (five ∘ ax) := by
      rw [← c4.1, ← c4.2.2]
      exact Subfield.subset_closure ⟨4, 0, 2, i4 0, i4 2, rfl⟩
    rw [h, c3, c3, c3, div_one] at m
    refine irr ((Subfield.closure_le.2 ?_ : adjoinTwo _ _ _ ≤ Q) m)
    rintro r (hr | rfl | hr)
    · exact five_field hr
    · exact Q.one_mem
    · rw [Set.mem_singleton_iff.1 hr]; exact Q.one_mem

end CosineField.Examples
