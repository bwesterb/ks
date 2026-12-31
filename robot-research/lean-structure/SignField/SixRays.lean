import SignField.Signs

/-! # Sharpness (math-model 049l, section 5): six rays with rational squared cosines whose signs need two square roots -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField

namespace SignField

/-- `z = (√10 - √6)/2`. -/
noncomputable def z : ℝ := (√10 - √6) / 2

/-- The six rays `(0,1,±z)`, `(±z,0,1)`, `(1,±z,0)`. -/
noncomputable def six : Fin 6 → E := ![!₂[0, 1, z], !₂[0, 1, -z], !₂[z, 0, 1], !₂[-z, 0, 1], !₂[1, z, 0], !₂[1, -z, 0]]

theorem z_pos : 0 < z := by
  unfold z; have : √6 < √10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num); linarith

theorem z_lt : z < 1 := by
  unfold z
  have h6 : (2.4 : ℝ) < √6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h10 : √10 < 3.2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- `z + 1/z = √10`. -/
theorem z_eq : 1 + z ^ 2 = √10 * z := by
  have h1 : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h2 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  unfold z; linear_combination h2 / 4 - h1 / 4

theorem z_four : (1 + z ^ 2) ^ 2 = 10 * z ^ 2 := by
  rw [z_eq, mul_pow, Real.sq_sqrt (by norm_num)]

/-- `1 - z² = √6 z`. -/
theorem z_eq' : 1 - z ^ 2 = √6 * z := by
  have h1 : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h2 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  unfold z; linear_combination h2 / 4 - h1 / 4

theorem inner_vec (a b c d e f : ℝ) : ⟪(!₂[a, b, c] : E), !₂[d, e, f]⟫_ℝ = a * d + b * e + c * f := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

theorem six_norm (i : Fin 6) : ‖six i‖ ^ 2 = 1 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  fin_cases i <;> simp only [six] <;> refine (inner_vec _ _ _ _ _ _).trans ?_ <;> ring

/-- All squared cosines are rational: 1, 1/10 or 3/5. -/
theorem six_cos (i j : Fin 6) : cosSq (six i) (six j) = 1 ∨ cosSq (six i) (six j) = 1 / 10 ∨ cosSq (six i) (six j) = 3 / 5 := by
  have n : (0 : ℝ) < 1 + z ^ 2 := by positivity
  have hz := z_four
  have c1 : z ^ 2 / ((1 + z ^ 2) * (1 + z ^ 2)) = 1 / 10 := by rw [div_eq_div_iff (by positivity) (by norm_num)]; linear_combination -hz
  have c2 : (1 - z ^ 2) ^ 2 / ((1 + z ^ 2) * (1 + z ^ 2)) = 3 / 5 := by rw [div_eq_div_iff (by positivity) (by norm_num)]; linear_combination 2 * hz
  have c0 : (1 + z ^ 2) ^ 2 / ((1 + z ^ 2) * (1 + z ^ 2)) = 1 := by rw [← pow_two]; exact div_self (by positivity)
  have key : ⟪six i, six j⟫_ℝ ^ 2 = (1 + z ^ 2) ^ 2 ∨ ⟪six i, six j⟫_ℝ ^ 2 = z ^ 2 ∨ ⟪six i, six j⟫_ℝ ^ 2 = (1 - z ^ 2) ^ 2 := by
    have e : ∀ r : ℝ, ⟪six i, six j⟫_ℝ = r → (r ^ 2 = (1 + z ^ 2) ^ 2 ∨ r ^ 2 = z ^ 2 ∨ r ^ 2 = (1 - z ^ 2) ^ 2) → _ := fun r h k => by rw [← h] at k; exact k
    fin_cases i <;> fin_cases j <;> refine e _ (inner_vec _ _ _ _ _ _) ?_ <;> first | (left; ring1) | (right; left; ring1) | (right; right; ring1)
  rw [cosSq, six_norm, six_norm]
  rcases key with k | k | k <;> rw [k]
  exacts [Or.inl c0, Or.inr (Or.inl c1), Or.inr (Or.inr c2)]

theorem six_selection : Selection six Set.univ := by
  have z0 := z_pos.ne'
  have n : (0 : ℝ) < 1 + z ^ 2 := by positivity
  have d1 : 1 - z ^ 2 ≠ 0 := by rw [z_eq']; have := z_pos; positivity
  have ne : ∀ i, six i ≠ 0 := fun i e => by have := six_norm i; rw [e] at this; simp at this; linarith
  refine ⟨fun i _ => ne i, fun i _ j _ hij r e => ?_, fun i _ j _ e => ?_⟩
  · have c : cosSq (six i) (six j) = 1 := (cosSq_eq_one (ne i) (ne j)).2 ⟨r, e⟩
    rw [cosSq, six_norm, six_norm, div_eq_one_iff_eq (by positivity)] at c
    have hz := z_four
    have p : 0 < z ^ 2 := by have := z_pos; positivity
    have go : ∀ r : ℝ, ⟪six i, six j⟫_ℝ = r → r ^ 2 = (1 + z ^ 2) * (1 + z ^ 2) := fun r h => by rw [← h]; exact c
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | (have k := go _ (inner_vec _ _ _ _ _ _); nlinarith)
  · have c := six_cos i j
    rw [cosSq, e] at c; norm_num at c

/-- `L` is the field of rational numbers. -/
theorem six_rational {r : ℝ} (h : r ∈ partField six Set.univ) : ∃ q : ℚ, r = q := by
  have : partField six Set.univ ≤ (algebraMap ℚ ℝ).fieldRange := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨i, -, j, -, rfl⟩
    rcases six_cos i j with e | e | e <;> rw [e]
    exacts [⟨1, by simp⟩, ⟨1 / 10, by simp⟩, ⟨3 / 5, by simp⟩]
  obtain ⟨q, hq⟩ := this h
  exact ⟨q, by rw [← hq]; rfl⟩

theorem six_tri₁ : tri (six 0) (six 2) (six 4) = √10 / 100 := by
  have z0 := z_pos.ne'
  have h1 : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have e1 : ⟪six 0, six 2⟫_ℝ = z := (inner_vec _ _ _ _ _ _).trans (by ring)
  have e2 : ⟪six 2, six 4⟫_ℝ = z := (inner_vec _ _ _ _ _ _).trans (by ring)
  have e3 : ⟪six 4, six 0⟫_ℝ = z := (inner_vec _ _ _ _ _ _).trans (by ring)
  have s0 : √10 ≠ 0 := by positivity
  rw [tri, six_norm, six_norm, six_norm, e1, e2, e3, z_eq, div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination -(z ^ 3) * (√10 ^ 2 + 10) * h1

theorem six_tri₂ : tri (six 0) (six 1) (six 2) = -(√6 * √10) / 100 := by
  have z0 := z_pos.ne'
  have h1 : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have e1 : ⟪six 0, six 1⟫_ℝ = √6 * z := (inner_vec _ _ _ _ _ _).trans (by rw [← z_eq']; ring)
  have e2 : ⟪six 1, six 2⟫_ℝ = -z := (inner_vec _ _ _ _ _ _).trans (by ring)
  have e3 : ⟪six 2, six 0⟫_ℝ = z := (inner_vec _ _ _ _ _ _).trans (by ring)
  have s0 : √10 ≠ 0 := by positivity
  rw [tri, six_norm, six_norm, six_norm, e1, e2, e3, z_eq, div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (√6 * z ^ 3) * (√10 ^ 2 + 10) * h1

theorem no_root {n : ℕ} (h : ¬IsSquare n) (q : ℚ) (e : √(n : ℝ) = q) : False :=
  (irrational_sqrt_natCast_iff.2 h) ⟨q, e.symm⟩

/-- **The bound is sharp**: for these six rays `L = ℚ` and `[E : L] = 4`. -/
theorem six_degree : (∀ r ∈ partField six Set.univ, ∃ q : ℚ, r = q) ∧
    (partField six Set.univ).relfinrank (signField (partField six Set.univ) six Set.univ) = 4 := by
  refine ⟨fun r => six_rational, ?_⟩
  set L := partField six Set.univ with hL
  set s := tri (six 0) (six 2) (six 4) with hs
  set u := tri (six 0) (six 1) (six 2) with hu
  have p10 : (0 : ℝ) ≤ 10 := by norm_num
  have h10 : √10 ^ 2 = 10 := Real.sq_sqrt p10
  have ns : s ∉ L := fun m => by
    obtain ⟨q, hq⟩ := six_rational m
    rw [hs, six_tri₁] at hq
    exact no_root (n := 10) (by decide +kernel) (100 * q) (by push_cast; linarith)
  have nu : u ∉ L := fun m => by
    obtain ⟨q, hq⟩ := six_rational m
    rw [hu, six_tri₂] at hq
    refine no_root (n := 60) (by decide +kernel) (-100 * q) ?_
    rw [show ((60 : ℕ) : ℝ) = 6 * 10 by norm_num, Real.sqrt_mul (by norm_num)]; push_cast; linarith
  have nsu : s * u ∉ L := fun m => by
    obtain ⟨q, hq⟩ := six_rational m
    rw [hs, hu, six_tri₁, six_tri₂] at hq
    refine no_root (n := 6) (by decide +kernel) (-1000 * q) ?_
    push_cast; rw [← hq]; linear_combination -(√6 / 10) * h10
  have sq : ∀ i j k : Fin 6, tri (six i) (six j) (six k) ^ 2 ∈ L := fun i j k => tri_sq_mem (S := Set.univ) le_rfl (Set.mem_univ i) (Set.mem_univ j) (Set.mem_univ k)
  have d := CosineField.degree_four (F := L) (sq 0 2 4) (sq 0 1 2) ns nu nsu
  have le1 := le_adjoinTwo L s u
  have le2 : adjoinTwo L s u ≤ signField L six Set.univ := by
    refine Subfield.closure_le.2 ?_
    rintro r (hr | rfl | hr)
    · exact le_signField hr
    · exact Subfield.subset_closure (Or.inr ⟨0, trivial, 2, trivial, 4, trivial, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hr]; exact Subfield.subset_closure (Or.inr ⟨0, trivial, 1, trivial, 2, trivial, rfl⟩)
  have m := Subfield.relfinrank_mul_relfinrank le1 le2
  rw [d] at m
  rcases degree six_selection (L := L) le_rfl ⟨0, trivial⟩ with e | e | e <;> omega

end SignField
