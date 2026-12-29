import ThreeSquares.Checker

/-! Controls: the hypotheses can be met, and the statements fail without the key hypothesis. -/

open scoped InnerProductSpace

namespace ThreeSquares

open TriangleRules

noncomputable def e1 : E := !₂[1, 0, 0]
noncomputable def e2 : E := !₂[0, 1, 0]
noncomputable def e3 : E := !₂[0, 0, 1]

theorem ne1 : e1 ≠ 0 := fun h => by have := congrArg (fun v : E => v 0) h; simp [e1] at this
theorem ne2 : e2 ≠ 0 := fun h => by have := congrArg (fun v : E => v 1) h; simp [e2] at this
theorem ne3 : e3 ≠ 0 := fun h => by have := congrArg (fun v : E => v 2) h; simp [e3] at this
theorem i11 : ⟪e1, e1⟫_ℝ = 1 := by rw [inner_eq]; simp [e1]
theorem i22 : ⟪e2, e2⟫_ℝ = 1 := by rw [inner_eq]; simp [e2]
theorem i33 : ⟪e3, e3⟫_ℝ = 1 := by rw [inner_eq]; simp [e3]
theorem i12 : ⟪e1, e2⟫_ℝ = 0 := by rw [inner_eq]; simp [e1, e2]
theorem i13 : ⟪e1, e3⟫_ℝ = 0 := by rw [inner_eq]; simp [e1, e3]
theorem i23 : ⟪e2, e3⟫_ℝ = 0 := by rw [inner_eq]; simp [e2, e3]
theorem i21 : ⟪e2, e1⟫_ℝ = 0 := by rw [real_inner_comm]; exact i12
theorem i31 : ⟪e3, e1⟫_ℝ = 0 := by rw [real_inner_comm]; exact i13
theorem i32 : ⟪e3, e2⟫_ℝ = 0 := by rw [real_inner_comm]; exact i23

theorem base123 : IsBase e1 e2 e3 := ⟨ne1, ne2, ne3, i12, i13, i23⟩

theorem cosSq_self {u : E} (h : u ≠ 0) : cosSq u u = 1 := by
  rw [cosSq_nz, inner_self_one (norm_nz h)]; norm_num

/-- Three squares: the hypotheses can be met, and the sum can be 1. -/
theorem threeSquares_sharp : ∃ a b c u v w : E, IsBase a b c ∧ u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
    ⟪u, a⟫_ℝ = 0 ∧ ⟪v, b⟫_ℝ = 0 ∧ ⟪w, c⟫_ℝ = 0 ∧ cosSq u v + cosSq u w + cosSq v w = 1 :=
  ⟨e1, e2, e3, e3, e3, e2, base123, ne3, ne3, ne2, i31, i32, i23, by
    rw [cosSq_self ne3, cosSq_orth i32]; norm_num⟩

/-- Three squares fails without `v ⟂ b`: the sum can be 3. -/
theorem threeSquares_needs_right_angle : ∃ a b c u v w : E, IsBase a b c ∧ u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
    ⟪u, a⟫_ℝ = 0 ∧ ⟪w, c⟫_ℝ = 0 ∧ cosSq u v + cosSq u w + cosSq v w = 3 :=
  ⟨e1, e2, e3, e2, e2, e2, base123, ne2, ne2, ne2, i21, i23, by
    rw [cosSq_self ne2]; norm_num⟩

/-- The path rule: the hypotheses can be met, and the sum can be 1. -/
theorem pathRule_sharp : ∃ p a b q : E, p ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ q ≠ 0 ∧ ⟪p, a⟫_ℝ = 0 ∧
    ⟪a, b⟫_ℝ = 0 ∧ ⟪b, q⟫_ℝ = 0 ∧ cosSq p q + cosSq p b + cosSq a q = 1 :=
  ⟨e3, e1, e2, e3, ne3, ne1, ne2, ne3, i31, i12, i23, by
    rw [cosSq_self ne3, cosSq_orth i32, cosSq_orth i13]; norm_num⟩

/-- The path rule fails without `p ⟂ a`: the sum can be 0. -/
theorem pathRule_needs_right_angle : ∃ p a b q : E, p ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ q ≠ 0 ∧
    ⟪a, b⟫_ℝ = 0 ∧ ⟪b, q⟫_ℝ = 0 ∧ cosSq p q + cosSq p b + cosSq a q = 0 :=
  ⟨e1, e1, e2, e3, ne1, ne1, ne2, ne3, i12, i23, by
    rw [cosSq_orth i13, cosSq_orth i12]; norm_num⟩

/-- A base fits on the three axes. -/
theorem fits_axes : Fits e1 e2 e3 := ⟨e2, e3, e1, ⟨ne2, ne3, ne1, i23, i21, i31⟩, i21, i32, i13⟩

/-- No base fits on three equal rays.  With the wrong sign, `x² + y² + z² - 2xyz ≤ 1`, the
condition would hold here (and always: `gram`), so the sign in `BaseFits` matters. -/
theorem not_fits_equal : ¬Fits e1 e1 e1 ∧
    ⟪e1, e1⟫_ℝ ^ 2 + ⟪e1, e1⟫_ℝ ^ 2 + ⟪e1, e1⟫_ℝ ^ 2
      - 2 * (⟪e1, e1⟫_ℝ * ⟪e1, e1⟫_ℝ * ⟪e1, e1⟫_ℝ) ≤ 1 := by
  have n := norm_one_of i11
  refine ⟨?_, by rw [i11]; norm_num⟩
  rw [baseFits _ _ _ n n n, i11]; norm_num

/-! The checker.  `Bw` is the triangle, `C~` is four vertices with all six right angles. -/

/-- The triangle is embeddable: `NotEmbeddable` is not true of every string. -/
theorem triangle_embeddable : ¬NotEmbeddable "Bw" := by
  have o : g6Order "Bw" = 3 := by decide +kernel
  have lt : ∀ v : Fin (g6Order "Bw"), v.val < 3 := fun v => v.isLt.trans_eq o
  intro h
  apply h
  have key : ∀ i j : ℕ, i < 3 → j < 3 → i ≠ j →
      (![e1, e2, e3] : Fin 3 → E) (Fin.ofNat 3 i) ≠ 0 ∧
      ⟪(![e1, e2, e3] : Fin 3 → E) (Fin.ofNat 3 i), (![e1, e2, e3] : Fin 3 → E) (Fin.ofNat 3 j)⟫_ℝ = 0 := by
    intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> first
      | exact absurd rfl hij
      | exact ⟨ne1, i12⟩ | exact ⟨ne1, i13⟩ | exact ⟨ne2, i21⟩ | exact ⟨ne2, i23⟩
      | exact ⟨ne3, i31⟩ | exact ⟨ne3, i32⟩
  have ne0 : ∀ i < 3, (![e1, e2, e3] : Fin 3 → E) (Fin.ofNat 3 i) ≠ 0 := by
    intro i hi
    exact (key i ((i + 1) % 3) hi (Nat.mod_lt _ (by norm_num)) (by omega)).1
  refine ⟨fun v => (![e1, e2, e3] : Fin 3 → E) (Fin.ofNat 3 v.val), ?_, ?_, ?_⟩
  · intro v; exact ne0 _ (lt v)
  · intro v w hvw r e
    have := (key w v (lt w) (lt v) (fun h => hvw (Fin.ext h.symm))).2
    rw [e, real_inner_smul_left, mul_eq_zero] at this
    rcases this with h | h
    · exact ne0 _ (lt w) (by rw [e, h, zero_smul])
    · exact ne0 _ (lt v) (inner_self_eq_zero.1 h)
  · intro v w hvw
    exact (key v w (lt v) (lt w) (fun h => hvw.1 (Fin.ext h))).2

/-- Four rays with six right angles do not exist: one base sum, `3; 0 1 2`, multiplier 1. -/
theorem four_not_embeddable : NotEmbeddable "C~" :=
  sound (n := 4) (len := 6) (bits := 63) (rows := [2 ^ 32 + 3 * 4 + 2 ^ 12 + 2 * 2 ^ 17])
    (by decide +kernel)

/-- The same certificate is refused for the graph with one right angle less. -/
theorem refused : check "C}" 4 6 62 [2 ^ 32 + 3 * 4 + 2 ^ 12 + 2 * 2 ^ 17] = false := by
  decide +kernel

/-- The graph of a string, spelled out for a path 0-1-2 (`Bg`). -/
theorem decode_path : ∀ i j : Fin 3, bitAt (g6Len "Bg") (g6Bits "Bg")
    (place (min i.val j.val) (max i.val j.val)) = true ∧ i ≠ j ↔
    (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) := by decide +kernel

end ThreeSquares
