import ThreeOnAPlane.Cosine

/-! # The example B: exact arithmetic with `a + b √5`, its right angles, its colourings, its field -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive CosineField

namespace ThreeOnAPlane

/-! ### Arithmetic -/

theorem sqrt5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)

theorem sqrt5_gt : 2 < Real.sqrt 5 := by
  have := sqrt5_sq
  have h0 := Real.sqrt_nonneg 5
  nlinarith

theorem axis0_sq : axis0 * axis0 = Real.sqrt 5 := Real.mul_self_sqrt (Real.sqrt_nonneg 5)
theorem axis1_sq : axis1 * axis1 = Real.sqrt 5 - 1 := Real.mul_self_sqrt (by linarith [sqrt5_gt])
theorem axis0_pos : 0 < axis0 := Real.sqrt_pos.2 (by linarith [sqrt5_gt])
theorem axis1_pos : 0 < axis1 := Real.sqrt_pos.2 (by linarith [sqrt5_gt])

theorem Zf.val_eq_zero {x : Zf} : x.val = 0 ↔ x = ⟨0, 0⟩ := by
  constructor
  · intro h
    obtain ⟨a, b⟩ := x
    simp only [Zf.val] at h
    have hb : b = 0 := by
      by_contra hn
      have hn' : (b : ℝ) ≠ 0 := by exact_mod_cast hn
      apply sqrt5_not_rat
      refine ⟨(-a : ℚ) / b, ?_⟩
      simp only [eq_ratCast]
      push_cast
      field_simp
      linarith
    subst hb
    have : a = 0 := by simpa using h
    rw [this]
  · rintro rfl; simp [Zf.val]

/-- The product in `Zf`. -/
def Zf.mul (x y : Zf) : Zf := ⟨x.a * y.a + 5 * (x.b * y.b), x.a * y.b + x.b * y.a⟩

theorem Zf.val_mul (x y : Zf) : (x.mul y).val = x.val * y.val := by
  have h := sqrt5_sq
  simp only [Zf.val, Zf.mul]; push_cast
  linear_combination (-(x.b * y.b) : ℝ) * h

/-- The inner product for axes with squared lengths `√5`, `√5 - 1`, 1. -/
def dotB (u v : Fin 3 → Zf) : Zf :=
  let p := (u 0).mul (v 0); let q := (u 1).mul (v 1); let r := (u 2).mul (v 2)
  ⟨5 * p.b + (5 * q.b - q.a) + r.a, p.a + (q.a - q.b) + r.b⟩

theorem inner_exB (i j : ℕ) : ⟪exB i, exB j⟫_ℝ = (dotB (coordsB i) (coordsB j)).val := by
  have e : ⟪exB i, exB j⟫_ℝ = (coordsB i 0).val * (coordsB j 0).val * (axis0 * axis0) +
      (coordsB i 1).val * (coordsB j 1).val * (axis1 * axis1) + (coordsB i 2).val * (coordsB j 2).val := by
    rw [inner_eq_dot]; simp [dot, exB]; ring
  rw [e, axis0_sq, axis1_sq, ← Zf.val_mul, ← Zf.val_mul, ← Zf.val_mul]
  have h := sqrt5_sq
  simp only [Zf.val, dotB]
  push_cast
  linear_combination (((coordsB i 0).mul (coordsB j 0)).b + ((coordsB i 1).mul (coordsB j 1)).b : ℝ) * h

/-! ### The right angles -/

/-- The table of right angles of B: row `i`, bit `j`; the label 20 is the common perpendicular of 17, 18, 19. -/
def rowsB : List ℕ :=
  [131142, 131217, 278601, 295684, 524450, 529680, 6149, 27154, 1576, 2440, 8480, 4800, 100448, 17536, 73860, 69640,
    53248, 1048579, 1048588, 1048624, 917504]

theorem tableB : ∀ i ∈ Finset.range 21, ∀ j ∈ Finset.range 21,
    decide (dotB (coordsB i) (coordsB j) = ⟨0, 0⟩) = bit rowsB i j := by decide +kernel

theorem isTableB : IsTable rowsB 21 exB := fun i hi j hj => by
  rw [inner_exB, Zf.val_eq_zero, ← tableB i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj), decide_eq_true_iff]

theorem raysB21 : IsRays fun i : Fin 21 => exB i := isTableB.rays (by decide +kernel) (by decide +kernel)

/-- **The twenty vectors of B are twenty different rays.** -/
theorem raysB_rays : IsRays raysB :=
  ⟨fun i => raysB21.ne_zero ⟨i, by omega⟩, fun i j hij r => raysB21.not_parallel ⟨i, by omega⟩ ⟨j, by omega⟩
    (fun e => hij (Fin.ext (congrArg (fun k : Fin 21 => (k : ℕ)) e))) r⟩

/-- The bases of B: the three common ones and the eight of the text. -/
def basesB : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 17), (2, 3, 18), (4, 5, 19), (0, 2, 6), (1, 4, 7), (3, 8, 9), (5, 8, 10), (6, 11, 12), (7, 9, 11), (7, 13, 14),
    (12, 15, 16)]

/-- The right angles of B in no base: the four of the text, and one more, 2-14. -/
def pairsB : List (ℕ × ℕ) := [(3, 15), (5, 12), (10, 13), (14, 16), (2, 14)]

/-- **The right angles of B** are those in the eleven bases and the five pairs, and no others; the bases are the eleven
of the text, and every ray lies in one. -/
theorem raysB_pairs : (∀ i j : Fin 20, i < j → (Orth raysB i j ↔
      (∃ t ∈ basesB, (i : ℕ) ∈ [t.1, t.2.1, t.2.2] ∧ (j : ℕ) ∈ [t.1, t.2.1, t.2.2]) ∨ ((i : ℕ), (j : ℕ)) ∈ pairsB)) ∧
    (∀ i j k : Fin 20, i < j → j < k → (Orth raysB i j ∧ Orth raysB i k ∧ Orth raysB j k ↔
      ((i : ℕ), (j : ℕ), (k : ℕ)) ∈ basesB)) ∧ ∀ i ∈ Finset.range 20, ∃ t ∈ basesB, i ∈ [t.1, t.2.1, t.2.2] := by
  have o : ∀ i j : Fin 20, Orth raysB i j ↔ bit rowsB i j = true := fun i j =>
    isTableB i (by omega) j (by omega)
  refine ⟨fun i j => ?_, fun i j k => ?_, by decide⟩
  · rw [o]; revert i j; decide +kernel
  · rw [o, o, o]; revert i j k; decide +kernel

/-! ### The colourings of B -/

/-- The pattern of `O` on the labels 17, 18, 19, as a number: 4, 2, 1. -/
def pattern (O : ℕ) : ℕ := (if O.testBit 17 then 4 else 0) + (if O.testBit 18 then 2 else 0) + if O.testBit 19 then 1 else 0

/-- **The table of the text**: how many colourings of the first twenty rays have each pattern on 17, 18, 19 (in the
order 000, 001, ..., 111). -/
theorem countB : (List.range 8).map (fun p => ((enum rowsB 20).filter fun O => pattern O == p).length) =
    [0, 3, 7, 2, 3, 2, 1, 2] := by decide +kernel

/-- The same for the example of 051c (case A). -/
theorem countA : (List.range 8).map (fun p => ((enum TwoZeros.rows21 20).filter fun O => pattern O == p).length) =
    [0, 0, 5, 3, 5, 3, 4, 0] := by decide +kernel

/-! ### The squared cosines of B -/

/-- An inner product of B as a value. -/
theorem valB (i j : ℕ) {a b : ℤ} (h : dotB (coordsB i) (coordsB j) = ⟨a, b⟩) :
    ⟪exB i, exB j⟫_ℝ = a + b * Real.sqrt 5 := by rw [inner_exB, h, Zf.val]

/-- A squared cosine of B from three inner products. -/
theorem cosB_of (i j : ℕ) {a b c d a' b' : ℤ} (k1 : dotB (coordsB i) (coordsB j) = ⟨a, b⟩)
    (k2 : dotB (coordsB i) (coordsB i) = ⟨c, d⟩) (k3 : dotB (coordsB j) (coordsB j) = ⟨a', b'⟩) :
    cosSq (exB i) (exB j) = (a + b * Real.sqrt 5) ^ 2 / ((c + d * Real.sqrt 5) * (a' + b' * Real.sqrt 5)) := by
  rw [cosSq_eq, valB i j k1, valB i i k2, valB j j k3]

/-- **The three squared cosines of the marked rays.** -/
theorem cosB : cosSq (exB 17) (exB 18) = 4 - 8 * Real.sqrt 5 / 5 ∧
    cosSq (exB 17) (exB 19) = (15 - 5 * Real.sqrt 5) / 8 ∧
    cosSq (exB 18) (exB 19) = 5 / 8 - 11 * Real.sqrt 5 / 40 := by
  have h := sqrt5_sq
  have h1 := sqrt5_gt
  have h2 : Real.sqrt 5 < 5 / 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [cosB_of 17 18 (a := -2) (b := 2) (c := 1) (d := 0) (a' := 10) (b' := 2) (by decide) (by decide) (by decide)]
    push_cast
    rw [div_eq_iff (by apply ne_of_gt; nlinarith)]
    nlinarith
  · rw [cosB_of 17 19 (a := 5) (b := -1) (c := 1) (d := 0) (a' := 16) (b' := 0) (by decide) (by decide) (by decide)]
    push_cast
    rw [div_eq_iff (by apply ne_of_gt; nlinarith)]
    nlinarith
  · rw [cosB_of 18 19 (a := -6) (b := 2) (c := 10) (d := 2) (a' := 16) (b' := 0) (by decide) (by decide) (by decide)]
    push_cast
    rw [div_eq_iff (by apply ne_of_gt; apply mul_pos <;> nlinarith)]
    nlinarith

/-- The squared cosine of the rays 1 and 2: `1/(1 + x²)` in the text. -/
theorem cosB12 : cosSq (exB 1) (exB 2) = 1 - Real.sqrt 5 / 5 := by
  have h := sqrt5_sq
  have h1 := sqrt5_gt
  rw [cosB_of 1 2 (a := -1) (b := 1) (c := -1) (d := 1) (a' := 0) (b' := 1) (by decide) (by decide) (by decide)]
  push_cast
  rw [div_eq_iff (by apply ne_of_gt; nlinarith)]
  nlinarith

/-- **A copy of B has √5 in the field of its squared cosines.** -/
theorem sqrt5_mem {Y : Type} {y : Y → E} {l : ℕ → Y} (h : IsCopy y 20 exB l) : Real.sqrt 5 ∈ cosField y := by
  obtain ⟨-, L, hL⟩ := h
  have e := cosSq_copy L (hL 1 (by omega)) (hL 2 (by omega))
  rw [cosB12] at e
  have h := cosSq_mem y (l 1) (l 2)
  rw [e] at h
  have k : ∀ n : ℕ, (n : ℝ) ∈ cosField y := fun n => natCast_mem _ n
  have : Real.sqrt 5 = (5 : ℕ) * ((1 : ℕ) - (1 - Real.sqrt 5 / 5)) := by push_cast; ring
  rw [this]
  exact mul_mem (k 5) (sub_mem (k 1) h)

/-- **The field of the squared cosines of B is `ℚ(√5)`**, the field generated by √5. -/
theorem fieldB : cosField raysB = Subfield.closure {Real.sqrt 5} := by
  apply le_antisymm
  · rw [cosField, Subfield.closure_le]
    rintro _ ⟨v, w, rfl⟩
    have s : Real.sqrt 5 ∈ Subfield.closure {Real.sqrt 5} := Subfield.subset_closure rfl
    have m : ∀ i j : ℕ, ⟪exB i, exB j⟫_ℝ ∈ Subfield.closure {Real.sqrt 5} := fun i j => by
      rw [inner_exB]; exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) s)
    change cosSq (exB v) (exB w) ∈ _
    rw [cosSq_eq]
    exact div_mem (pow_mem (m _ _) 2) (mul_mem (m _ _) (m _ _))
  · rw [Subfield.closure_le, Set.singleton_subset_iff]
    refine sqrt5_mem (l := fun i => if h : i < 20 then ⟨i, h⟩ else 0) ⟨⟨fun _ _ => trivial, ?_, ?_⟩,
      LinearIsometryEquiv.refl ℝ E, fun i hi => ⟨1, one_ne_zero, by simp [raysB, hi]⟩⟩
    · intro i hi j hj e
      have hi : i < 20 := hi
      have hj : j < 20 := hj
      simpa [hi, hj] using e
    · intro w _; exact ⟨w, w.2, by simp⟩

end ThreeOnAPlane
