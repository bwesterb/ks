import CosineField.Examples
import CosineField.General

/-!
# Controls for `Units` and `General`

* `ck_frame`: the hypotheses of `MinimalList.ratio_not_unit` are met: every minimal list of the
  system of Conway and Kochen contains the base of the three axes, whose coordinate field is `ℚ`.
* `congruent_needs`: `congruent` is false for sets with a colouring: five rays, twice.
* `axes_rigid`: the hypotheses of `rational_of_rigid` can be met (three orthogonal rays only).
-/

open scoped InnerProductSpace
open TriangleRules Exchange.Examples

namespace CosineField.Examples

theorem Q_total {K : Subfield ℝ} (h : K = Q) : ∃ _ : NumberField K, NumberField.IsTotallyReal K := by
  subst h
  have : NumberField Q := NumberField.of_ringEquiv ℚ Q (algebraMap ℚ ℝ).rangeRestrictFieldEquiv
  exact ⟨this, NumberField.IsTotallyReal.ofRingEquiv (algebraMap ℚ ℝ).rangeRestrictFieldEquiv⟩

/-- Selected rays that meet every base except the three axes. -/
def sel : Finset (Fin 31) := {1, 2, 5, 10, 11, 12, 16, 17, 27, 28, 30}

theorem sel_indep : ∀ v ∈ sel, ∀ w ∈ sel, v ≠ w → dot (z v) (z w) ≠ 0 := by decide +kernel

theorem sel_miss : ∀ a b : Fin 31, a ≠ b → dot (z a) (z b) = 0 → a ∉ sel → b ∉ sel → ∀ d, a ≠ d →
    b ≠ d → dot (z a) (z d) = 0 → dot (z b) (z d) = 0 → d ∉ sel →
    dot (z a) (z a) = 1 ∧ dot (z b) (z b) = 1 ∧ dot (z d) (z d) = 1 := by decide +kernel

theorem ck_frame : IsKS ck ∧ ∃ T, MinimalList ck T ∧ ∃ a ∈ T, coordField ck (ck ∘ a) = Q ∧
    ∃ _ : NumberField (coordField ck (ck ∘ a)),
      NumberField.IsTotallyReal (coordField ck (ck ∘ a)) := by
  obtain ⟨T, hT⟩ := exists_minimalList ck_isKS
  obtain ⟨a, ha, hs⟩ := hT.uncol (sel : Set (Fin 31)) (fun v hv w hw hvw h =>
    sel_indep v (by simpa using hv) w (by simpa using hw) hvw (ck_orth.1 h))
  have ax := hT.axes a ha
  have o : ∀ i j, i ≠ j → a i ≠ a j ∧ dot (z (a i)) (z (a j)) = 0 := fun i j hij =>
    ⟨fun h => ax.ne_zero i (inner_self_eq_zero.1 (by
      have := ax.orth i j hij
      simp only [Function.comp] at this ⊢
      rwa [← h] at this)), ck_orth.1 (ax.orth i j hij)⟩
  have hs' : ∀ i, a i ∉ sel := fun i h => hs i (by simpa using h)
  have n := sel_miss (a 0) (a 1) (o 0 1 (by decide)).1 (o 0 1 (by decide)).2 (hs' 0) (hs' 1) (a 2)
    (o 0 2 (by decide)).1 (o 1 2 (by decide)).1 (o 0 2 (by decide)).2 (o 1 2 (by decide)).2 (hs' 2)
  have n' : ∀ i, dot (z (a i)) (z (a i)) = 1 := by
    intro i; fin_cases i
    exacts [n.1, n.2.1, n.2.2]
  have e : coordField ck (ck ∘ a) = Q := by
    apply le_antisymm _ (Q_le _)
    refine Subfield.closure_le.2 ?_
    rintro r ⟨v, i, j, -, -, rfl⟩
    refine ⟨(dot (z v) (z (a i)) : ℚ) / dot (z v) (z (a j)), ?_⟩
    rw [ck_coord, ck_coord, n', n']; simp
  exact ⟨ck_isKS, T, hT, a, ha, e, Q_total e⟩

/-! ### Two sets of five rays -/

/-- (1,0,0), (0,1,0), (0,0,1), (1,1,1), (1,-1,-√2). -/
noncomputable def five' : Fin 5 → E :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 1, 1], !₂[1, -1, -√2]]

/-- **The same squared cosines, not congruent.** -/
theorem congruent_needs : (∀ v w, cosSq (five' v) (five' w) = cosSq (five v) (five w)) ∧
    ¬Congruent five five' := by
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2' : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro v w
    unfold cosSq
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_eq]
    fin_cases v <;> fin_cases w <;> simp [five, five', h2, h2']
  · rintro ⟨L, h⟩
    choose r hr h using h
    have g : ∀ v w, ⟪five' v, five' w⟫_ℝ = r v * r w * ⟪five v, five w⟫_ℝ := by
      intro v w
      rw [h, h, real_inner_smul_left, real_inner_smul_right, L.inner_map_map, mul_assoc]
    have a1 := g 0 3
    have a2 := g 3 2
    have a3 := g 2 4
    have a4 := g 4 0
    simp only [inner_eq] at a1 a2 a3 a4
    simp [five, five'] at a1 a2 a3 a4
    have p2 : 0 < √(2 : ℝ) := by positivity
    have q : (r 0 * r 3) * (r 3 * r 2) * (r 2 * r 4) * (r 4 * r 0) = (r 0 * r 3 * r 2 * r 4) ^ 2 := by
      ring
    have e : r 2 * r 4 = -1 := by
      apply mul_right_cancel₀ p2.ne'; linarith
    rw [← a1, ← a2, ← a4, e] at q
    nlinarith [sq_nonneg (r 0 * r 3 * r 2 * r 4)]

/-! ### Three orthogonal rays are rigid -/

noncomputable def axes3 : Fin 3 → E := fun i => EuclideanSpace.single i 1

theorem axes_rigid : IsAxes axes3 ∧ (∀ v w, v ≠ w → ∀ r : ℝ, axes3 w ≠ r • axes3 v) ∧
    (∃ _ : NumberField (coordField axes3 axes3),
      NumberField.IsTotallyReal (coordField axes3 axes3)) ∧
    ∀ y : Fin 3 → E, (∀ v, y v ≠ 0) → (∀ v w, v ≠ w → ∀ r : ℝ, y w ≠ r • y v) →
      (∀ v w, ⟪y v, y w⟫_ℝ = 0 ↔ ⟪axes3 v, axes3 w⟫_ℝ = 0) → Congruent axes3 y := by
  have ax : IsAxes axes3 := ⟨fun i => by simp [axes3], fun i j hij => by
    simp [axes3, EuclideanSpace.inner_single_left, hij]⟩
  refine ⟨ax, fun v w hvw r h => ?_, Q_total ?_, fun y y0 _ hy => ?_⟩
  · have := ax.orth v w hvw
    rw [h, real_inner_smul_right, mul_eq_zero, or_iff_left (inner_self_ne_zero.2 (ax.ne_zero v))]
      at this
    exact ax.ne_zero w (by rw [h, this, zero_smul])
  · apply le_antisymm _ (Q_le _)
    refine Subfield.closure_le.2 ?_
    rintro r ⟨v, i, j, hi, hj, rfl⟩
    have e : ∀ i, coord axes3 (axes3 v) i ≠ 0 → i = v := by
      intro i hi; by_contra h; exact hi (by simp [coord, ax.orth v i (Ne.symm h)])
    have h1 := e i hi
    have h2 := e j hj
    subst h1; subst h2
    rw [div_self hi]
    exact Q.one_mem
  · have ay : IsAxes y := ⟨y0, fun i j hij => (hy i j).2 (ax.orth i j hij)⟩
    obtain ⟨B, hB⟩ := ax.basis
    obtain ⟨C, hC⟩ := ay.basis
    refine ⟨B.equiv C (Equiv.refl _), fun v => ⟨‖y v‖, norm_ne_zero_iff.2 (y0 v), ?_⟩⟩
    have : axes3 v = B v := by rw [hB]; simp [axes3]
    rw [this, B.equiv_apply_basis, Equiv.refl_apply, hC, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (y0 v)), one_smul]

end CosineField.Examples
