import FourTests.Spectra

/-! The lemma of section 1 for lists of tests, compactness, and lists with one label. -/

open Matrix

namespace FourTests

theorem compact_SO3 : IsCompact SO3 := by
  have h1 : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset h1 ?_ ?_
  · refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ continuous_const)
    · exact (continuous_id.matrix_transpose).matrix_mul continuous_id
    · exact continuous_id.matrix_det
  · intro R hR i _ j _
    have O : ∑ k, R k j * R k j = 1 := by have := congrFun (congrFun hR.1 j) j; simpa [Matrix.mul_apply] using this
    have : R i j * R i j ≤ 1 := by rw [← O]; exact Finset.single_le_sum (f := fun k => R k j * R k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    constructor <;> nlinarith


theorem averages_nonempty : Averages.Nonempty := ⟨1, subset_convexHull ℝ _ one_mem⟩

variable {ι : Type} [Fintype ι]

/-- The matrix `S` of a combination of tests. -/
def form (T : ι → Test) (p : ι → ℝ) : M3 := fun k i => ∑ j, if (T j).label = i then p j * (T j).x k else 0

theorem mass_form (T : ι → Test) (p : ι → ℝ) (W : M3) (i : Fin 3) : mass (form T p) W i = ∑ j, if (T j).label = i then p j * (T j).score W else 0 := by
  unfold mass form
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (T j).label = i
  · subst h; simp only [if_true, Test.score, dotProduct, Finset.mul_sum, Matrix.col, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp [h]

theorem ip_form (T : ι → Test) (p : ι → ℝ) (W : M3) : ip (form T p) W = ∑ j, p j * (T j).score W := by
  have : ip (form T p) W = ∑ i, mass (form T p) W i := by rw [ip_eq_mass, Fin.sum_univ_three]
  rw [this]; simp only [mass_form]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp

theorem cauchy (x y : Fin 3 → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1)]

/-- The column `sᵢ` is at most as long as the total weight of label `i`. -/
theorem column_le (T : ι → Test) (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) (hx : ∀ j, (T j).x ⬝ᵥ (T j).x = 1) (i : Fin 3) :
    √(mass (form T p) (form T p) i) ≤ ∑ j, if (T j).label = i then p j else 0 := by
  have hm : 0 ≤ ∑ j, if (T j).label = i then p j else 0 := Finset.sum_nonneg fun j _ => by split_ifs; exacts [hp j, le_rfl]
  have h0 : 0 ≤ mass (form T p) (form T p) i := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  set N := √(mass (form T p) (form T p) i) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = mass (form T p) (form T p) i := Real.sq_sqrt h0
  have : N ^ 2 ≤ (∑ j, if (T j).label = i then p j else 0) * N := by
    conv_lhs => rw [hN2, mass_form]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left ?_ (hp j)
      apply le_of_sq_le_sq _ hN0
      have := cauchy (T j).x ((form T p).col i)
      rw [hx j, one_mul] at this
      rw [hN2]; subst h; exact this
    · simp
  by_contra hlt
  push Not at hlt
  nlinarith

/-- **The lemma of section 1.** -/
theorem exposedFace : ExposedFace := by
  intro ι _ T p hx ⟨j₁, j₂, hj⟩ hp W hW hs hmax
  obtain ⟨R₀, hR₀, hR⟩ := compact_SO3.exists_isMaxOn ⟨1, one_mem⟩ (f := ip (form T p)) (by unfold ip; fun_prop)
  have hmax' : ∀ U ∈ Averages, ip (form T p) U ≤ ip (form T p) W := fun U hU => by rw [ip_form, ip_form]; exact hmax U hU
  have eR : ip (form T p) W = ip (form T p) R₀ := by
    refine le_antisymm (face (A := Set.univ) convex_univ (fun R h => ⟨hR h, fun _ => trivial⟩) W hW).1 (hmax' R₀ (subset_convexHull ℝ _ hR₀))
  have hR₀' := transpose_mem hR₀
  have hRR : R₀ * R₀ᵀ = 1 := by simpa using hR₀'.1
  have move : ∀ U, ip (R₀ᵀ * form T p) U = ip (form T p) (R₀ * U) := fun U => ip_left _ _ _
  have mass1 : ∀ i, mass (R₀ᵀ * form T p) (R₀ᵀ * form T p) i = mass (form T p) (form T p) i := fun i => mass_mul hR₀' _ _ i
  have mass2 : ∀ i, mass (R₀ᵀ * form T p) (R₀ᵀ * W) i = mass (form T p) W i := fun i => mass_mul hR₀' _ _ i
  have weak : ∀ i, c * √(mass (form T p) (form T p) i) ≤ mass (form T p) W i := fun i => by
    refine (mul_le_mul_of_nonneg_left (column_le T p (fun j => (hp j).le) hx i) c_pos.le).trans ?_
    rw [mass_form, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hs j).le (hp j).le
    · simp
  have strict : ∀ j, c * √(mass (form T p) (form T p) (T j).label) < mass (form T p) W (T j).label := fun j => by
    refine (mul_le_mul_of_nonneg_left (column_le T p (fun j => (hp j).le) hx _) c_pos.le).trans_lt ?_
    rw [mass_form, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · split_ifs
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hs _).le (hp _).le
      · simp
    · simp only [if_true]; rw [mul_comm]; exact mul_lt_mul_of_pos_left (hs j) (hp j)
  have key := exposed_one (S := R₀ᵀ * form T p) (W := R₀ᵀ * W) (fun R h => by rw [move, move, Matrix.mul_one]; exact hR (mul_mem hR₀ h)) (mul_average hR₀' hW)
    (by rw [move, move, ← Matrix.mul_assoc, hRR, Matrix.one_mul, Matrix.mul_one, eR]) (fun i => by rw [mass1, mass2]; exact weak i) hj
    (by rw [mass1, mass2]; exact strict j₁) (by rw [mass1, mass2]; exact strict j₂)
  have uniq : ∀ U ∈ Averages, ip (form T p) U = ip (form T p) W → U = R₀ := fun U hU eU => by
    have := key (R₀ᵀ * U) (mul_average hR₀' hU) (by rw [move, move, ← Matrix.mul_assoc, hRR, Matrix.one_mul, Matrix.mul_one, eU, eR])
    calc U = R₀ * (R₀ᵀ * U) := by rw [← Matrix.mul_assoc, hRR, Matrix.one_mul]
      _ = R₀ := by rw [this, Matrix.mul_one]
  have eW := uniq W hW rfl
  exact ⟨eW ▸ hR₀, fun U hU e => by rw [uniq U hU (by rw [ip_form, ip_form]; exact e), ← eW]⟩

omit [Fintype ι] in
/-- One label: normalise the column of the average and complete it to a frame (any thresholds `≥ 0`). -/
theorem one_label {T : ι → Test} (ht : ∀ j, 0 ≤ (T j).t) (h1 : ¬ TwoLabels T) {W : M3} (hW : W ∈ Averages) (hp : Passes T W) :
    ∃ R ∈ SO3, Passes T R := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨j₀⟩⟩
  · exact ⟨1, one_mem, fun j => h.elim j⟩
  have hl : ∀ j, (T j).label = (T j₀).label := fun j => by by_contra hn; exact h1 ⟨_, _, hn⟩
  set i := (T j₀).label
  set y := W.col i with hy
  have le1 : y ⬝ᵥ y ≤ 1 := by
    have := contraction hW (Pi.single i 1)
    simpa [Matrix.mulVec_single_one, hy] using this
  have pos : ∀ j, (T j).t < (T j).x ⬝ᵥ y := fun j => by have := hp j; unfold Test.score at this; rwa [hl j] at this
  have h0 : 0 ≤ y ⬝ᵥ y := by simp only [dotProduct]; exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hyy : 0 < y ⬝ᵥ y := by
    refine lt_of_le_of_ne h0 fun e => ?_
    have c := cauchy (T j₀).x y
    rw [← e, mul_zero] at c
    nlinarith [pos j₀, ht j₀]
  have hr := Real.sqrt_pos.2 hyy
  have hr2 : √(y ⬝ᵥ y) * √(y ⬝ᵥ y) = y ⬝ᵥ y := Real.mul_self_sqrt h0
  have hr1 : √(y ⬝ᵥ y) ≤ 1 := by nlinarith [Real.sqrt_nonneg (y ⬝ᵥ y)]
  obtain ⟨R, hR, hc⟩ := exists_col i (y := (√(y ⬝ᵥ y))⁻¹ • y) (by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, hr2, inv_mul_cancel₀ hyy.ne'])
  refine ⟨R, hR, fun j => ?_⟩
  unfold Test.score; rw [hl j, hc, dotProduct_smul, smul_eq_mul]
  have p := pos j; have t0 := ht j
  refine p.trans_le ?_
  have : 1 ≤ (√(y ⬝ᵥ y))⁻¹ := (one_le_inv₀ hr).2 hr1
  nlinarith

end FourTests
