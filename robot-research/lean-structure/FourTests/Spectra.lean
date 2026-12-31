import FourTests.Exposed

/-! The averages of frames are the images of the positive semidefinite 4 × 4 matrices of trace one; compactness. -/

open Matrix

namespace FourTests

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The linear map with `rotL (q qᵀ) = rot q`. -/
def rotL (Z : M4) : M3 :=
  !![Z 3 3 + Z 0 0 - Z 1 1 - Z 2 2, 2 * (Z 0 1 - Z 3 2), 2 * (Z 0 2 + Z 3 1);
     2 * (Z 0 1 + Z 3 2), Z 3 3 - Z 0 0 + Z 1 1 - Z 2 2, 2 * (Z 1 2 - Z 3 0);
     2 * (Z 0 2 - Z 3 1), 2 * (Z 1 2 + Z 3 0), Z 3 3 - Z 0 0 - Z 1 1 + Z 2 2]

theorem rotL_vec (q : Fin 4 → ℝ) : rotL (vecMulVec q q) = rot q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotL, rot, vecMulVec_apply] <;> ring

theorem rotL_comb (Y Z : M4) (a b : ℝ) : rotL (a • Y + b • Z) = a • rotL Y + b • rotL Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotL] <;> ring

theorem psd_vec (q : Fin 4 → ℝ) : (vecMulVec q q).PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star q
  simpa using this

open scoped MatrixOrder ComplexOrder in
theorem gram {Z : M4} (h : Z.PosSemidef) : ∃ B : M4, Z = Bᵀ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨B, by rw [hB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

/-- The mixture given by the rows of a matrix. -/
def mix (B : M4) : M3 := ∑ k, rot (B k)

theorem mix_eq (B : M4) : mix B = rotL (Bᵀ * B) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mix, rotL, rot, Matrix.mul_apply, Fin.sum_univ_four, Matrix.sum_apply] <;> ring

theorem trace_len (B : M4) : (Bᵀ * B).trace = ∑ k, len (B k) := by
  simp [Matrix.trace, len, Matrix.mul_apply, Fin.sum_univ_four]; ring

theorem mix_mem {B : M4} (h : ∑ k, len (B k) = 1) : mix B ∈ Averages := by
  have h0 : ∀ q : Fin 4 → ℝ, 0 ≤ len q := fun q => by unfold len; positivity
  have : ∀ k, ∃ R ∈ SO3, rot (B k) = len (B k) • R := fun k => by
    by_cases hq : B k = 0
    · exact ⟨1, one_mem, by rw [hq]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot, len]⟩
    · exact ⟨_, rot_div hq, by rw [smul_smul, mul_inv_cancel₀ (len_pos hq).ne', one_smul]⟩
  choose R hR e using this
  unfold mix; simp only [e]
  exact (convex_convexHull ℝ SO3).sum_mem (fun k _ => h0 _) h (fun k _ => subset_convexHull ℝ _ (hR k))

/-- **The spectrahedron**: averages of frames = images of the positive semidefinite matrices of trace one. -/
theorem averages_iff (W : M3) : W ∈ Averages ↔ ∃ Z : M4, Z.PosSemidef ∧ Z.trace = 1 ∧ rotL Z = W := by
  constructor
  · intro h
    have hc : Convex ℝ {W : M3 | ∃ Z : M4, Z.PosSemidef ∧ Z.trace = 1 ∧ rotL Z = W} := by
      rintro _ ⟨Y, hY, tY, rfl⟩ _ ⟨Z, hZ, tZ, rfl⟩ a b ha hb hab
      exact ⟨a • Y + b • Z, (hY.smul ha).add (hZ.smul hb), by simp [tY, tZ, hab], rotL_comb _ _ _ _⟩
    refine averages_ind hc (fun R hR => ?_) h
    obtain ⟨q, hq, rfl⟩ := exists_quat hR
    exact ⟨_, psd_vec q, by rw [← hq]; simp [Matrix.trace, vecMulVec_apply, len, Fin.sum_univ_four]; ring, rotL_vec q⟩
  · rintro ⟨Z, hZ, tZ, rfl⟩
    obtain ⟨B, rfl⟩ := gram hZ
    rw [← mix_eq]; exact mix_mem (by rw [← trace_len, tZ])

theorem compact_averages : IsCompact Averages := by
  have h1 : IsCompact (Set.univ.pi fun _ : Fin 4 => Set.univ.pi fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsCompact {B : M4 | ∑ k, len (B k) = 1} := by
    refine IsCompact.of_isClosed_subset h1 (isClosed_eq (by unfold len; fun_prop) continuous_const) ?_
    intro B hB i _ j _
    have hB' : ∑ k, len (B k) = 1 := hB
    have a1 : len (B i) ≤ 1 := by
      rw [← hB']; exact Finset.single_le_sum (f := fun k => len (B k)) (fun k _ => by unfold len; positivity) (Finset.mem_univ i)
    have a2 : B i j ^ 2 ≤ len (B i) := by
      unfold len; fin_cases j <;> simp <;> nlinarith [sq_nonneg (B i 0), sq_nonneg (B i 1), sq_nonneg (B i 2), sq_nonneg (B i 3)]
    constructor <;> nlinarith
  have : Averages = mix '' {B : M4 | ∑ k, len (B k) = 1} := by
    ext W; constructor
    · intro h
      obtain ⟨Z, hZ, tZ, rfl⟩ := (averages_iff W).1 h
      obtain ⟨B, rfl⟩ := gram hZ
      exact ⟨B, by rw [Set.mem_setOf_eq, ← trace_len, tZ], mix_eq B⟩
    · rintro ⟨B, hB, rfl⟩; exact mix_mem hB
  rw [this]
  refine h2.image ?_
  unfold mix
  refine continuous_finsetSum _ fun k _ => continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [rot] <;> fun_prop

end FourTests
