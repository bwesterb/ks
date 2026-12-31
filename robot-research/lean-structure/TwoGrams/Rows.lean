import TwoGrams.Twist

/-! # Ranks and tests: `xᵀ A y = c` on every row -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares RamseyTest

namespace TwoGrams

section
variable {L κ : Type*} [Fintype L] [Fintype κ]

theorem rank_gram (M : Matrix L κ ℝ) : (M * M.transpose).rank = M.rank := by
  have := Matrix.rank_transpose_mul_self M.transpose
  rwa [Matrix.transpose_transpose, Matrix.rank_transpose] at this

/-- Independent columns. -/
theorem rank_of_inj [DecidableEq κ] (M : Matrix L κ ℝ) (h : ∀ u, M.mulVec u = 0 → u = 0) : M.rank = Fintype.card κ := by
  have i : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.2 fun u hu => h u hu
  have := M.mulVecLin.finrank_range_add_finrank_ker
  rw [i, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at this
  exact this

end

variable {L : Type*} (X Y : L → E)

/-- The rows `x yᵀ`, nine entries. -/
def rows9 : Matrix L (Fin 3 × Fin 3) ℝ := Matrix.of fun l q => X l q.1 * Y l q.2

/-- The rows `x yᵀ` with a constant coordinate, ten entries. -/
def rows10 : Matrix L (Option (Fin 3 × Fin 3)) ℝ := Matrix.of fun l q => q.elim 1 fun q => X l q.1 * Y l q.2

theorem product_eq : product X Y = rows9 X Y * (rows9 X Y).transpose := by
  ext k l
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [product, rows9, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_three, inner_eq]; ring

theorem ones_add_eq : ones L + product X Y = rows10 X Y * (rows10 X Y).transpose := by
  ext k l
  rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [product, ones, rows10, Matrix.add_apply, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_three, inner_eq, Option.elim]; ring

/-- The linear map `Aᵀ`. -/
noncomputable def transposed (A : Fin 3 × Fin 3 → ℝ) : E →ₗ[ℝ] E where
  toFun p := !₂[∑ i, p i * A (i, 0), ∑ i, p i * A (i, 1), ∑ i, p i * A (i, 2)]
  map_add' p q := by ext j; fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
  map_smul' r p := by ext j; fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

theorem transposed_inner (A : Fin 3 × Fin 3 → ℝ) (p q : E) : ⟪transposed A p, q⟫_ℝ = ∑ k, p k.1 * q k.2 * A k := by
  rw [Fintype.sum_prod_type, inner_eq]; simp [transposed, Fin.sum_univ_three]; ring

theorem transposed_zero {A : Fin 3 × Fin 3 → ℝ} (h : transposed A = 0) : A = 0 := by
  funext ⟨i, j⟩
  have := transposed_inner A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [h, LinearMap.zero_apply, inner_zero_left, Fintype.sum_prod_type] at this
  simpa [PiLp.single_apply, Finset.sum_ite_eq, ite_and, eq_comm] using this.symm

/-- Every linear map is one. -/
theorem exists_transposed (α : E →ₗ[ℝ] E) : ∃ A, transposed A = α := by
  refine ⟨fun k => α (EuclideanSpace.single k.1 1) k.2, LinearMap.ext fun p => ?_⟩
  have e : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 + p 2 • EuclideanSpace.single 2 1 := by ext i; fin_cases i <;> simp
  conv_rhs => rw [e]
  ext j; fin_cases j <;> simp [transposed, Fin.sum_univ_three]

variable {X Y}

/-- **Equation (2) of 078b**: the ranks are nine and ten if and only if no pair `(A, c)`, not both zero, has `xᵀ A y = c` on all rows. -/
theorem fullRank_iff [Fintype L] : FullRank X Y ↔ ∀ (α : E →ₗ[ℝ] E) (c : ℝ), (∀ l, ⟪α (X l), Y l⟫_ℝ = c) → α = 0 ∧ c = 0 := by
  classical
  constructor
  · rintro ⟨-, h⟩ α c k
    obtain ⟨A, rfl⟩ := exists_transposed α
    rw [ones_add_eq, rank_gram] at h
    have n := (rows10 X Y).mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℝ (LinearMap.range (rows10 X Y).mulVecLin) = 10 from h, Module.finrank_fintype_fun_eq_card, show Fintype.card (Option (Fin 3 × Fin 3)) = 10 from rfl] at n
    have ker := Submodule.finrank_eq_zero.1 (Nat.add_left_cancel (n.trans (Nat.add_zero _).symm))
    let u : Option (Fin 3 × Fin 3) → ℝ := fun o => o.elim (-c) A
    have hu : u = 0 := LinearMap.ker_eq_bot'.1 ker u (by
      funext l
      have := k l
      rw [transposed_inner] at this
      change ∑ o, rows10 X Y l o * u o = 0
      rw [Fintype.sum_option]
      change 1 * -c + ∑ q, X l q.1 * Y l q.2 * A q = 0
      rw [this]; ring)
    refine ⟨?_, by have := congrFun hu none; exact neg_eq_zero.1 this⟩
    rw [show A = 0 from funext fun q => congrFun hu (some q)]
    ext p j; fin_cases j <;> simp [transposed]
  · intro h
    constructor
    · rw [product_eq, rank_gram, rank_of_inj]; · rfl
      intro A hA
      refine transposed_zero (h _ 0 fun l => ?_).1
      rw [transposed_inner]; exact congrFun hA l
    · rw [ones_add_eq, rank_gram, rank_of_inj]; · rfl
      intro u hu
      obtain ⟨h1, h2⟩ := h (transposed fun q => u (some q)) (-u none) fun l => by
        have := congrFun hu l
        change ∑ o, rows10 X Y l o * u o = 0 at this
        rw [Fintype.sum_option] at this
        change 1 * u none + ∑ q, X l q.1 * Y l q.2 * u (some q) = 0 at this
        rw [transposed_inner]; linarith
      funext o
      cases o with
      | none => exact neg_eq_zero.1 h2
      | some q => exact congrFun (transposed_zero h1) q

/-- The tests on a paired list. -/
theorem Enlarged.tests {I : Type*} {r : I → I → Prop} {x y : I → E} (h : Enlarged r x y X Y) {α : E →ₗ[ℝ] E} {c : ℝ} (k : ∀ l, ⟪α (X l), Y l⟫_ℝ = c) :
    (∀ i, ⟪α (x i), y i⟫_ℝ = c) ∧ ∀ i j, r i j → ⟪α (x i), y j⟫_ℝ + ⟪α (x j), y i⟫_ℝ = 0 := by
  have ray : ∀ i, ⟪α (x i), y i⟫_ℝ = c := fun i => by obtain ⟨l, h1, h2⟩ := h.ray i; rw [← h1, ← h2, k]
  refine ⟨ray, fun i j ij => ?_⟩
  obtain ⟨l, s, hs, e⟩ := h.bisector i j ij
  have q : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have s2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have s0 : s ≠ 0 := by rintro rfl; norm_num at s2
  have gen : ∀ i j, X l = (√2)⁻¹ • (x i + s • x j) → Y l = (√2)⁻¹ • (y i + s • y j) → ⟪α (x i), y j⟫_ℝ + ⟪α (x j), y i⟫_ℝ = 0 := fun i j e1 e2 => by
    have t := k l
    rw [e1, e2, map_smul, map_add, map_smul] at t
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, ray] at t
    refine mul_left_cancel₀ s0 ?_
    linear_combination 2 * t - 2 * (c + s * (⟪α (x i), y j⟫_ℝ + ⟪α (x j), y i⟫_ℝ) + s * s * c) * q - c * s2
  rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact gen i j e1 e2
  · rw [add_comm]; exact gen j i e1 e2

end TwoGrams
