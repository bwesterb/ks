import RealEmbeddings.Single
import RealEmbeddings.Metric
import Fields.Main
import Mathlib.RepresentationTheory.Character
import Mathlib.FieldTheory.Extension
import Mathlib.Algebra.Order.Group.End

/-! # Rigidity with labels fixed (049d, section 3) -/

open scoped InnerProductSpace
open TriangleRules CosineField Polynomial

namespace RealEmbeddings

variable {V : Type} {x : V → E}

theorem cosField_congr {x x' : V → E} (h : Congruent x x') : cosField x' = cosField x := by
  simp only [cosField, h.cosSq]

/-! ### The field of a rigid system -/

/-- **The field of a rigid finite system is a number field.** -/
theorem Rigid.numberField [Finite V] (hx : IsKS x) (hr : Rigid x) : NumberField (cosField x) := by
  obtain ⟨x', h, alg⟩ := algebraic_placement hx.ne_zero hx.not_parallel
  have := numberField_of_algebraic alg
  rwa [cosField_congr (hr x' h)] at this

/-- **It has exactly one real embedding.** -/
theorem Rigid.unique_embedding (hx : IsKS x) (hr : Rigid x) (σ : cosField x →+* ℝ) :
    σ = (cosField x).subtype := by
  obtain ⟨x', h, i⟩ := exists_image hx σ
  exact (image_injective (isImage_subtype x) i (hr x' h)).symm

/-- A subfield of the reals with one real embedding that is a number field has odd degree. -/
theorem odd_of_unique {K : Subfield ℝ} [NumberField K] (h : ∀ σ : K →+* ℝ, σ = K.subtype) :
    Odd (Module.finrank ℚ K) := by
  classical
  have c : Fintype.card {φ : K →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨(algebraMap ℝ ℂ).comp K.subtype, ?_⟩, ?_⟩
    · rw [NumberField.ComplexEmbedding.isReal_iff]
      ext a; simp [NumberField.ComplexEmbedding.conjugate]
    · rintro ⟨φ, hφ⟩
      apply Subtype.ext
      ext a
      have := NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hφ a
      rw [h hφ.embedding] at this
      exact this.symm
  rw [NumberField.InfinitePlace.card_real_embeddings] at c
  rw [← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank, c]
  exact ⟨_, add_comm _ _⟩

theorem Rigid.odd_degree [Finite V] (hx : IsKS x) (hr : Rigid x) : Odd (Module.finrank ℚ (cosField x)) := by
  haveI := hr.numberField hx
  exact odd_of_unique (hr.unique_embedding hx)

/-- **Every element of `F`, in particular every measured squared cosine, has only one real conjugate.** -/
theorem Rigid.one_conjugate [Finite V] (hx : IsKS x) (hr : Rigid x) {c : ℝ} (hc : c ∈ cosField x) :
    IsAlgebraic ℚ c ∧ ∀ r : ℝ, aeval r (minpoly ℚ c) = 0 → r = c := by
  haveI := hr.numberField hx
  have alg : IsAlgebraic ℚ c :=
    (Algebra.IsAlgebraic.isAlgebraic (⟨c, hc⟩ : cosField x)).algHom (cosField x).subtype.toRatAlgHom
  refine ⟨alg, fun r h => ?_⟩
  obtain ⟨τ, hτ⟩ := embed_conj alg h
  have le : Subfield.closure ({c} : Set ℝ) ≤ cosField x := Subfield.closure_le.2 (Set.singleton_subset_iff.2 hc)
  letI : Algebra (Subfield.closure ({c} : Set ℝ)) (cosField x) := (Subfield.inclusion le).toAlgebra
  have mul := Module.finrank_mul_finrank ℚ (Subfield.closure ({c} : Set ℝ)) (cosField x)
  have od := hr.odd_degree hx
  rw [← mul] at od
  obtain ⟨σ, hσ⟩ := extends_of_odd (Nat.odd_mul.1 od).2 τ
  rw [hr.unique_embedding hx σ] at hσ
  rw [← hτ, ← hσ]; rfl

/-- **No nonrational totally real number belongs to `F`.** -/
theorem Rigid.rational_of_real_conjugates [Finite V] (hx : IsKS x) (hr : Rigid x) {c : ℝ} (hc : c ∈ cosField x)
    (h : ∀ z : ℂ, aeval z (minpoly ℚ c) = 0 → z.im = 0) : ∃ q : ℚ, (q : ℝ) = c := by
  classical
  obtain ⟨alg, one⟩ := hr.one_conjugate hx hc
  have sep : (minpoly ℚ c).Separable := (minpoly.irreducible alg.isIntegral).separable
  have card := card_rootSet_eq_natDegree (K := ℂ) sep (IsAlgClosed.splits _)
  have le : Fintype.card ((minpoly ℚ c).rootSet ℂ) ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    have all : ∀ a : (minpoly ℚ c).rootSet ℂ, (a : ℂ) = c := fun a => by
      have hz := (mem_rootSet.1 a.2).2
      have re : ((a : ℂ).re : ℂ) = a := Complex.ext (by simp) (by simp [h _ hz])
      rw [← re] at hz ⊢
      have : aeval ((a : ℂ).re) (minpoly ℚ c) = 0 := by
        have e := aeval_algHom_apply (Complex.ofRealHom.toRatAlgHom) (a : ℂ).re (minpoly ℚ c)
        have e' : ((aeval ((a : ℂ).re) (minpoly ℚ c) : ℝ) : ℂ) = 0 := e.symm.trans hz
        exact_mod_cast e'
      rw [one _ this]
    exact fun a b => Subtype.ext ((all a).trans (all b).symm)
  have d : (minpoly ℚ c).natDegree = 1 := le_antisymm (card ▸ le) (minpoly.natDegree_pos alg.isIntegral)
  obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.1 d
  exact ⟨q, by rw [← hq]; simp⟩

/-- **Rigid and `F` totally real: whole-number coordinates after a rotation.**  Nothing is assumed about the
coordinate field. -/
theorem Rigid.integer_coordinates [Finite V] (hx : IsKS x) (hr : Rigid x)
    (tr : ∀ c ∈ cosField x, ∀ z : ℂ, aeval z (minpoly ℚ c) = 0 → z.im = 0) :
    (∀ v w, ∃ q : ℚ, (q : ℝ) = cosSq (x v) (x w)) ∧ ∃ z : V → Fin 3 → ℤ, Fields.IntegerCoordinates x z := by
  have rat : ∀ c ∈ cosField x, ∃ q : ℚ, (q : ℝ) = c := fun c hc => hr.rational_of_real_conjugates hx hc (tr c hc)
  refine ⟨fun v w => rat _ (cosSq_mem x v w), Fields.rational_system hx fun a l => rat _ ?_⟩
  rw [← cosField_eq_invariants hx]; exact Subfield.subset_closure ⟨a, l, rfl⟩

/-! ### Rotations of finite order -/

/-- The matrix of an isometry with determinant 1. -/
theorem complex_root {M : Matrix (Fin 3) (Fin 3) ℝ} (h1 : M.transpose * M = 1) (hd : M.det = 1) {n : ℕ}
    (hn : M ^ n = 1) : ∃ z : ℂ, z ≠ 0 ∧ z ^ n = 1 ∧ (M.trace : ℂ) = 1 + z + z⁻¹ := by
  -- a root of `X² - (t-1) X + 1`
  set t := M.trace with ht
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ 2 - C ((t : ℂ) - 1) * X + 1 : ℂ[X]) (by
    have : (X ^ 2 - C ((t : ℂ) - 1) * X + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
    intro h
    rw [Polynomial.degree_eq_natDegree (by intro e; rw [e] at this; simp at this), this] at h
    exact absurd h (by decide))
  have hz' : z ^ 2 - ((t : ℂ) - 1) * z + 1 = 0 := by simpa [IsRoot] using hz
  have z0 : z ≠ 0 := by rintro rfl; simp at hz'
  -- cofactors
  have ad : M.adjugate = M.transpose := by
    have h2 : M.transpose * (M * M.adjugate) = M.transpose := by rw [Matrix.mul_adjugate, hd, one_smul, Matrix.mul_one]
    rwa [← Matrix.mul_assoc, h1, Matrix.one_mul] at h2
  rw [Matrix.adjugate_fin_three] at ad
  have a0 := congrFun (congrFun ad 0) 0
  have a1 := congrFun (congrFun ad 1) 1
  have a2 := congrFun (congrFun ad 2) 2
  simp [Matrix.transpose_apply] at a0 a1 a2
  have d := hd
  rw [Matrix.det_fin_three] at d
  have tr : t = M 0 0 + M 1 1 + M 2 2 := Matrix.trace_fin_three M
  -- `z` is an eigenvalue
  let N : Matrix (Fin 3) (Fin 3) ℂ := M.map Complex.ofRealHom
  have dz : (N - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 := by
    have b0 : (M 1 1 : ℂ) * M 2 2 - M 1 2 * M 2 1 = M 0 0 := by exact_mod_cast a0
    have b1 : (M 0 0 : ℂ) * M 2 2 - M 0 2 * M 2 0 = M 1 1 := by exact_mod_cast a1
    have b2 : (M 0 0 : ℂ) * M 1 1 - M 0 1 * M 1 0 = M 2 2 := by exact_mod_cast a2
    have b3 : (M 0 0 : ℂ) * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
      M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 = 1 := by exact_mod_cast d
    have b4 : (t : ℂ) = M 0 0 + M 1 1 + M 2 2 := by exact_mod_cast tr
    rw [b4] at hz'
    rw [Matrix.det_fin_three]
    simp [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    linear_combination b3 - z * b0 - z * b1 - z * b2 + (1 - z) * hz'
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 dz
  have ev : N.mulVec v = z • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv; exact hv
  have pw : ∀ k : ℕ, (N ^ k).mulVec v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, ev, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have Nn : N ^ n = 1 := by
    have : N ^ n = (M ^ n).map Complex.ofRealHom := (Matrix.map_pow M Complex.ofRealHom n).symm
    rw [this, hn]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have p := pw n
  rw [Nn, Matrix.one_mulVec] at p
  refine ⟨z, z0, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
    have := congrFun p i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hi (by rw [← this, one_mul])
  · field_simp; linear_combination -hz'

/-- The sum of a root of unity, its inverse and 1 has only real conjugates. -/
theorem real_conjugates {t : ℝ} {z : ℂ} (z0 : z ≠ 0) {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) (e : (t : ℂ) = 1 + z + z⁻¹)
    {w : ℂ} (hw : aeval w (minpoly ℚ t) = 0) : w.im = 0 := by
  let A := algebraicClosure ℚ ℂ
  have zA : z ∈ A := mem_algebraicClosure_iff.2
    (IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)).isAlgebraic
  let ζ : A := ⟨z, zA⟩
  let c : A := 1 + ζ + ζ⁻¹
  have mc : minpoly ℚ c = minpoly ℚ t := by
    have h1 : minpoly ℚ (A.val c) = minpoly ℚ c := minpoly.algHom_eq A.val A.val.injective c
    have h2 : minpoly ℚ (Complex.ofRealHom.toRatAlgHom t) = minpoly ℚ t :=
      minpoly.algHom_eq _ Complex.ofRealHom.injective t
    rw [← h1, ← h2]
    congr 1
    exact e.symm
  obtain ⟨ψ, hψ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := ℚ) (E := A) (K := ℂ)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) (x := c) (y := w) (by rw [mc]; exact hw)
  have p : (ψ ζ) ^ n = 1 := by rw [← map_pow, show ζ ^ n = 1 from Subtype.ext h, map_one]
  have a1 : ‖ψ ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one p hn.ne'
  rw [← hψ]
  show (ψ (1 + ζ + ζ⁻¹)).im = 0
  rw [map_add, map_add, map_one, map_inv₀, Complex.inv_def, Complex.normSq_eq_norm_sq, a1]
  simp

/-! ### The trace of a rotation that permutes the rays -/

/-- `R` is a rotation that takes the line of `v` to the line of `g v`. -/
structure Turns (x : V → E) (g : V → V) (R : E ≃ₗᵢ[ℝ] E) : Prop where
  det : LinearMap.det (R : E →ₗ[ℝ] E) = 1
  lines : ∀ v, ∃ r : ℝ, r ≠ 0 ∧ x (g v) = r • R (x v)

/-- The matrix in an orthonormal basis. -/
theorem matrix_facts (f : OrthonormalBasis (Fin 3) ℝ E) (R : E ≃ₗᵢ[ℝ] E) :
    let M := LinearMap.toMatrix f.toBasis f.toBasis (R : E →ₗ[ℝ] E)
    (∀ i j, M i j = ⟪f i, R (f j)⟫_ℝ) ∧ M.transpose * M = 1 ∧ M.det = LinearMap.det (R : E →ₗ[ℝ] E) ∧
      M.trace = LinearMap.trace ℝ E (R : E →ₗ[ℝ] E) := by
  intro M
  have e : ∀ i j, M i j = ⟪f i, R (f j)⟫_ℝ := fun i j => by
    simp only [M, LinearMap.toMatrix_apply]; simp [OrthonormalBasis.repr_apply_apply]
  refine ⟨e, ?_, LinearMap.det_toMatrix _ _, (LinearMap.trace_eq_matrix_trace ℝ f.toBasis _).symm⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, e]
  have := f.sum_inner_mul_inner (R (f i)) (R (f j))
  simp only [real_inner_comm] at this
  rw [LinearIsometryEquiv.inner_map_map, orthonormal_iff_ite.1 f.orthonormal] at this
  rw [Matrix.one_apply, ← this]

/-- **The trace of a rotation that permutes the rays of a system lies in `F`.**  Rigidity is not used. -/
theorem Turns.trace_mem (hx : IsKS x) {g : V → V} {R : E ≃ₗᵢ[ℝ] E} (h : Turns x g R) :
    LinearMap.trace ℝ E (R : E →ₗ[ℝ] E) ∈ cosField x := by
  obtain ⟨b, hb⟩ := exists_base hx
  obtain ⟨u, hu⟩ := exists_interior hx hb
  obtain ⟨l, hl, hF⟩ := scaled hx
  set F := cosField x
  obtain ⟨hd, hr⟩ := h
  choose r r0 hr using hr
  let z : V → E := fun v => l v • x v
  have zz : ∀ v w, ⟪z v, z w⟫_ℝ ∈ F := fun v w => by
    rw [show ⟪z v, z w⟫_ℝ = l v * l w * ⟪x v, x w⟫_ℝ by
      simp only [z, real_inner_smul_left, real_inner_smul_right]; ring]
    exact hF v w
  let s : V → ℝ := fun v => l v / (r v * l (g v))
  have s0 : ∀ v, s v ≠ 0 := fun v => div_ne_zero (hl v) (mul_ne_zero (r0 v) (hl _))
  have Rz : ∀ v, R (z v) = s v • z (g v) := fun v => by
    simp only [z, s, map_smul]
    rw [hr v, smul_smul, smul_smul]; congr 1
    have := r0 v; have := hl (g v); field_simp
  have pr : ∀ v w, s v * s w * ⟪z (g v), z (g w)⟫_ℝ = ⟪z v, z w⟫_ℝ := fun v w => by
    have := R.inner_map_map (z v) (z w)
    rw [Rz, Rz, real_inner_smul_left, real_inner_smul_right] at this; linear_combination this
  have prF : ∀ v w, ⟪z v, z w⟫_ℝ ≠ 0 → s v * s w ∈ F := fun v w n => by
    have n' : ⟪z (g v), z (g w)⟫_ℝ ≠ 0 := fun e => n (by rw [← pr, e, mul_zero])
    rw [eq_div_of_mul_eq n' (pr v w)]; exact F.div_mem (zz _ _) (zz _ _)
  have z0 : ∀ v, z v ≠ 0 := fun v => smul_ne_zero (hl v) (hx.ne_zero v)
  have p : ∀ i, s (b i) * s u ∈ F := fun i => prF _ _ fun e => hu i (by
    simp only [z, real_inner_smul_left, real_inner_smul_right] at e
    have := (mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (hl _))).resolve_left (hl _)
    rw [coord, real_inner_comm]; show ⟪x (b i), x u⟫_ℝ / _ = 0; rw [this, zero_div])
  have q2 : s u * s u ∈ F := prF u u (inner_self_ne_zero.2 (z0 u))
  -- an orthonormal basis along the base
  have ax : IsAxes fun i => z (b i) := ⟨fun i => z0 _, fun i j hij => by
    simp only [z, real_inner_smul_left, real_inner_smul_right]
    rw [show ⟪x (b i), x (b j)⟫_ℝ = 0 from hb.orth i j hij]; ring⟩
  obtain ⟨f, hf⟩ := ax.basis
  obtain ⟨M1, -, M3, M4⟩ := matrix_facts f R
  set M := LinearMap.toMatrix f.toBasis f.toBasis (R : E →ₗ[ℝ] E)
  let c : Fin 3 → ℝ := fun i => ‖z (b i)‖
  have c0 : ∀ i, c i ≠ 0 := fun i => norm_ne_zero_iff.2 (z0 _)
  have c2 : ∀ i, c i * c i ∈ F := fun i => by
    have := zz (b i) (b i); rwa [real_inner_self_eq_norm_sq, sq] at this
  let N : Fin 3 → Fin 3 → ℝ := fun i j => ⟪z (b i), z (g (b j))⟫_ℝ
  have NF : ∀ i j, N i j ∈ F := fun i j => zz _ _
  have Me : ∀ i j, M i j = s (b j) * N i j / (c i * c j) := fun i j => by
    rw [M1, hf, hf, map_smul, Rz, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    have := c0 i; have := c0 j
    show (c i)⁻¹ * ((c j)⁻¹ * (s (b j) * N i j)) = _
    field_simp
  -- the determinant puts the product of the three factors in `F`
  have pF : s (b 0) * s (b 1) * s (b 2) ∈ F := by
    have d := M3.trans hd
    rw [Matrix.det_fin_three] at d
    set D := N 0 0 * N 1 1 * N 2 2 - N 0 0 * N 1 2 * N 2 1 - N 0 1 * N 1 0 * N 2 2 + N 0 1 * N 1 2 * N 2 0 +
      N 0 2 * N 1 0 * N 2 1 - N 0 2 * N 1 1 * N 2 0
    have DF : D ∈ F := by
      have m := fun i j k i' j' k' => F.mul_mem (F.mul_mem (NF i i') (NF j j')) (NF k k')
      exact F.sub_mem (F.add_mem (F.add_mem (F.sub_mem (F.sub_mem (m _ _ _ _ _ _) (m _ _ _ _ _ _)) (m _ _ _ _ _ _))
        (m _ _ _ _ _ _)) (m _ _ _ _ _ _)) (m _ _ _ _ _ _)
    have e : s (b 0) * s (b 1) * s (b 2) * D = c 0 * c 0 * (c 1 * c 1) * (c 2 * c 2) := by
      simp only [Me] at d
      have := c0 0; have := c0 1; have := c0 2
      field_simp at d
      simp only [D]
      linear_combination d
    have D0 : D ≠ 0 := fun h => by
      rw [h, mul_zero] at e
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (c0 0) (c0 0)) (mul_ne_zero (c0 1) (c0 1)))
        (mul_ne_zero (c0 2) (c0 2)) e.symm
    rw [eq_div_of_mul_eq D0 e]
    exact F.div_mem (F.mul_mem (F.mul_mem (c2 0) (c2 1)) (c2 2)) DF
  have uF : s u ∈ F := by
    have := s0 u; have := s0 (b 0); have := s0 (b 1); have := s0 (b 2)
    have e : s u = s (b 0) * s u * (s (b 1) * s u) * (s (b 2) * s u) / (s (b 0) * s (b 1) * s (b 2)) / (s u * s u) := by
      field_simp
    rw [e]
    exact F.div_mem (F.div_mem (F.mul_mem (F.mul_mem (p 0) (p 1)) (p 2)) pF) q2
  have sF : ∀ i, s (b i) ∈ F := fun i => by
    have := s0 u
    rw [show s (b i) = s (b i) * s u / s u by field_simp]
    exact F.div_mem (p i) uF
  rw [← M4, Matrix.trace_fin_three, Me, Me, Me]
  exact F.add_mem (F.add_mem (F.div_mem (F.mul_mem (sF 0) (NF _ _)) (c2 0))
    (F.div_mem (F.mul_mem (sF 1) (NF _ _)) (c2 1))) (F.div_mem (F.mul_mem (sF 2) (NF _ _)) (c2 2))

/-- Two rotations with the same action on the lines are equal. -/
theorem Turns.unique (hx : IsKS x) {g : V → V} {R R' : E ≃ₗᵢ[ℝ] E} (h : Turns x g R) (h' : Turns x g R') : R = R' := by
  obtain ⟨b, hb⟩ := exists_base hx
  obtain ⟨u, hu⟩ := exists_interior hx hb
  have par : ∀ v, ∃ s : ℝ, R (x v) = s • R' (x v) := fun v => by
    obtain ⟨r, r0, hr⟩ := h.lines v
    obtain ⟨r', -, hr'⟩ := h'.lines v
    refine ⟨r' / r, ?_⟩
    rw [div_eq_inv_mul, mul_smul, ← hr', hr, smul_smul, inv_mul_cancel₀ r0, one_smul]
  choose s hs using par
  obtain ⟨f, hf⟩ := hb.basis
  have n : ∀ i, ‖x (b i)‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (hx.ne_zero _)
  have fs : ∀ i, R (f i) = s (b i) • R' (f i) := fun i => by
    rw [hf, map_smul, map_smul]
    show _ • R (x (b i)) = _ • _ • R' (x (b i))
    rw [hs, smul_comm]
  have co : ∀ i, ⟪f i, x u⟫_ℝ ≠ 0 := fun i e => hu i (by rw [coord_eq hf, real_inner_comm]; exact e)
  -- all factors agree
  have eq : ∀ i, s (b i) = s u := fun i => by
    have e1 : ⟪R (f i), R (x u)⟫_ℝ = ⟪f i, x u⟫_ℝ := R.inner_map_map _ _
    rw [hs u, fs, real_inner_smul_left, real_inner_smul_right, R'.inner_map_map] at e1
    have e2 : ⟪R (f i), R (f i)⟫_ℝ = ⟪f i, f i⟫_ℝ := R.inner_map_map _ _
    rw [fs, real_inner_smul_left, real_inner_smul_right, R'.inner_map_map, real_inner_self_eq_norm_sq,
      f.orthonormal.1 i] at e2
    have e3 : s (b i) * s u = 1 := mul_right_cancel₀ (co i) (by linear_combination e1)
    have e4 : s (b i) * s (b i) = 1 := by linear_combination e2
    have : s (b i) ≠ 0 := by intro h; rw [h] at e4; simp at e4
    exact mul_left_cancel₀ this (by rw [e3, e4])
  have all : (R : E →ₗ[ℝ] E) = s u • (R' : E →ₗ[ℝ] E) := f.toBasis.ext fun i => by
    simp only [OrthonormalBasis.coe_toBasis]
    show R (f i) = s u • R' (f i)
    rw [fs, eq]
  have d := congrArg LinearMap.det all
  rw [LinearMap.det_smul, h.det, h'.det, mul_one] at d
  have fr : Module.finrank ℝ E = 3 := by simp
  rw [fr] at d
  have s1 : s u = 1 := by
    have h3 : (s u - 1) * (s u ^ 2 + s u + 1) = 0 := by linear_combination -d
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · nlinarith [sq_nonneg (s u + 1 / 2)]
  rw [s1, one_smul] at all
  ext1 p
  exact LinearMap.congr_fun all p

/-- One of `L`, `-L` is a rotation. -/
theorem exists_turn {g : V → V} (h : Congruent x (x ∘ g)) : ∃ R, Turns x g R := by
  obtain ⟨L, hL⟩ := h
  have two : LinearMap.det (L : E →ₗ[ℝ] E) = 1 ∨ LinearMap.det (L : E →ₗ[ℝ] E) = -1 := by
    obtain ⟨-, h1, h2, -⟩ := matrix_facts (EuclideanSpace.basisFun (Fin 3) ℝ) L
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, h2] at this
    exact mul_self_eq_one_iff.1 this
  rcases two with d | d
  · exact ⟨L, d, hL⟩
  · refine ⟨L.trans (LinearIsometryEquiv.neg ℝ), ?_, fun v => ?_⟩
    · have : ((L.trans (LinearIsometryEquiv.neg ℝ) : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E) = (-1 : ℝ) • (L : E →ₗ[ℝ] E) := by
        ext p; simp
      rw [this, LinearMap.det_smul, d]; simp
      norm_num
    · obtain ⟨r, r0, hr⟩ := hL v
      exact ⟨-r, neg_ne_zero.2 r0, by rw [show x (g v) = r • L (x v) from hr]; simp⟩

/-! ### The automorphism group -/

/-- **A finite group with a real character of degree 3 whose other values are -1, 0, 1, 2 has an order that
divides 24.**  (Average of `(χ+1)χ(χ-1)(χ-2)`.) -/
theorem card_dvd_24 {G : Type*} [Group G] [Finite G] (ρ : Representation ℝ G E)
    (h : ∀ g, g ≠ 1 → ρ.character g = -1 ∨ ρ.character g = 0 ∨ ρ.character g = 1 ∨ ρ.character g = 2) :
    Nat.card G ∣ 24 := by
  classical
  have := Fintype.ofFinite G
  have n0 : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  haveI : Invertible (Nat.card G : ℝ) := invertibleOfNonzero n0
  let χ := ρ.character
  have av : ∀ {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (τ : Representation ℝ G W),
      ∃ d : ℕ, ∑ g, τ.character g = Nat.card G * d := fun τ => by
    have := τ.card_inv_mul_sum_char_eq_finrank
    rw [inv_mul_eq_iff_eq_mul₀ n0] at this
    exact ⟨_, this⟩
  obtain ⟨d1, h1⟩ := av ρ
  obtain ⟨d2, h2⟩ := av (W := TensorProduct ℝ E E) (ρ.tprod ρ)
  obtain ⟨d3, h3⟩ := av (W := TensorProduct ℝ (TensorProduct ℝ E E) E) ((ρ.tprod ρ).tprod ρ)
  obtain ⟨d4, h4⟩ := av (W := TensorProduct ℝ (TensorProduct ℝ (TensorProduct ℝ E E) E) E) (((ρ.tprod ρ).tprod ρ).tprod ρ)
  simp only [Representation.char_tensor, Pi.mul_apply] at h2 h3 h4
  have total : ∑ g, (χ g + 1) * χ g * (χ g - 1) * (χ g - 2) = 24 := by
    rw [Finset.sum_eq_single 1]
    · have : χ 1 = 3 := by simp only [χ, Representation.char_one]; simp
      rw [this]; norm_num
    · intro g _ hg
      rcases h g hg with e | e | e | e <;> (rw [show χ g = _ from e]; norm_num)
    · simp
  have expand : ∑ g, (χ g + 1) * χ g * (χ g - 1) * (χ g - 2) =
      ∑ g, χ g * χ g * χ g * χ g - 2 * ∑ g, χ g * χ g * χ g - ∑ g, χ g * χ g + 2 * ∑ g, χ g := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [total, h1, h2, h3, h4] at expand
  have : (24 : ℤ) = Nat.card G * ((d4 : ℤ) - 2 * d3 - d2 + 2 * d1) := by
    have : ((24 : ℤ) : ℝ) = ((Nat.card G * ((d4 : ℤ) - 2 * d3 - d2 + 2 * d1) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  exact_mod_cast (Dvd.intro _ this.symm : (Nat.card G : ℤ) ∣ 24)

section Aut
variable [Finite V]

theorem exists_turn_of_aut (hx : IsKS x) (hr : Rigid x) (g : orthGraph x ≃g orthGraph x) : ∃ R, Turns x g R := by
  refine exists_turn (hr _ ⟨fun v => hx.ne_zero _, fun v w hvw => hx.not_parallel _ _ (g.injective.ne hvw), fun v w => ?_⟩)
  by_cases hvw : v = w
  · subst hvw
    exact ⟨fun h => (hx.ne_zero _ (inner_self_eq_zero.1 h)).elim, fun h => (hx.ne_zero _ (inner_self_eq_zero.1 h)).elim⟩
  · have := g.map_rel_iff (a := v) (b := w)
    simp only [orthGraph_adj] at this
    constructor
    · exact fun h => (this.1 ⟨g.injective.ne hvw, h⟩).2
    · exact fun h => (this.2 ⟨hvw, h⟩).2

/-- The rotation of an automorphism. -/
noncomputable def turnOf (hx : IsKS x) (hr : Rigid x) (g : orthGraph x ≃g orthGraph x) : E ≃ₗᵢ[ℝ] E :=
  (exists_turn_of_aut hx hr g).choose

theorem turnOf_spec (hx : IsKS x) (hr : Rigid x) (g : orthGraph x ≃g orthGraph x) : Turns x g (turnOf hx hr g) :=
  (exists_turn_of_aut hx hr g).choose_spec

theorem Turns.one : Turns x id (1 : E ≃ₗᵢ[ℝ] E) :=
  ⟨LinearMap.det_id, fun v => ⟨1, one_ne_zero, by simp⟩⟩

theorem Turns.mul {g h : V → V} {R S : E ≃ₗᵢ[ℝ] E} (hR : Turns x g R) (hS : Turns x h S) : Turns x (g ∘ h) (R * S) := by
  refine ⟨?_, fun v => ?_⟩
  · have : ((R * S : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E) = (R : E →ₗ[ℝ] E) ∘ₗ (S : E →ₗ[ℝ] E) := rfl
    rw [this, LinearMap.det_comp, hR.det, hS.det, one_mul]
  · obtain ⟨r, r0, h1⟩ := hR.lines (h v)
    obtain ⟨s, s0, h2⟩ := hS.lines v
    refine ⟨r * s, mul_ne_zero r0 s0, ?_⟩
    show x (g (h v)) = _ • R (S (x v))
    rw [h1, h2, map_smul, smul_smul]

/-- **The automorphisms act by unique rotations**: a homomorphism to the isometries. -/
noncomputable def turnHom (hx : IsKS x) (hr : Rigid x) : (orthGraph x ≃g orthGraph x) →* (E ≃ₗᵢ[ℝ] E) where
  toFun := turnOf hx hr
  map_one' := (turnOf_spec hx hr 1).unique hx Turns.one
  map_mul' := fun g h => (turnOf_spec hx hr (g * h)).unique hx ((turnOf_spec hx hr g).mul (turnOf_spec hx hr h))

/-- The rotation of an automorphism other than the identity has trace `1 + 2 cos θ` in `{-1, 0, 1, 2}`: the
orders 2, 3, 4, 6. -/
theorem aut_trace (hx : IsKS x) (hr : Rigid x) (g : orthGraph x ≃g orthGraph x) (hg : g ≠ 1) :
    LinearMap.trace ℝ E (turnHom hx hr g : E →ₗ[ℝ] E) ∈ ({-1, 0, 1, 2} : Set ℝ) := by
  haveI : Finite (orthGraph x ≃g orthGraph x) := Finite.of_injective _ (DFunLike.coe_injective)
  set R := turnHom hx hr g with hR
  have hT : Turns x g R := turnOf_spec hx hr g
  set t := LinearMap.trace ℝ E (R : E →ₗ[ℝ] E) with ht
  let f := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨M1, M2, M3, M4⟩ := matrix_facts f R
  set M := LinearMap.toMatrix f.toBasis f.toBasis (R : E →ₗ[ℝ] E)
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite g)
  have Rn : R ^ n = 1 := by rw [hR, ← map_pow, hn, map_one]
  have Mn : M ^ n = 1 := by
    have h1 : ((R : E →ₗ[ℝ] E)) ^ n = 1 := by
      have : ∀ k, ((R : E →ₗ[ℝ] E)) ^ k = ((R ^ k : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ, ih, pow_succ]; rfl
      rw [this, Rn]; rfl
    have h2 : M = LinearMap.toMatrixAlgEquiv f.toBasis (R : E →ₗ[ℝ] E) := rfl
    rw [h2, ← map_pow, h1, map_one]
  obtain ⟨z, z0, hz, tz⟩ := complex_root M2 (M3.trans hT.det) Mn
  rw [M4] at tz
  -- rational and an algebraic integer
  obtain ⟨q, hq⟩ := hr.rational_of_real_conjugates hx (hT.trace_mem hx) fun w hw => real_conjugates z0 n0 hz tz hw
  rw [← ht] at hq tz
  have int : IsIntegral ℤ t := by
    let ρ : Representation ℝ (orthGraph x ≃g orthGraph x) E :=
      { toFun := fun g => (turnHom hx hr g : E →ₗ[ℝ] E)
        map_one' := by rw [map_one]; rfl
        map_mul' := fun g h => by rw [map_mul]; rfl }
    exact ρ.isIntegral_character g
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) = t := by
    have : IsIntegral ℤ q := by
      rw [← hq] at int
      exact isIntegral_algebraMap_iff.1 int
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
    exact ⟨m, by rw [← hq, ← hm]; simp⟩
  -- bounds
  have az : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz n0.ne'
  have low : -1 ≤ t := by
    have re := congrArg Complex.re tz
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, az] at re
    simp at re
    have := Complex.abs_re_le_norm z
    rw [az] at this
    linarith [(abs_le.1 this).1]
  have le1 : ∀ i, M i i ≤ 1 := fun i => by
    rw [M1]
    have := real_inner_le_norm (f i) (R (f i))
    rwa [R.norm_map, f.orthonormal.1, one_mul] at this
  have lt3 : t < 3 := by
    by_contra h3
    rw [not_lt, ht, ← M4, Matrix.trace_fin_three] at h3
    have l0 := le1 0; have l1 := le1 1; have l2 := le1 2
    have e : ∀ i, M i i = 1 := by intro i; fin_cases i <;> simp <;> linarith
    have fix : ∀ i, R (f i) = f i := fun i => by
      have := e i
      rw [M1] at this
      exact ((inner_eq_one_iff_of_norm_eq_one (f.orthonormal.1 i)
        (by rw [R.norm_map]; exact f.orthonormal.1 i)).1 this).symm
    have R1 : R = 1 := by
      ext1 p
      exact LinearMap.congr_fun (f.toBasis.ext (f₁ := (R : E →ₗ[ℝ] E)) (f₂ := LinearMap.id) fun i => by
        simp only [OrthonormalBasis.coe_toBasis]; exact fix i) p
    refine hg (RelIso.ext fun v => ?_)
    by_contra ne
    obtain ⟨r, -, h⟩ := hT.lines v
    rw [R1] at h
    exact hx.not_parallel v (g v) (Ne.symm ne) r h
  rw [← hm] at low lt3 ⊢
  have l1 : -1 ≤ m := by exact_mod_cast low
  have l2 : m < 3 := by exact_mod_cast lt3
  interval_cases m <;> simp

/-- **The automorphism group of a finite rigid system has an order that divides 24.** -/
theorem Rigid.card_aut (hx : IsKS x) (hr : Rigid x) : Nat.card (orthGraph x ≃g orthGraph x) ∣ 24 := by
  haveI : Finite (orthGraph x ≃g orthGraph x) := Finite.of_injective _ (DFunLike.coe_injective)
  let ρ : Representation ℝ (orthGraph x ≃g orthGraph x) E :=
    { toFun := fun g => (turnHom hx hr g : E →ₗ[ℝ] E)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  exact card_dvd_24 ρ fun g hg => by
    have := aut_trace hx hr g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this

end Aut

end RealEmbeddings
