import RealEmbeddings.Embed

/-! # The right angles determine the metric; `F` is the projective field (049d, section 4) -/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField CriticalFields LocalAngles

namespace RealEmbeddings

variable {V : Type}

/-! ### The solution space is one-dimensional -/

/-- Finitely many bases are enough. -/
theorem noColouring_finite {x : V → E} (hx : IsKS x) :
    ∃ S : Set V, S.Finite ∧ NoColouring (fun v w => ⟪x v, x w⟫_ℝ = 0) S := by
  obtain ⟨T, hT, hc⟩ := exists_finite hx
  refine ⟨⋃ b ∈ T, Set.range b, T.finite_toSet.biUnion fun b _ => Set.finite_range b, fun c h => ?_⟩
  obtain ⟨b, hb, hn⟩ := hc c h
  have ax := hT b hb
  have ne : ∀ i j, i ≠ j → b i ≠ b j := fun i j hij e => by
    have := ax.orth i j hij
    simp only [Function.comp] at this
    rw [e, inner_self_eq_zero] at this
    exact ax.ne_zero j this
  have mem : ∀ i, b i ∈ ⋃ b ∈ T, Set.range b := fun i => Set.mem_biUnion hb ⟨i, rfl⟩
  exact ⟨b 0, b 1, b 2, ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide),
    ax.orth _ _ (by decide), ax.orth _ _ (by decide), ax.orth _ _ (by decide),
    mem 0, mem 1, mem 2, hn 0, hn 1, hn 2⟩

/-- For symmetric operators. -/
theorem operator_unique {x : V → E} (hx : IsKS x) (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric)
    (h : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ⟪x v, A (x w)⟫_ℝ = 0) : ∃ r : ℝ, ∀ p, A p = r • p := by
  have hn : Module.finrank ℝ E = 3 := by simp
  set e := hA.eigenvectorBasis hn
  set μ := hA.eigenvalues hn
  have he : ∀ i, A (e i) = μ i • e i := fun i => hA.apply_eigenvectorBasis hn i
  -- the form of `A - s`
  have fe : ∀ (s : ℝ) (p q : E), ⟪p, A q⟫_ℝ - s * ⟪p, q⟫_ℝ =
      form (fun i => μ i - s) (fun i => ⟪p, e i⟫_ℝ) (fun i => ⟪q, e i⟫_ℝ) := by
    intro s p q
    have h1 := e.sum_inner_mul_inner p (A q)
    have h2 := e.sum_inner_mul_inner p q
    rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ⟪e i, A q⟫_ℝ = μ i * ⟪q, e i⟫_ℝ := by
      rw [← hA (e i) q, he, real_inner_smul_left, real_inner_comm]
    rw [this, real_inner_comm q (e i)]; ring
  have all : ∀ i j, μ i ≤ μ j := by
    intro i j
    by_contra lt
    rw [not_le] at lt
    obtain ⟨S, fS, hS⟩ := noColouring_finite hx
    obtain ⟨s, ⟨s1, s2⟩, s3⟩ := ((Set.Ioo_infinite lt).sdiff
      ((Set.finite_range μ).union (fS.image fun v => ⟪x v, A (x v)⟫_ℝ / ⟪x v, x v⟫_ℝ))).nonempty
    have := definite_of_noColouring hS (fun i => μ i - s)
      (fun k e => s3 (Or.inl ⟨k, sub_eq_zero.1 e⟩)) (fun v i => ⟪x v, e i⟫_ℝ)
      (fun v w o => by rw [← fe, h v w o, o]; ring)
      (fun v hv e => s3 (Or.inr ⟨v, hv, by
        have n : ⟪x v, x v⟫_ℝ ≠ 0 := fun e => hx.ne_zero v (inner_self_eq_zero.1 e)
        rw [← fe] at e
        show _ / _ = s
        rw [div_eq_iff n]; linarith⟩))
    rcases this with k | k
    · linarith [k j]
    · linarith [k i]
  refine ⟨μ 0, fun p => ?_⟩
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have : ∀ q, ⟪q, A p⟫_ℝ - μ 0 * ⟪q, p⟫_ℝ = 0 := fun q => by
    rw [fe]
    exact Finset.sum_eq_zero fun i _ => by
      show (μ i - μ 0) * _ * _ = 0
      rw [le_antisymm (all i 0) (all 0 i)]; ring
  rw [inner_sub_right, real_inner_smul_right]; exact this _

/-- **The equations `B(x v, x w) = 0` for all right angles have a one-dimensional space of symmetric
solutions**: the multiples of the inner product. -/
theorem metric_unique {x : V → E} (hx : IsKS x) (B : LinearMap.BilinForm ℝ E)
    (hB : ∀ p q, B p q = B q p) (h : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → B (x v) (x w) = 0) :
    ∃ r : ℝ, ∀ p q, B p q = r * ⟪p, q⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let A : E →ₗ[ℝ] E := ∑ i, (B (e i)).smulRight (e i)
  have hA : ∀ p q, ⟪p, A q⟫_ℝ = B p q := by
    intro p q
    have : B p q = ∑ i, ⟪p, e i⟫_ℝ * B (e i) q := by
      conv_lhs => rw [← e.sum_repr p]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        OrthonormalBasis.repr_apply_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
    rw [this]
    simp only [A, LinearMap.sum_apply, LinearMap.smulRight_apply, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨r, hr⟩ := operator_unique hx A (fun p q => by rw [hA, real_inner_comm, hA, hB])
    (fun v w o => by rw [hA]; exact h v w o)
  exact ⟨r, fun p q => by rw [← hA, hr, real_inner_smul_right]⟩

/-- **From any projective placement**: `x v` is a multiple of `L (z v)` with `L` linear and invertible.
Every symmetric form for which the `z v` have the right angles of the graph is a multiple of
`⟪L s, L t⟫`. -/
theorem metric_unique_projective {x : V → E} (hx : IsKS x) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (L : W ≃ₗ[ℝ] E) (z : V → W) (hz : ∀ v, ∃ r : ℝ, x v = r • L (z v)) (B : LinearMap.BilinForm ℝ W)
    (hB : ∀ s t, B s t = B t s) (h : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → B (z v) (z w) = 0) :
    ∃ r : ℝ, ∀ s t, B s t = r * ⟪L s, L t⟫_ℝ := by
  obtain ⟨r, hr⟩ := metric_unique hx (B.compl₁₂ (L.symm : E →ₗ[ℝ] W) (L.symm : E →ₗ[ℝ] W))
    (fun p q => hB _ _) (fun v w o => by
      obtain ⟨a, ha⟩ := hz v
      obtain ⟨b, hb⟩ := hz w
      show B (L.symm (x v)) (L.symm (x w)) = 0
      rw [ha, hb]
      simp [h v w o])
  refine ⟨r, fun s t => ?_⟩
  have := hr (L s) (L t)
  simpa using this

/-! ### Two more equations besides a base -/

/-- The coordinate product of two vectors in the frame `e`. -/
noncomputable def row (e : Fin 3 → E) (p q : E) : R3 := fun i => coord e p i * coord e q i

theorem coord_axis {e : Fin 3 → E} (he : IsAxes e) (i j : Fin 3) :
    coord e (e i) j = if i = j then ‖e i‖ else 0 := by
  split_ifs with h
  · subst h
    have := norm_ne_zero_iff.2 (he.ne_zero i)
    rw [coord, real_inner_self_eq_norm_sq]; field_simp
  · rw [coord, he.orth i j h, zero_div]

/-- The bilinear form with `diag(D)` in the frame `e`. -/
noncomputable def diagForm (e : Fin 3 → E) (D : Fin 3 → ℝ) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun p q => ∑ i, D i * coord e p i * coord e q i)
    (fun p p' q => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [coord, inner_add_left]; ring)
    (fun r p q => by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [coord, real_inner_smul_left]; ring)
    (fun p q q' => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [coord, inner_add_left]; ring)
    (fun r p q => by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [coord, real_inner_smul_left]; ring)

theorem diagForm_apply (e : Fin 3 → E) (D : Fin 3 → ℝ) (p q : E) :
    diagForm e D p q = D ⬝ᵥ row e p q := by
  show ∑ i, D i * coord e p i * coord e q i = _
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

/-- Diagonal solutions are constant. -/
theorem diag_unique {x : V → E} (hx : IsKS x) {e : Fin 3 → E} (he : IsAxes e) (D : R3)
    (h : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → D ⬝ᵥ row e (x v) (x w) = 0) : ∃ r : ℝ, ∀ i, D i = r := by
  obtain ⟨r, hr⟩ := metric_unique hx (diagForm e D)
    (fun p q => by rw [diagForm_apply, diagForm_apply]; congr 1; ext i; exact mul_comm _ _)
    (fun v w o => by rw [diagForm_apply]; exact h v w o)
  refine ⟨r, fun i => ?_⟩
  have := hr (e i) (e i)
  rw [diagForm_apply, real_inner_self_eq_norm_sq] at this
  have n := pow_ne_zero 2 (norm_ne_zero_iff.2 (he.ne_zero i))
  have s : D ⬝ᵥ row e (e i) (e i) = D i * ‖e i‖ ^ 2 := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp only [row, coord_axis he, if_true]; ring
    · intro j _ hj; simp [row, coord_axis he, Ne.symm hj]
    · simp
  rw [s] at this
  exact mul_right_cancel₀ n this

/-- **Two of the equations are independent**, in any orthogonal frame. -/
theorem two_rows {x : V → E} (hx : IsKS x) {e : Fin 3 → E} (he : IsAxes e) : ∃ v w v' w',
    ⟪x v, x w⟫_ℝ = 0 ∧ ⟪x v', x w'⟫_ℝ = 0 ∧ row e (x v) (x w) ⨯₃ row e (x v') (x w') ≠ 0 := by
  by_contra hn
  push Not at hn
  have o1 : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → (fun _ => 1 : R3) ⬝ᵥ row e (x v) (x w) = 0 := fun v w o => by
    rw [he.inner] at o
    simpa [dotProduct, row] using o
  by_cases z : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → row e (x v) (x w) = 0
  · obtain ⟨r, hr⟩ := diag_unique hx he (Pi.single 0 1) fun v w o => by rw [z v w o, dotProduct_zero]
    have a := hr 0; have b := hr 1
    simp at a b; rw [← b] at a; exact one_ne_zero a
  · push Not at z
    obtain ⟨v, w, o, ρ0⟩ := z
    set ρ := row e (x v) (x w)
    obtain ⟨r, hr⟩ := diag_unique hx he (ρ ⨯₃ fun _ => 1) fun v' w' o' => by
      have := hn v w v' w' o o'
      rw [LocalAngles.smul_of_cross ρ0 this, dotProduct_smul, dotProduct_comm]
      have z : (ρ ⨯₃ fun _ => 1) ⬝ᵥ ρ = 0 := by
        simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [z, smul_zero]
    have a := hr 0; have b := hr 1; have c := hr 2
    have s := o1 v w o
    change (fun _ => 1 : R3) ⬝ᵥ ρ = 0 at s
    simp [cross_apply, dotProduct, Fin.sum_univ_three] at a b c s
    exact ρ0 (by ext i; fin_cases i <;> simp <;> linarith)

/-- **Five equations determine the metric**: the three of a base `b` and two more. -/
theorem five_equations {x : V → E} (hx : IsKS x) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) :
    ∃ v w v' w', ⟪x v, x w⟫_ℝ = 0 ∧ ⟪x v', x w'⟫_ℝ = 0 ∧
      ∀ B : LinearMap.BilinForm ℝ E, (∀ p q, B p q = B q p) →
        B (x (b 0)) (x (b 1)) = 0 → B (x (b 0)) (x (b 2)) = 0 → B (x (b 1)) (x (b 2)) = 0 →
        B (x v) (x w) = 0 → B (x v') (x w') = 0 → ∃ r : ℝ, ∀ p q, B p q = r * ⟪p, q⟫_ℝ := by
  obtain ⟨v, w, v', w', o, o', hc⟩ := two_rows hx hb
  refine ⟨v, w, v', w', o, o', fun B hB h01 h02 h12 h1 h2 => ?_⟩
  obtain ⟨f, hf⟩ := hb.basis
  set e := x ∘ b
  have ax : ∀ i j, i ≠ j → B (e i) (e j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (rw [hB]; assumption)
  have axf : ∀ i j, i ≠ j → B (f i) (f j) = 0 := fun i j hij => by
    rw [hf, hf]; simp [ax i j hij]
  let D : R3 := fun i => B (f i) (f i)
  have key : ∀ p q, B p q = D ⬝ᵥ row e p q := fun p q => by
    conv_lhs => rw [← f.sum_repr p, ← f.sum_repr q]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      OrthonormalBasis.repr_apply_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [row, coord_eq hf, D]; rw [real_inner_comm q, real_inner_comm p]; ring
    · intro j _ hj; simp [axf j i hj, axf i j hj.symm]
    · simp
  have one : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → (fun _ => 1 : R3) ⬝ᵥ row e (x v) (x w) = 0 := fun v w o => by
    rw [hb.inner] at o
    simpa [dotProduct, row] using o
  rw [key] at h1 h2
  obtain ⟨s, s0, hs⟩ := perp_two hc (w := fun _ => 1) (fun h => one_ne_zero (congrFun h 0)) (one v w o)
    (one v' w' o')
  have par : ∃ r : ℝ, D = fun _ => r := by
    by_cases D0 : D = 0
    · exact ⟨0, D0⟩
    · obtain ⟨t, -, ht⟩ := perp_two hc D0 h1 h2
      refine ⟨t / s, funext fun i => ?_⟩
      have a := congrFun ht i
      have b := congrFun hs i
      simp only [Pi.smul_apply, smul_eq_mul] at a b
      rw [a, eq_div_iff s0]; linear_combination -t * b
  obtain ⟨r, hr⟩ := par
  refine ⟨r, fun p q => ?_⟩
  rw [key, hr, hb.inner, Finset.mul_sum]; rfl

/-! ### The projective field -/

section Proj
variable {x : V → E}

/-- Representatives with coordinates in `P`. -/
theorem proj_coords (h0 : ∀ v, x v ≠ 0) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) {u : V}
    (hu : Interior (x ∘ b) (x u)) : ∃ (y : V → R3) (s : V → ℝ), (∀ v, s v ≠ 0) ∧
      (∀ v i, y v i ∈ projField x b u) ∧
      ∀ v i, coord (x ∘ b) (x v) i = s v * (coord (x ∘ b) (x u) i * y v i) := by
  have ex := fun v => hb.exists_ne (h0 v)
  choose k hk using ex
  refine ⟨fun v i => (coord (x ∘ b) (x v) i / coord (x ∘ b) (x v) (k v)) /
    (coord (x ∘ b) (x u) i / coord (x ∘ b) (x u) (k v)),
    fun v => coord (x ∘ b) (x v) (k v) / coord (x ∘ b) (x u) (k v), fun v => div_ne_zero (hk v) (hu _),
    fun v i => Subfield.subset_closure ⟨v, i, k v, rfl⟩, fun v i => ?_⟩
  have := hk v; have := hu i; have := hu (k v)
  field_simp

/-- `P ⊆ F` (049b). -/
theorem projField_le (hx : IsKS x) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) (u : V) :
    projField x b u ≤ cosField x := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨v, i, j, rfl⟩
  exact quotient_mem hx hb u v i j

/-- **`F = P`**: the field of squared cosines is generated by the coordinate ratios after scaling one
interior ray to `(1,1,1)`.  Any base, any interior ray. -/
theorem projField_eq (hx : IsKS x) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) {u : V}
    (hu : Interior (x ∘ b) (x u)) : projField x b u = cosField x := by
  refine le_antisymm (projField_le hx hb u) ?_
  obtain ⟨y, s, hs, yP, hy⟩ := proj_coords hx.ne_zero hb hu
  set P := projField x b u
  set c : R3 := coord (x ∘ b) (x u) with hc
  let D : R3 := fun i => c i ^ 2
  have inn : ∀ v w, ⟪x v, x w⟫_ℝ = s v * s w * ∑ i, D i * (y v i * y w i) := fun v w => by
    rw [hb.inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hy v, hy w]; simp only [D]; ring
  obtain ⟨v, w, v', w', o, o', cr⟩ := two_rows hx hb
  let ρ : V → V → R3 := fun v w i => y v i * y w i
  have rowe : ∀ v w i, row (x ∘ b) (x v) (x w) i = s v * s w * (D i * ρ v w i) := fun v w i => by
    simp only [row, D, ρ]; rw [hy v, hy w]; ring
  have cne : ρ v w ⨯₃ ρ v' w' ≠ 0 := by
    intro e
    apply cr
    have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2
    ext i
    fin_cases i <;> simp [cross_apply, rowe]
    · linear_combination (s v * s w * (s v' * s w') * (D 1 * D 2)) * e0
    · linear_combination (s v * s w * (s v' * s w') * (D 0 * D 2)) * e1
    · linear_combination (s v * s w * (s v' * s w') * (D 0 * D 1)) * e2
  have perp : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → D ⬝ᵥ ρ v w = 0 := fun v w o => by
    rw [inn] at o
    exact (mul_eq_zero.1 o).resolve_left (mul_ne_zero (hs v) (hs w))
  have D0 : ∀ i, D i ≠ 0 := fun i => pow_ne_zero 2 (hu i)
  obtain ⟨t, t0, ht⟩ := perp_two cne (fun h => D0 0 (congrFun h 0)) (perp v w o) (perp v' w' o')
  set n := ρ v w ⨯₃ ρ v' w'
  have ρP : ∀ v w i, ρ v w i ∈ P := fun v w i => P.mul_mem (yP v i) (yP w i)
  have nP : ∀ i, n i ∈ P := by
    intro i
    fin_cases i <;> simp only [n, cross_apply] <;>
      exact P.sub_mem (P.mul_mem (ρP _ _ _) (ρP _ _ _)) (P.mul_mem (ρP _ _ _) (ρP _ _ _))
  have qP : ∀ v w, ∑ i, n i * (y v i * y w i) ∈ P := fun v w =>
    P.sum_mem fun i _ => P.mul_mem (nP i) (ρP v w i)
  have inn' : ∀ v w, ⟪x v, x w⟫_ℝ = s v * s w * t * ∑ i, n i * (y v i * y w i) := fun v w => by
    rw [inn, mul_assoc (s v * s w), Finset.mul_sum _ _ t]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrFun ht i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_assoc]
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨p, q, rfl⟩
  have m := P.div_mem (P.pow_mem (qP p q) 2) (P.mul_mem (qP p p) (qP q q))
  show cosSq (x p) (x q) ∈ P
  rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inn', inn' p p, inn' q q]
  have := hs p; have := hs q
  generalize ∑ i, n i * (y p i * y q i) = X at *
  generalize ∑ i, n i * (y p i * y p i) = Y at *
  generalize ∑ i, n i * (y q i * y q i) = Z at *
  rw [show (s p * s q * t * X) ^ 2 = (s p * s q * t) ^ 2 * X ^ 2 by ring,
    show s p * s p * t * Y * (s q * s q * t * Z) = (s p * s q * t) ^ 2 * (Y * Z) by ring]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (hs p) (hs q)) t0))]
  exact m

end Proj

/-! ### Cross ratios -/

/-- The determinant from coordinates in an orthogonal frame. -/
theorem det3_coord {e : Fin 3 → E} (he : IsAxes e) : ∃ δ : ℝ, δ ≠ 0 ∧ ∀ p q r, det3 p q r = δ *
    (coord e p 0 * (coord e q 1 * coord e r 2 - coord e q 2 * coord e r 1) -
     coord e p 1 * (coord e q 0 * coord e r 2 - coord e q 2 * coord e r 0) +
     coord e p 2 * (coord e q 0 * coord e r 1 - coord e q 1 * coord e r 0)) := by
  obtain ⟨f, hf⟩ := he.basis
  have ex : ∀ p : E, ∀ j, p j = coord e p 0 * f 0 j + coord e p 1 * f 1 j + coord e p 2 * f 2 j := fun p j => by
    have := congrArg (fun q : E => q j) (f.sum_repr p)
    simp only [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at this
    rw [← this, coord_eq hf, coord_eq hf, coord_eq hf, real_inner_comm p, real_inner_comm p, real_inner_comm p]
  have key : ∀ p q r, det3 p q r = det3 (f 0) (f 1) (f 2) *
    (coord e p 0 * (coord e q 1 * coord e r 2 - coord e q 2 * coord e r 1) -
     coord e p 1 * (coord e q 0 * coord e r 2 - coord e q 2 * coord e r 0) +
     coord e p 2 * (coord e q 0 * coord e r 1 - coord e q 1 * coord e r 0)) := fun p q r => by
    simp only [det3]
    rw [ex p 0, ex p 1, ex p 2, ex q 0, ex q 1, ex q 2, ex r 0, ex r 1, ex r 2]; ring
  refine ⟨_, fun h => ?_, key⟩
  have := key (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  rw [h, zero_mul] at this
  simp [det3] at this

/-- **`F` is generated by cross ratios** of four lines through a ray. -/
theorem crossField_eq {x : V → E} (hx : IsKS x) : crossField x = cosField x := by
  obtain ⟨b, hb⟩ := exists_base hx
  obtain ⟨u, hu⟩ := exists_interior hx hb
  rw [← projField_eq hx hb hu]
  obtain ⟨δ, δ0, hδ⟩ := det3_coord hb
  apply le_antisymm
  · obtain ⟨y, s, hs, yP, hy⟩ := proj_coords hx.ne_zero hb hu
    set P := projField x b u
    let d : R3 → R3 → R3 → ℝ := fun p q r => p 0 * (q 1 * r 2 - q 2 * r 1) - p 1 * (q 0 * r 2 - q 2 * r 0) +
      p 2 * (q 0 * r 1 - q 1 * r 0)
    have dP : ∀ p q r, d (y p) (y q) (y r) ∈ P := fun p q r => by
      have m : ∀ a b c d i j : _, y a i * y b j - y c d * y a i ∈ P := fun a b c d i j =>
        P.sub_mem (P.mul_mem (yP _ _) (yP _ _)) (P.mul_mem (yP _ _) (yP _ _))
      have m2 : ∀ q r i j, y q i * y r j - y q j * y r i ∈ P := fun q r i j =>
        P.sub_mem (P.mul_mem (yP _ _) (yP _ _)) (P.mul_mem (yP _ _) (yP _ _))
      exact P.add_mem (P.sub_mem (P.mul_mem (yP _ _) (m2 _ _ _ _)) (P.mul_mem (yP _ _) (m2 _ _ _ _)))
        (P.mul_mem (yP _ _) (m2 _ _ _ _))
    set c : R3 := coord (x ∘ b) (x u)
    set g := δ * (c 0 * c 1 * c 2)
    have g0 : g ≠ 0 := mul_ne_zero δ0 (mul_ne_zero (mul_ne_zero (hu 0) (hu 1)) (hu 2))
    have e : ∀ p q r, det3 (x p) (x q) (x r) = g * (s p * s q * s r) * d (y p) (y q) (y r) := fun p q r => by
      rw [hδ, hy p, hy p, hy p, hy q, hy q, hy q, hy r, hy r, hy r]; simp only [d, g]; ring
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨z, p, q, r, t, rfl⟩
    have m := P.div_mem (P.mul_mem (dP z p r) (dP z q t)) (P.mul_mem (dP z p t) (dP z q r))
    show crossRatio (x z) (x p) (x q) (x r) (x t) ∈ P
    rw [crossRatio, e, e, e, e]
    have n : g ^ 2 * (s z ^ 2 * s p * s q * s r * s t) ≠ 0 := by
      have := hs z; have := hs p; have := hs q; have := hs r; have := hs t; positivity
    rw [← mul_div_mul_left _ (d (y z) (y p) (y t) * d (y z) (y q) (y r)) n] at m
    convert m using 2 <;> ring
  · refine Subfield.closure_le.2 ?_
    rintro _ ⟨v, i, j, rfl⟩
    by_cases hij : i = j
    · subst hij
      by_cases h : coord (x ∘ b) (x v) i = 0
      · rw [h]; simp only [zero_div]; exact Subfield.zero_mem _
      · rw [div_self h, div_self (hu i), div_one]; exact Subfield.one_mem _
    obtain ⟨k, hk1, hk2⟩ : ∃ k, k ≠ i ∧ k ≠ j := by revert i j; decide
    refine Subfield.subset_closure ⟨b k, v, u, b j, b i, ?_⟩
    have n : ∀ i, ‖x (b i)‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (hb.ne_zero i)
    have ca : ∀ i j, coord (x ∘ b) (x (b i)) j = if i = j then ‖x (b i)‖ else 0 := fun i j => coord_axis hb i j
    have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
    have n0 := n 0; have n1 := n 1; have n2 := n 2
    simp only [crossRatio, hδ, ca]
    generalize coord (x ∘ b) (x u) = c at *
    generalize coord (x ∘ b) (x v) = d at *
    clear ca hδ
    by_cases dj : d j = 0
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first
        | exact absurd rfl hij
        | exact absurd rfl hk1
        | exact absurd rfl hk2
        | (simp at dj ⊢; field_simp)

/-- Four rays in one plane (orthogonal to `n`): the cross ratio seen from `z` is the same for all `z`
outside the plane.  So the cross ratio of four points of a line is a cross ratio seen from any ray
outside that plane. -/
theorem cross_plane {n z p q r s : E} (hp : ⟪p, n⟫_ℝ = 0) (hq : ⟪q, n⟫_ℝ = 0) (hr : ⟪r, n⟫_ℝ = 0)
    (hs : ⟪s, n⟫_ℝ = 0) (hz : ⟪z, n⟫_ℝ ≠ 0) : crossRatio z p q r s = crossRatio n p q r s := by
  have n0 : ⟪n, n⟫_ℝ ≠ 0 := fun h => hz (by rw [inner_self_eq_zero.1 h, inner_zero_right])
  have key : ∀ p r : E, ⟪p, n⟫_ℝ = 0 → ⟪r, n⟫_ℝ = 0 → det3 z p r = ⟪z, n⟫_ℝ / ⟪n, n⟫_ℝ * det3 n p r := by
    intro p r hp hr
    rw [div_mul_eq_mul_div, eq_div_iff n0]
    have e : det3 z p r * ⟪n, n⟫_ℝ = ⟪z, n⟫_ℝ * det3 n p r + ⟪p, n⟫_ℝ * det3 z n r + ⟪r, n⟫_ℝ * det3 z p n := by
      simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
    rw [e, hp, hr]; ring
  have c : ⟪z, n⟫_ℝ / ⟪n, n⟫_ℝ ≠ 0 := div_ne_zero hz n0
  rw [crossRatio, crossRatio, key p r hp hr, key q s hq hs, key p s hp hs, key q r hq hr,
    ← mul_div_mul_left _ (det3 n p s * det3 n q r) (mul_ne_zero c c)]
  congr 1 <;> ring

end RealEmbeddings
