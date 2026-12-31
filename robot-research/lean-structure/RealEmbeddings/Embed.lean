import RealEmbeddings.Sign

/-! # Every real embedding of `F` gives a placement of the same graph (049d, section 1) -/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace RealEmbeddings

variable {V : Type}

theorem exists_base {x : V → E} (hx : IsKS x) : ∃ b : Fin 3 → V, IsAxes (x ∘ b) := by
  obtain ⟨T, hT⟩ := exists_minimalList hx
  obtain ⟨b, hb⟩ := hT.nonempty
  exact ⟨b, hT.axes b hb⟩

theorem noColouring {x : V → E} (hx : IsKS x) : NoColouring (fun v w => ⟪x v, x w⟫_ℝ = 0) Set.univ := by
  intro c hc
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx.uncolourable c hc
  exact ⟨u, v, w, h1, h2, h3, h4, h5, h6, trivial, trivial, trivial, h7, h8, h9⟩

/-- The diagonal form of 049b, with the factor for the lengths: representatives `y v` in `F³`, metric
`diag(c(u,b₁), c(u,b₂), c(u,b₃))`. -/
theorem exists_form {x : V → E} (hx : IsKS x) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) {u : V}
    (hu : Interior (x ∘ b) (x u)) : ∃ (y : V → Fin 3 → cosField x) (r : V → ℝ), (∀ v, r v ≠ 0) ∧
      ∀ v w, ⟪x v, x w⟫_ℝ = r v * r w * (form (fun i => cosF x u (b i)) (y v) (y w) : cosField x) := by
  obtain ⟨y, r, h1, h2, h3, h4, -⟩ := diagonal_form hx hb hu
  have n : ‖x u‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ne_zero u)
  refine ⟨fun v i => ⟨y v i, h1 v i⟩, fun v => r v * ‖x u‖, fun v => mul_ne_zero (h2 v) n, fun v w => ?_⟩
  have e : ((form (fun i => cosF x u (b i)) (fun i => ⟨y v i, h1 v i⟩) (fun i => ⟨y w i, h1 w i⟩) :
      cosField x) : ℝ) = ∑ i, cosSq (x u) (x (b i)) * y v i * y w i := by
    rw [form, AddSubmonoidClass.coe_finsetSum]; rfl
  rw [e, hb.inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have c := coord_sq (e := x ∘ b) (x u) i
  rw [h3 v, h3 w, show x (b i) = (x ∘ b) i from rfl, ← c]
  field_simp

section Form
variable {x : V → E} {D : Fin 3 → cosField x} {y : V → Fin 3 → cosField x} {r : V → ℝ}

/-- The squared cosine in the form. -/
theorem cosF_eq (h0 : ∀ v, x v ≠ 0) (hr : ∀ v, r v ≠ 0)
    (h : ∀ v w, ⟪x v, x w⟫_ℝ = r v * r w * (form D (y v) (y w) : cosField x)) (v w : V) :
    form D (y v) (y v) ≠ 0 ∧
    cosF x v w = form D (y v) (y w) ^ 2 / (form D (y v) (y v) * form D (y w) (y w)) := by
  have n : ∀ v, ((form D (y v) (y v) : cosField x) : ℝ) ≠ 0 := fun v e => by
    have := h v v
    rw [e, mul_zero, real_inner_self_eq_norm_sq] at this
    exact h0 v (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  refine ⟨fun e => n v (by rw [e]; rfl), Subtype.ext ?_⟩
  show cosSq (x v) (x w) = ((form D (y v) (y w) : cosField x) : ℝ) ^ 2 /
    (((form D (y v) (y v) : cosField x) : ℝ) * ((form D (y w) (y w) : cosField x) : ℝ))
  have := n v; have := n w; have := hr v; have := hr w
  rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h v w, h v v, h w w]
  field_simp

theorem map_form {K L : Type*} [Field K] [Field L] (σ : K →+* L) (D s t : Fin 3 → K) :
    σ (form D s t) = form (fun i => σ (D i)) (fun i => σ (s i)) (fun i => σ (t i)) := by
  simp [form, map_sum, map_mul]

end Form

/-- **The diagonal form stays positive definite under every embedding into every ordered field.**
In particular all `σ(c(u,bᵢ))` are positive. -/
theorem diag_pos {x : V → E} (hx : IsKS x) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) {u : V}
    (hu : Interior (x ∘ b) (x u)) {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (σ : cosField x →+* K) (i : Fin 3) : 0 < σ (cosF x u (b i)) := by
  obtain ⟨y, r, hr, h⟩ := exists_form hx hb hu
  have q := fun v => (cosF_eq hx.ne_zero hr h v v).1
  have sum : ∑ i, cosF x u (b i) = 1 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have n : ‖x u‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ne_zero u)
    have e : ∀ i, ((cosF x u (b i) : cosField x) : ℝ) = (coord (x ∘ b) (x u) i / ‖x u‖) ^ 2 := fun i =>
      (coord_sq (e := x ∘ b) (x u) i).symm
    simp only [e, div_pow]
    rw [← Finset.sum_div, div_eq_iff (pow_ne_zero 2 n)]
    have := hb.inner (x u) (x u)
    rw [real_inner_self_eq_norm_sq] at this
    show _ = 1 * _
    rw [one_mul, this]; exact Finset.sum_congr rfl fun i _ => sq _
  have key := definite_of_noColouring (noColouring hx) (fun i => σ (cosF x u (b i))) (fun i => ?_)
    (fun v i => σ (y v i)) (fun v w e => ?_) (fun v _ => ?_)
  · rcases key with k | k
    · exact k i
    · have s := congrArg σ sum
      rw [map_sum, map_one, Fin.sum_univ_three] at s
      have := k 0; have := k 1; have := k 2
      linarith [zero_lt_one (α := K)]
  · rw [map_ne_zero]
    intro e
    have e' : cosSq (x u) (x (b i)) = 0 := congrArg Subtype.val e
    replace e' := (cosSq_eq_zero (hx.ne_zero u) (hb.ne_zero i)).1 e'
    exact hu i (by rw [coord]; rw [e', zero_div])
  · rw [← map_form, map_eq_zero]
    rw [h v w] at e
    exact Subtype.ext ((mul_eq_zero.1 e).resolve_left (mul_ne_zero (hr v) (hr w)))
  · rw [← map_form, map_ne_zero]; exact q v

/-- **All images of squared cosines lie in `[0,1]`, in every ordering**; for two different rays that
are not orthogonal strictly between 0 and 1. -/
theorem image_bounds {x : V → E} (hx : IsKS x) {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (σ : cosField x →+* K) (v w : V) :
    0 ≤ σ (cosF x v w) ∧ σ (cosF x v w) ≤ 1 ∧ (⟪x v, x w⟫_ℝ ≠ 0 → 0 < σ (cosF x v w)) ∧
      (v ≠ w → σ (cosF x v w) < 1) := by
  obtain ⟨b, hb⟩ := exists_base hx
  obtain ⟨u, hu⟩ := exists_interior hx hb
  obtain ⟨y, r, hr, h⟩ := exists_form hx hb hu
  have pos := diag_pos hx hb hu σ
  have q := fun v => (cosF_eq hx.ne_zero hr h v v).1
  set D := fun i => cosF x u (b i)
  have nn : ∀ v, 0 < σ (form D (y v) (y v)) := fun v => by
    refine lt_of_le_of_ne ?_ (Ne.symm ((map_ne_zero σ).2 (q v)))
    rw [map_form]
    exact Finset.sum_nonneg fun i _ => by
      rw [mul_assoc]; exact mul_nonneg (pos i).le (mul_self_nonneg _)
  have e := (cosF_eq hx.ne_zero hr h v w).2
  have e' : σ (cosF x v w) = σ (form D (y v) (y w)) ^ 2 /
      (σ (form D (y v) (y v)) * σ (form D (y w) (y w))) := by
    rw [e, map_div₀, map_pow, map_mul]
  have p := mul_pos (nn v) (nn w)
  have c0 : 0 ≤ σ (cosF x v w) := by rw [e']; exact div_nonneg (sq_nonneg _) p.le
  have c1 : σ (cosF x v w) ≤ 1 := by
    rw [e', div_le_one p, map_form, map_form, map_form]
    simp only [form, Fin.sum_univ_three]
    have a0 := pos 0; have a1 := pos 1; have a2 := pos 2
    have m1 := mul_nonneg (mul_pos a0 a1).le (sq_nonneg (σ (y v 0) * σ (y w 1) - σ (y v 1) * σ (y w 0)))
    have m2 := mul_nonneg (mul_pos a0 a2).le (sq_nonneg (σ (y v 0) * σ (y w 2) - σ (y v 2) * σ (y w 0)))
    have m3 := mul_nonneg (mul_pos a1 a2).le (sq_nonneg (σ (y v 1) * σ (y w 2) - σ (y v 2) * σ (y w 1)))
    linear_combination m1 + m2 + m3
  refine ⟨c0, c1, fun o => lt_of_le_of_ne c0 fun z => ?_, fun o => lt_of_le_of_ne c1 fun z => ?_⟩
  · have : cosF x v w = 0 := (map_eq_zero σ).1 z.symm
    exact o ((cosSq_eq_zero (hx.ne_zero v) (hx.ne_zero w)).1 (congrArg Subtype.val this))
  · have : cosF x v w = 1 := σ.injective (by rw [z, map_one])
    obtain ⟨r, hr⟩ := (cosSq_eq_one (hx.ne_zero v) (hx.ne_zero w)).1 (congrArg Subtype.val this)
    exact hx.not_parallel v w o r hr

/-- A set with the squared cosines `σ(c(v,w))` has the same graph; for real `σ`. -/
theorem IsImage.sameGraph {x x' : V → E} (hx : IsKS x) {σ : cosField x →+* ℝ} (h0 : ∀ v, x' v ≠ 0)
    (h : IsImage x σ x') : SameGraph x x' where
  ne_zero := h0
  not_parallel := fun v w hvw r e => by
    have := (image_bounds hx σ v w).2.2.2 hvw
    rw [← h, (cosSq_eq_one (h0 v) (h0 w)).2 ⟨r, e⟩] at this
    exact lt_irrefl _ this
  orth := fun v w => by
    rw [← cosSq_eq_zero (h0 v) (h0 w), h, map_eq_zero, ← cosSq_eq_zero (hx.ne_zero v) (hx.ne_zero w)]
    exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩

theorem SameGraph.isKS {x x' : V → E} (h : SameGraph x x') (hx : IsKS x) : IsKS x' where
  ne_zero := h.ne_zero
  not_parallel := h.not_parallel
  uncolourable := fun c hc => by
    obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7⟩ :=
      hx.uncolourable c fun v hv w hw e => fun o => hc v hv w hw e ((h.orth v w).2 o)
    exact ⟨u, v, w, h1, h2, h3, (h.orth _ _).2 h4, (h.orth _ _).2 h5, (h.orth _ _).2 h6, h7⟩

theorem SameGraph.graph {x x' : V → E} (h : SameGraph x x') : orthGraph x' = orthGraph x := by
  ext v w; simp only [orthGraph_adj, h.orth]

/-- **Every real embedding of `F` gives another real placement of the same labelled graph.** -/
theorem exists_image {x : V → E} (hx : IsKS x) (σ : cosField x →+* ℝ) :
    ∃ x' : V → E, SameGraph x x' ∧ IsImage x σ x' := by
  obtain ⟨b, hb⟩ := exists_base hx
  obtain ⟨u, hu⟩ := exists_interior hx hb
  obtain ⟨y, r, hr, h⟩ := exists_form hx hb hu
  have pos := diag_pos hx hb hu σ
  have q := fun v => (cosF_eq hx.ne_zero hr h v v).1
  set D := fun i => cosF x u (b i)
  let x' : V → E := fun v => Fields.toE fun i => √(σ (D i)) * σ (y v i)
  have inn : ∀ v w, ⟪x' v, x' w⟫_ℝ = σ (form D (y v) (y w)) := fun v w => by
    rw [CriticalFields.inner_toE', map_form]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Real.mul_self_sqrt (pos i).le
    linear_combination (σ (y v i) * σ (y w i)) * this
  have h0 : ∀ v, x' v ≠ 0 := fun v e => by
    have := inn v v
    rw [e, inner_zero_left] at this
    exact q v ((map_eq_zero σ).1 this.symm)
  have im : IsImage x σ x' := fun v w => by
    rw [(cosF_eq hx.ne_zero hr h v w).2, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inn, inn, inn, map_div₀, map_pow, map_mul]
  exact ⟨x', im.sameGraph hx h0, im⟩

/-- The placement is unique up to an isometry. -/
theorem image_unique {x x' x'' : V → E} (hx : IsKS x) {σ : cosField x →+* ℝ} (h' : SameGraph x x')
    (h'' : SameGraph x x'') (i' : IsImage x σ x') (i'' : IsImage x σ x'') : Congruent x' x'' :=
  congruent (h'.isKS hx) h''.ne_zero fun v w => by rw [i', i'']

/-- An embedding of `F` is determined by the images of the squared cosines. -/
theorem embedding_ext {x : V → E} {K : Type*} [Field K] {σ τ : cosField x →+* K}
    (h : ∀ v w, σ (cosF x v w) = τ (cosF x v w)) : σ = τ := by
  have le : cosField x ≤ (RingHom.eqLocusField σ τ).map (cosField x).subtype := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨v, w, rfl⟩
    exact ⟨cosF x v w, h v w, rfl⟩
  ext a
  obtain ⟨c, hc, e⟩ := le a.2
  have : c = a := Subtype.ext e
  rw [← this]; exact hc

/-- Congruent images come from the same embedding. -/
theorem image_injective {x x' x'' : V → E} {σ τ : cosField x →+* ℝ} (i' : IsImage x σ x')
    (i'' : IsImage x τ x'') (h : Congruent x' x'') : σ = τ :=
  embedding_ext fun v w => by rw [← i', ← i'', h.cosSq]

theorem isImage_subtype (x : V → E) : IsImage x (cosField x).subtype x := fun _ _ => rfl

theorem SameGraph.refl {x : V → E} (hx : IsKS x) : SameGraph x x :=
  ⟨hx.ne_zero, hx.not_parallel, fun _ _ => Iff.rfl⟩

/-- `F` is also the field of the closed-walk invariants of the library `Fields`. -/
theorem cosField_eq_invariants {x : V → E} (hx : IsKS x) : Fields.coordField x = cosField x := by
  obtain ⟨l, hl, hF⟩ := scaled hx
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    rintro _ ⟨a, m, rfl⟩
    have key : ∀ (m : List V) (a c : V), l a / l c * Fields.walkProd x a (m ++ [c]) ∈ cosField x := by
      intro m
      induction m with
      | nil =>
        intro a c
        have := (cosField x).div_mem (hF a c) (hF c c)
        convert this using 1
        have := hl a; have := hl c
        have : ⟪x c, x c⟫_ℝ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hx.ne_zero c))
        simp only [List.nil_append, Fields.walkProd]
        field_simp
      | cons d m ih =>
        intro a c
        have := (cosField x).mul_mem ((cosField x).div_mem (hF a d) (hF d d)) (ih d c)
        convert this using 1
        have := hl a; have := hl c; have := hl d
        have : ⟪x d, x d⟫_ℝ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hx.ne_zero d))
        simp only [List.cons_append, Fields.walkProd]
        field_simp
    have := key m a a
    rwa [div_self (hl a), one_mul] at this
  · refine Subfield.closure_le.2 ?_
    rintro _ ⟨v, w, rfl⟩
    refine Subfield.subset_closure ⟨v, [w], ?_⟩
    simp only [Fields.invariant, List.cons_append, List.nil_append, Fields.walkProd, mul_one]
    rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, real_inner_comm (x v) (x w),
      div_mul_div_comm, sq, mul_comm ⟪x w, x w⟫_ℝ]

end RealEmbeddings
