import OneOffPlanes.Motion

/-!
# One ray off the prescribed planes costs at most degree four: main theorems (math-model 072d)

`x` is a Kochen-Specker system of least size.  No other hypothesis is used; in particular no computer search.

* `component_field`, `component_degree`: the field theorem for one component, for any placement `y` of the right angles of `x` (for the system itself:
  `y = x`, `component_degree_self`);
* `one_exception`: only one ray of the whole system lies on no `K`-plane;
* `two_escape`, `two_without_stationary_neighbour`, `two_escape_frame`: the motion statement.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations

namespace OneOffPlanes

variable {V : Type} [Fintype V] {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {x y : V → E}

/-! ### The field theorem (sections 1 and 2) -/

/-- **The field of a component is `K(u)`.**  Suppose all rays of the component of `v₀` lie on `K`-planes, except perhaps `v`.  Then `u` has degree at
most 4 over `K`; at most 3 if the component without `v` is connected; at most 2 if there is no exception. -/
theorem component_field (hx : IsSmallestKS x) (hG : GramIn K b) (hy : RealEmbeddings.Assignment x y) {v₀ : V} (h₀ : ¬IsKRay K b (y v₀)) (v : V)
    (hpl : ∀ w ∈ component x (kRays K b y) v₀, w ≠ v → OnKPlane K b (y w)) :
    ∃ u, u ∉ K ∧ partField K b y (component x (kRays K b y) v₀) = Subfield.closure ((K : Set ℝ) ∪ {u}) ∧ RootOfDegree K 4 u ∧
      (ConnectedWithout x (kRays K b y) (component x (kRays K b y) v₀) v → RootOfDegree K 3 u) ∧
      ((∀ w ∈ component x (kRays K b y) v₀, OnKPlane K b (y w)) → RootOfDegree K 2 u) := by
  have h3 := third_of_critical (OneCut.rayCritical_of_smallest hx)
  have nc := noCollision_of_smallest hx
  have up : ∀ {m n u}, m ≤ n → RootOfDegree K m u → RootOfDegree K n u := fun h ⟨p, h1, h2, h3⟩ => ⟨p, h1, h2.trans h, h3⟩
  by_cases hall : ∀ w ∈ component x (kRays K b y) v₀, OnKPlane K b (y w)
  · obtain ⟨u, h1, h2, e⟩ := component_all hG nc h3 hy h₀ hall
    exact ⟨u, h1, e, up (by norm_num) h2, fun _ => up (by norm_num) h2, fun _ => h2⟩
  · have hv : v ∈ component x (kRays K b y) v₀ ∧ ¬OnKPlane K b (y v) := by
      push Not at hall
      obtain ⟨w, hw, h⟩ := hall
      have : w = v := by by_contra hne; exact h (hpl w hw hne)
      exact this ▸ ⟨hw, h⟩
    have e : component x (kRays K b y) v₀ = component x (kRays K b y) v :=
      Set.ext fun w => ⟨component_trans (component_symm hv.1), component_trans hv.1⟩
    rw [e] at hpl hall ⊢
    obtain ⟨u, h1, h2, h3, h4⟩ := component_one hG hx.ks.ne_zero nc h3 hy hv.2 (component_sub hv.1) hpl
    exact ⟨u, h1, h4, h2, h3, fun h => absurd h hall⟩

/-- The degree of `K(u)`. -/
theorem degree_le {n : ℕ} {u : ℝ} (h : RootOfDegree K n u) : K.relfinrank (Subfield.closure ((K : Set ℝ) ∪ {u})) ≠ 0 ∧
    K.relfinrank (Subfield.closure ((K : Set ℝ) ∪ {u})) ≤ n := by
  obtain ⟨p, p0, hp, hu⟩ := h
  have le : K ≤ Subfield.closure ((K : Set ℝ) ∪ {u}) := fun r hr => Subfield.subset_closure (Or.inl hr)
  have int : IsIntegral K u := (show IsAlgebraic K u from ⟨p, p0, hu⟩).isIntegral
  have e : Subfield.extendScalars le = IntermediateField.adjoin K {u} := by
    apply IntermediateField.toSubfield_injective
    rw [IntermediateField.adjoin_toSubfield]
    show Subfield.closure ((K : Set ℝ) ∪ {u}) = _
    congr 2
    ext r; exact ⟨fun hr => ⟨⟨r, hr⟩, rfl⟩, fun ⟨s, hs⟩ => hs ▸ s.2⟩
  rw [Subfield.relfinrank_eq_finrank_of_le le, e, IntermediateField.adjoin.finrank int]
  exact ⟨(minpoly.natDegree_pos int).ne', (Polynomial.natDegree_le_of_dvd (minpoly.dvd K u hu) p0).trans hp⟩

/-- **The degree of the component field** (`relfinrank` is 0 for an infinite degree, so the first part says that it is finite). -/
theorem component_degree (hx : IsSmallestKS x) (hG : GramIn K b) (hy : RealEmbeddings.Assignment x y) {v₀ : V} (h₀ : ¬IsKRay K b (y v₀)) (v : V)
    (hpl : ∀ w ∈ component x (kRays K b y) v₀, w ≠ v → OnKPlane K b (y w)) :
    K.relfinrank (partField K b y (component x (kRays K b y) v₀)) ≠ 0 ∧
    K.relfinrank (partField K b y (component x (kRays K b y) v₀)) ≤ 4 ∧
    (ConnectedWithout x (kRays K b y) (component x (kRays K b y) v₀) v →
      K.relfinrank (partField K b y (component x (kRays K b y) v₀)) ≤ 3) ∧
    ((∀ w ∈ component x (kRays K b y) v₀, OnKPlane K b (y w)) → K.relfinrank (partField K b y (component x (kRays K b y) v₀)) ≤ 2) := by
  obtain ⟨u, -, e, h4, h3, h2⟩ := component_field hx hG hy h₀ v hpl
  rw [e]
  exact ⟨(degree_le h4).1, (degree_le h4).2, fun h => (degree_le (h3 h)).2, fun h => (degree_le (h2 h)).2⟩

/-- **The theorem of the text**, for the system itself. -/
theorem component_degree_self (hx : IsSmallestKS x) (hG : GramIn K b) {v₀ : V} (h₀ : ¬IsKRay K b (x v₀)) (v : V)
    (hpl : ∀ w ∈ component x (kRays K b x) v₀, w ≠ v → OnKPlane K b (x w)) :
    K.relfinrank (partField K b x (component x (kRays K b x) v₀)) ≠ 0 ∧ K.relfinrank (partField K b x (component x (kRays K b x) v₀)) ≤ 4 :=
  have h := component_degree hx hG ⟨hx.ks.ne_zero, fun _ _ _ h => h⟩ h₀ v hpl
  ⟨h.1, h.2.1⟩

/-- **Only one ray `v` of the whole system has three coordinates that are linearly independent over `K`**: all coordinate ratios lie in the field
generated by one number `u` of degree at most 4 and square roots of positive elements of `K`. -/
theorem one_exception (hx : IsSmallestKS x) (hG : GramIn K b) (v : V) (hpl : ∀ w, w ≠ v → OnKPlane K b (x w)) :
    ∃ (u : ℝ) (D : Set ℝ), RootOfDegree K 4 u ∧ D.Finite ∧ (∀ d ∈ D, 0 < d ∧ d ∈ K) ∧
      allField K b x = Subfield.closure ((K : Set ℝ) ∪ ({u} ∪ Real.sqrt '' D)) := by
  classical
  have hy : RealEmbeddings.Assignment x x := ⟨hx.ks.ne_zero, fun _ _ _ h => h⟩
  have h3 := third_of_critical (OneCut.rayCritical_of_smallest hx)
  have nc := noCollision_of_smallest hx
  set S := kRays K b x with hS
  -- the number `u`
  obtain ⟨u, hu, inU, Uin⟩ : ∃ u, RootOfDegree K 4 u ∧ (∀ w ∈ component x S v, rayField K b (x w) ≤ Subfield.closure ((K : Set ℝ) ∪ {u})) ∧
      u ∈ allField K b x := by
    by_cases hv : IsKRay K b (x v)
    · refine ⟨0, ⟨Polynomial.X, Polynomial.X_ne_zero, by simp, by simp⟩, fun w hw => ?_, Subfield.zero_mem _⟩
      obtain ⟨h, -⟩ := hw
      exact absurd hv h
    · obtain ⟨u, -, e, h4, -⟩ := component_field hx hG hy hv v fun w _ hw => hpl w hw
      refine ⟨u, h4, fun w hw => ?_, ?_⟩
      · rw [← e]
        refine Subfield.closure_mono ?_
        rintro r (hr | ⟨i, j, rfl⟩)
        exacts [Or.inl hr, Or.inr ⟨w, hw, i, j, rfl⟩]
      · have : u ∈ partField K b x (component x S v) := by rw [e]; exact Subfield.subset_closure (Or.inr rfl)
        refine Subfield.closure_mono ?_ this
        rintro r (hr | ⟨w, -, i, j, rfl⟩)
        exacts [Or.inl hr, Or.inr ⟨w, i, j, rfl⟩]
  -- the square roots
  have H : ∀ w, ∃ D : ℝ, w ∉ S → w ∉ component x S v → D ∈ K ∧ 0 < D ∧ rayField K b (x w) = rootsField K {D} := fun w => by
    by_cases hw : w ∈ S
    · exact ⟨0, fun h => absurd hw h⟩
    by_cases hc : w ∈ component x S v
    · exact ⟨0, fun _ h => absurd hc h⟩
    obtain ⟨D, h1, h2, -, h4⟩ := component_quadratic hG hx.ks.ne_zero nc hw (h3 w) fun w' hw' =>
      hpl w' fun e => hc (component_symm (e ▸ hw'))
    exact ⟨D, fun _ _ => ⟨h1, h2, h4 w (component_self hw)⟩⟩
  choose D hD using H
  refine ⟨u, D '' {w | w ∉ S ∧ w ∉ component x S v}, hu, (Set.toFinite _).image _, ?_, le_antisymm (allField_le ?_ fun w => ?_)
    (Subfield.closure_le.2 ?_)⟩
  · rintro _ ⟨w, hw, rfl⟩; exact ⟨(hD w hw.1 hw.2).2.1, (hD w hw.1 hw.2).1⟩
  · exact fun r hr => Subfield.subset_closure (Or.inl hr)
  · by_cases hw : w ∈ S
    · rw [rayField_kray hw]; exact fun r hr => Subfield.subset_closure (Or.inl hr)
    by_cases hc : w ∈ component x S v
    · exact (inU w hc).trans (Subfield.closure_mono (Set.union_subset_union_right _ Set.subset_union_left))
    · rw [(hD w hw hc).2.2]
      refine Subfield.closure_mono (Set.union_subset_union_right _ (?_ : Real.sqrt '' {D w} ⊆ _))
      exact (Set.image_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem D (show w ∈ {w | w ∉ S ∧ w ∉ component x S v} from ⟨hw, hc⟩)))).trans Set.subset_union_right
  · rintro r (hr | hr | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hr)
    · rw [Set.mem_singleton_iff.1 hr]; exact Uin
    · refine rayField_le_all w ?_
      rw [(hD w hw.1 hw.2).2.2]; exact Subfield.subset_closure (Or.inr ⟨_, rfl, rfl⟩)

/-! ### Motions (section 3) -/

/-- **Two rays escape every fixed plane.**  During the times `J` (any interval; more generally any connected set of times) the rays move continuously and keep all
right angles of `x`.  In every connected component of the rays that change their direction during `J` there are two different rays whose trajectories during
`J` each span the space. -/
theorem two_escape (hx : IsSmallestKS x) {J : Set ℝ} (hJ : IsPreconnected J) {y : ℝ → V → E} (hy : Motion x J y) {v₀ : V}
    (h₀ : v₀ ∉ stationary y J) : ∃ v ∈ component x (stationary y J) v₀, ∃ w ∈ component x (stationary y J) v₀, v ≠ w ∧
      Submodule.span ℝ ((fun t => y t v) '' J) = ⊤ ∧ Submodule.span ℝ ((fun t => y t w) '' J) = ⊤ := by
  obtain ⟨v, hv, w, hw, hne, h1, h2⟩ := two_escape_of hx.ks.ne_zero (noCollision_of_smallest hx)
    (third_of_critical (OneCut.rayCritical_of_smallest hx)) hJ hy h₀
  exact ⟨v, hv, w, hw, hne, (escapes_iff_span y J v).1 h1, (escapes_iff_span y J w).1 h2⟩

/-- **Every open subinterval** of the time of the motion, with the components of that subinterval. -/
theorem two_escape_subinterval (hx : IsSmallestKS x) {J : Set ℝ} {y : ℝ → V → E} (hy : Motion x J y) {s t : ℝ} (hst : Set.Ioo s t ⊆ J) {v₀ : V}
    (h₀ : v₀ ∉ stationary y (Set.Ioo s t)) : ∃ v ∈ component x (stationary y (Set.Ioo s t)) v₀,
      ∃ w ∈ component x (stationary y (Set.Ioo s t)) v₀, v ≠ w ∧
      Submodule.span ℝ ((fun r => y r v) '' Set.Ioo s t) = ⊤ ∧ Submodule.span ℝ ((fun r => y r w) '' Set.Ioo s t) = ⊤ :=
  two_escape hx isPreconnected_Ioo ⟨fun v => (hy.cont v).mono hst, fun r hr => hy.placed r (hst hr)⟩ h₀

/-- **Two rays of the component have no stationary neighbour.** -/
theorem two_without_stationary_neighbour (hx : IsSmallestKS x) {J : Set ℝ} (hJ : IsPreconnected J) {y : ℝ → V → E} (hy : Motion x J y) {v₀ : V}
    (h₀ : v₀ ∉ stationary y J) : ∃ v ∈ component x (stationary y J) v₀, ∃ w ∈ component x (stationary y J) v₀, v ≠ w ∧
      (∀ h, (orthGraph x).Adj v h → h ∉ stationary y J) ∧ ∀ h, (orthGraph x).Adj w h → h ∉ stationary y J := by
  obtain ⟨v, hv, w, hw, hne, h1, h2⟩ := two_escape_of hx.ks.ne_zero (noCollision_of_smallest hx)
    (third_of_critical (OneCut.rayCritical_of_smallest hx)) hJ hy h₀
  obtain ⟨t₀, ht₀⟩ : J.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact h₀ fun s hs => absurd hs (by rw [h]; exact Set.notMem_empty s)
  have key : ∀ v, Escapes y J v → ∀ h, (orthGraph x).Adj v h → h ∉ stationary y J := fun v hv h a hs => by
    obtain ⟨t, ht, n⟩ := hv (y t₀ h) ((hy.placed t₀ ht₀).ne_zero h)
    obtain ⟨r, hr⟩ := hs t ht t₀ ht₀
    refine n ?_
    rw [hr, real_inner_smul_left, real_inner_comm, (hy.placed t ht).orth v h a.1 a.2, mul_zero]
  exact ⟨v, hv, w, hw, hne, key v h1, key w h2⟩

omit [Fintype V] in
/-- A motion seen from a **moving frame** `R t` is again a motion, so the theorems above hold in every moving frame. -/
theorem Motion.frame {J : Set ℝ} {y : ℝ → V → E} (hy : Motion x J y) {R : ℝ → E ≃ₗᵢ[ℝ] E} (hR : ∀ p, ContinuousOn (fun t => R t p) J) :
    Motion x J fun t v => R t (y t v) := by
  refine ⟨fun v s hs => ?_, fun t ht => ⟨fun v h => (hy.placed t ht).ne_zero v ((R t).map_eq_zero_iff.1 h), fun v w hne o => ?_⟩⟩
  · have h1 : Filter.Tendsto (fun t => ‖y t v - y s v‖ + ‖R t (y s v) - R s (y s v)‖) (nhdsWithin s J) (nhds 0) := by
      have a := ((hy.cont v s hs).sub (continuousWithinAt_const (b := y s v))).norm
      have c := ((hR (y s v) s hs).sub (continuousWithinAt_const (b := R s (y s v)))).norm
      have e := Filter.Tendsto.add a c
      simp only [Pi.sub_apply, sub_self, norm_zero, add_zero] at e
      exact e
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h1)
    calc ‖R t (y t v) - R s (y s v)‖ = ‖R t (y t v - y s v) + (R t (y s v) - R s (y s v))‖ := by rw [map_sub]; congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by rw [LinearIsometryEquiv.norm_map])
  · rw [LinearIsometryEquiv.inner_map_map]; exact (hy.placed t ht).orth v w hne o

/-- **The motion theorem in a moving frame**: stationary, component and span are all meant in the frame `R`. -/
theorem two_escape_frame (hx : IsSmallestKS x) {J : Set ℝ} (hJ : IsPreconnected J) {y : ℝ → V → E} (hy : Motion x J y) {R : ℝ → E ≃ₗᵢ[ℝ] E}
    (hR : ∀ p, ContinuousOn (fun t => R t p) J) {v₀ : V} (h₀ : v₀ ∉ stationary (fun t v => R t (y t v)) J) :
    ∃ v ∈ component x (stationary (fun t v => R t (y t v)) J) v₀, ∃ w ∈ component x (stationary (fun t v => R t (y t v)) J) v₀, v ≠ w ∧
      Submodule.span ℝ ((fun t => R t (y t v)) '' J) = ⊤ ∧ Submodule.span ℝ ((fun t => R t (y t w)) '' J) = ⊤ :=
  two_escape hx hJ (hy.frame hR) h₀

end OneOffPlanes
