import LinearRelations.Flex
import OneCut.Rotate

/-! # The theorem of 049h for a smallest system, and the two placements of a component -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace LinearRelations

variable {V : Type} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {x : V → E}

/-! ### Degrees -/

theorem rootsField_one (D : ℝ) : rootsField K {D} = CosineField.adjoinTwo K (√D) 0 := by
  unfold rootsField CosineField.adjoinTwo
  apply le_antisymm <;> refine Subfield.closure_le.2 ?_
  · rintro r (hr | ⟨-, rfl, rfl⟩)
    exacts [Subfield.subset_closure (Or.inl hr), Subfield.subset_closure (Or.inr (Or.inl rfl))]
  · rintro r (hr | rfl | hr)
    · exact Subfield.subset_closure (Or.inl hr)
    · exact Subfield.subset_closure (Or.inr ⟨D, rfl, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hr]; exact Subfield.zero_mem _

/-- `[K(√D) : K] = 2` if `√D` is not in `K`. -/
theorem degree_rootsField {D : ℝ} (hD : D ∈ K) (h0 : 0 < D) (hn : √D ∉ K) : K.relfinrank (rootsField K {D}) = 2 := by
  rw [rootsField_one]
  exact CosineField.degree_two (by rw [Real.sq_sqrt h0.le]; exact hD) hn K.zero_mem

theorem rayField_kray {p : E} (h : IsKRay K b p) : rayField K b p = K := by
  obtain ⟨q, kq, -, c, hc, rfl⟩ := h.vec
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    rintro r (hr | ⟨i, j, rfl⟩)
    · exact hr
    · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [mul_div_mul_left _ _ hc]; exact K.div_mem (kq i) (kq j)
  · exact fun r hr => Subfield.subset_closure (Or.inl hr)

/-- The field of the whole system from the fields of its rays. -/
theorem allField_le {F : Subfield ℝ} (hK : K ≤ F) (h : ∀ v, rayField K b (x v) ≤ F) : allField K b x ≤ F := by
  refine Subfield.closure_le.2 ?_
  rintro r (hr | ⟨v, i, j, rfl⟩)
  · exact hK hr
  · exact h v (Subfield.subset_closure (Or.inr ⟨i, j, rfl⟩))

theorem rayField_le_all (v : V) : rayField K b (x v) ≤ allField K b x := by
  refine Subfield.closure_mono ?_
  rintro r (hr | ⟨i, j, rfl⟩)
  exacts [Or.inl hr, Or.inr ⟨v, i, j, rfl⟩]

open LocalAngles in
/-- **The degree of a real multiquadratic extension is a power of two.** -/
theorem Multiquadratic.degree {F : Subfield ℝ} (h : Multiquadratic K F) : ∃ m, K.relfinrank F = 2 ^ m := by
  obtain ⟨D, hD, hp, hF⟩ := h
  have le : K ≤ F := fun r hr => by rw [hF]; exact Subfield.subset_closure (Or.inl hr)
  have hle : F ≤ (rootField K).toSubfield := by
    rw [hF]
    refine Subfield.closure_le.2 ?_
    rintro r (hr | ⟨d, hd, rfl⟩)
    · exact RealEmbeddings.root_mem (K.pow_mem hr 2)
    · exact RealEmbeddings.root_mem (by rw [Real.sq_sqrt (hp d hd).1.le]; exact (hp d hd).2)
  have hle' : Subfield.extendScalars le ≤ rootField K := fun r hr => hle hr
  rw [relfinrank_restrict le hle']
  have SF : Real.sqrt '' D ⊆ F := by rw [hF]; exact fun r hr => Subfield.subset_closure (Or.inr hr)
  let T : Set (rootField K) := {r | (r : ℝ) ∈ Real.sqrt '' D}
  have fT : T.Finite := (hD.image _).preimage Subtype.val_injective.injOn
  have e : IntermediateField.restrict hle' = IntermediateField.adjoin K T := by
    apply le_antisymm
    · intro r hr
      have hr' : (r : ℝ) ∈ F := (IntermediateField.mem_restrict hle' r).1 hr
      have le : F ≤ (IntermediateField.adjoin K T).toSubfield.map (rootField K).val.toRingHom := by
        rw [hF]
        refine Subfield.closure_le.2 ?_
        rintro s (hs | hs)
        · exact ⟨algebraMap K (rootField K) ⟨s, hs⟩, IntermediateField.algebraMap_mem _ _, rfl⟩
        · exact ⟨⟨s, hle (SF hs)⟩, IntermediateField.subset_adjoin K _ hs, rfl⟩
      obtain ⟨s, hs, e⟩ := le hr'
      rwa [← show s = r from Subtype.ext e]
    · refine IntermediateField.adjoin_le_iff.2 fun r hr => ?_
      exact (IntermediateField.mem_restrict hle' _).2 (SF hr)
  have : FiniteDimensional K (IntermediateField.restrict hle') := by
    rw [e]
    have := fT.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  exact finrank_two_pow (rootField_sq K) _

/-! ### All rays on `K`-planes -/

theorem third_of_critical [Fintype V] (hx : OneCut.RayCritical x) (v : V) : Third x v := by
  have hc : Critical (orthGraph x) := ⟨hx.ks.uncol, hx.needed⟩
  obtain ⟨p, q, h1, h2, h3⟩ := hc.in_triangle v
  obtain ⟨w, h4, h5, h6⟩ := hc.third h1 h2 h3
  exact ⟨p, q, w, h1, h2, h3, h4, h5, h6⟩

theorem noCollision_of_smallest [Fintype V] (h : IsSmallestKS x) : NoCollision x :=
  fun _ hy _ _ hvw r => hy.injective h hvw r

/-- The fields of all rays, without a hypothesis on the number of rays: only `NoCollision` and `Third` are used. -/
theorem multiquadratic_of [Finite V] (hG : GramIn K b) (hx : ∀ v, x v ≠ 0) (nc : NoCollision x) (h3 : ∀ v, Third x v)
    (hpl : ∀ v, OnKPlane K b (x v)) : Multiquadratic K (allField K b x) := by
  classical
  have H : ∀ v, ∃ D : ℝ, v ∉ kRays K b x → D ∈ K ∧ 0 < D ∧ rayField K b (x v) = rootsField K {D} := fun v => by
    by_cases hv : v ∈ kRays K b x
    · exact ⟨0, fun h => absurd hv h⟩
    · obtain ⟨D, h1, h2, -, h4⟩ := component_quadratic hG hx nc hv (h3 v) fun w _ => hpl w
      exact ⟨D, fun _ => ⟨h1, h2, h4 v (component_self hv)⟩⟩
  choose D hD using H
  refine ⟨D '' (kRays K b x)ᶜ, (Set.toFinite _).image _, ?_, le_antisymm (allField_le ?_ fun v => ?_) (Subfield.closure_le.2 ?_)⟩
  · rintro _ ⟨v, hv, rfl⟩; exact ⟨(hD v hv).2.1, (hD v hv).1⟩
  · exact fun r hr => Subfield.subset_closure (Or.inl hr)
  · by_cases hv : v ∈ kRays K b x
    · rw [rayField_kray hv]; exact fun r hr => Subfield.subset_closure (Or.inl hr)
    · rw [(hD v hv).2.2]
      exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Set.singleton_subset_iff.2 ⟨v, hv, rfl⟩)))
  · rintro r (hr | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hr)
    · refine rayField_le_all v ?_
      rw [(hD v hv).2.2]; exact Subfield.subset_closure (Or.inr ⟨_, rfl, rfl⟩)

/-! ### The two placements of a component -/

/-- `y` is a placement of the component `C` of `x` on the same `K`-planes, with all right angles inside `C`. -/
structure Placed (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x : V → E) (C : Set V) (y : V → E) : Prop where
  ne_zero : ∀ v, y v ≠ 0
  plane : ∀ v ∈ C, ∀ n, IsKRay K b n → ⟪n, x v⟫_ℝ = 0 → ⟪n, y v⟫_ℝ = 0
  orth : ∀ v ∈ C, ∀ w ∈ C, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0

theorem three_roots {α β γ s₁ t₁ s₂ t₂ s₃ t₃ : ℝ} (h1 : s₁ ^ 2 * α + s₁ * t₁ * β + t₁ ^ 2 * γ = 0)
    (h2 : s₂ ^ 2 * α + s₂ * t₂ * β + t₂ ^ 2 * γ = 0) (h3 : s₃ ^ 2 * α + s₃ * t₃ * β + t₃ ^ 2 * γ = 0)
    (hn : ¬(α = 0 ∧ β = 0 ∧ γ = 0)) : s₁ * t₂ - s₂ * t₁ = 0 ∨ s₁ * t₃ - s₃ * t₁ = 0 ∨ s₂ * t₃ - s₃ * t₂ = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  have n := mul_ne_zero (mul_ne_zero n1 n2) n3
  refine hn ⟨(mul_eq_zero.1 (?_ : _ * α = 0)).resolve_left n, (mul_eq_zero.1 (?_ : _ * β = 0)).resolve_left n,
    (mul_eq_zero.1 (?_ : _ * γ = 0)).resolve_left n⟩
  · linear_combination (s₂ * t₂ * t₃ ^ 2 - t₂ ^ 2 * (s₃ * t₃)) * h1 - (s₁ * t₁ * t₃ ^ 2 - t₁ ^ 2 * (s₃ * t₃)) * h2 +
      (s₁ * t₁ * t₂ ^ 2 - t₁ ^ 2 * (s₂ * t₂)) * h3
  · linear_combination -(s₂ ^ 2 * t₃ ^ 2 - t₂ ^ 2 * s₃ ^ 2) * h1 + (s₁ ^ 2 * t₃ ^ 2 - t₁ ^ 2 * s₃ ^ 2) * h2 -
      (s₁ ^ 2 * t₂ ^ 2 - t₁ ^ 2 * s₂ ^ 2) * h3
  · linear_combination (s₂ ^ 2 * (s₃ * t₃) - s₂ * t₂ * s₃ ^ 2) * h1 - (s₁ ^ 2 * (s₃ * t₃) - s₁ * t₁ * s₃ ^ 2) * h2 +
      (s₁ ^ 2 * (s₂ * t₂) - s₁ * t₁ * s₂ ^ 2) * h3

/-- Two multiples of proportional combinations are multiples of each other. -/
theorem agree {p q a d : E} {s t s' t' : ℝ} (hp : ∃ r : ℝ, p = r • (s • a + t • d)) (hq : ∃ r : ℝ, q = r • (s' • a + t' • d))
    (p0 : p ≠ 0) (h : s * t' - s' * t = 0) : ∃ r : ℝ, q = r • p := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨r', rfl⟩ := hq
  have r0 : r ≠ 0 := by rintro rfl; simp at p0
  by_cases hs : s = 0
  · have ht : t ≠ 0 := by rintro rfl; rw [hs] at p0; simp at p0
    have s' : s' = 0 := by
      rw [hs, zero_mul, zero_sub, neg_eq_zero] at h; exact (mul_eq_zero.1 h).resolve_right ht
    refine ⟨r' * t' / (r * t), ?_⟩
    rw [hs, s', zero_smul, zero_add, zero_add, smul_smul, smul_smul, smul_smul]
    congr 1; field_simp
  · refine ⟨r' * s' / (r * s), ?_⟩
    have e : t' = s' * t / s := by field_simp; linarith
    rw [e]
    simp only [smul_add, smul_smul]
    congr 2 <;> field_simp

/-- **At most two placements** of a component on the given planes: of any three, two agree on the whole component.  The other
labels play no part. -/
theorem two_placements (hG : GramIn K b) (hx : ∀ v, x v ≠ 0) (nc : NoCollision x) {v₀ : V} (h₀ : v₀ ∉ kRays K b x)
    (h3 : Third x v₀) (hpl : ∀ v ∈ component x (kRays K b x) v₀, OnKPlane K b (x v)) {y₁ y₂ y₃ : V → E}
    (p₁ : Placed K b x (component x (kRays K b x) v₀) y₁) (p₂ : Placed K b x (component x (kRays K b x) v₀) y₂)
    (p₃ : Placed K b x (component x (kRays K b x) v₀) y₃) :
    (∀ v ∈ component x (kRays K b x) v₀, ∃ r : ℝ, y₂ v = r • y₁ v) ∨
    (∀ v ∈ component x (kRays K b x) v₀, ∃ r : ℝ, y₃ v = r • y₁ v) ∨
    ∀ v ∈ component x (kRays K b x) v₀, ∃ r : ℝ, y₃ v = r • y₂ v := by
  obtain ⟨u, hu, A, D, hp, v, hv, w, hw, hvw, hn⟩ := component_equation hG hx nc h₀ h3 hpl
  have mem : v₀ ∈ component x (kRays K b x) v₀ := component_self h₀
  obtain ⟨n, kn, n0, hn0⟩ := exists_normal hG (hpl v₀ mem)
  have kr : IsKRay K b n := isKRay_iff.2 ⟨n0, n, kn, 1, (one_smul _ _).symm⟩
  obtain ⟨s1, s2⟩ := (hp v₀ mem).1.split hG hu kr (by rw [real_inner_comm]; exact hn0)
  have par : ∀ y, Placed K b x (component x (kRays K b x) v₀) y → ∃ s t : ℝ,
      (∀ v ∈ component x (kRays K b x) v₀, ∃ r : ℝ, y v = r • (s • A v + t • D v)) ∧
      s ^ 2 * ⟪A v, A w⟫_ℝ + s * t * (⟪A v, D w⟫_ℝ + ⟪D v, A w⟫_ℝ) + t ^ 2 * ⟪D v, D w⟫_ℝ = 0 := by
    intro y hy
    obtain ⟨s, t, h⟩ := span_plane (p := y v₀) n0 (by rw [real_inner_comm]; exact s1) (by rw [real_inner_comm]; exact s2)
      ((hp v₀ mem).1.indep (hx v₀) h₀) (hy.plane v₀ mem n kr hn0)
    have all : ∀ v ∈ component x (kRays K b x) v₀, ∃ r : ℝ, y v = r • (s • A v + t • D v) := fun v hv =>
      (hp v hv).2 y s t hy.ne_zero hy.plane hy.orth ⟨1, by rw [one_smul]; exact h⟩
    refine ⟨s, t, all, ?_⟩
    obtain ⟨r, hr⟩ := all v hv
    obtain ⟨r', hr'⟩ := all w hw
    have r0 : r ≠ 0 := by rintro rfl; exact hy.ne_zero v (by rw [hr, zero_smul])
    have r0' : r' ≠ 0 := by rintro rfl; exact hy.ne_zero w (by rw [hr', zero_smul])
    have o := hy.orth v hv w hw hvw
    rw [hr, hr', real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right r0, or_iff_right r0',
      pair_expand] at o
    exact o
  obtain ⟨s₁, t₁, a₁, e₁⟩ := par y₁ p₁
  obtain ⟨s₂, t₂, a₂, e₂⟩ := par y₂ p₂
  obtain ⟨s₃, t₃, a₃, e₃⟩ := par y₃ p₃
  rcases three_roots e₁ e₂ e₃ hn with h | h | h
  · exact Or.inl fun v hv => agree (a₁ v hv) (a₂ v hv) (p₁.ne_zero v) h
  · exact Or.inr (Or.inl fun v hv => agree (a₁ v hv) (a₃ v hv) (p₁.ne_zero v) h)
  · exact Or.inr (Or.inr fun v hv => agree (a₂ v hv) (a₃ v hv) (p₂.ne_zero v) h)

/-- **The other placement exists**: one component can be conjugated alone, with all other rays fixed.  All right angles of
`x` are kept (so nothing collides), and every ray of the component changes. -/
theorem conjugate_placement (hG : GramIn K b) (hx : ∀ v, x v ≠ 0) (nc : NoCollision x) {v₀ : V} (h₀ : v₀ ∉ kRays K b x)
    (h3 : Third x v₀) (hpl : ∀ v ∈ component x (kRays K b x) v₀, OnKPlane K b (x v)) :
    ∃ y : V → E, RealEmbeddings.Assignment x y ∧ Placed K b x (component x (kRays K b x) v₀) y ∧
      (∀ v ∉ component x (kRays K b x) v₀, y v = x v) ∧
      ∀ v ∈ component x (kRays K b x) v₀, ∀ r : ℝ, y v ≠ r • x v := by
  classical
  obtain ⟨u, hu, A, D, hp, v, hv, w, hw, hvw, hn⟩ := component_equation hG hx nc h₀ h3 hpl
  obtain ⟨pv, -⟩ := hp v hv
  obtain ⟨pw, -⟩ := hp w hw
  have eq := edge_equation pv pw hvw.2
  have kα := pv.left.inner hG pw.left
  have kβ := K.add_mem (pv.left.inner hG pw.right) (pv.right.inner hG pw.left)
  have kγ := pv.right.inner hG pw.right
  set α := ⟪A v, A w⟫_ℝ
  set β := ⟪A v, D w⟫_ℝ + ⟪D v, A w⟫_ℝ
  set γ := ⟪D v, D w⟫_ℝ
  have g0 : γ ≠ 0 := fun hg => by
    obtain ⟨h1, h2⟩ := split_zero hu kα kβ (by rw [hg] at eq; linarith)
    exact hn ⟨h1, h2, hg⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = -β / γ - u := ⟨_, rfl⟩
  have sum : γ * (u + u') = -β := by rw [hu']; field_simp; ring
  have ne : u' ≠ u := fun h => by
    rw [h] at sum
    refine hu ?_
    rw [show u = -β / (2 * γ) by field_simp; linarith]
    exact K.div_mem (K.neg_mem kβ) (K.mul_mem (by simp) kγ)
  -- every equation over `K` that holds at `u` holds at `u'`
  have conj : ∀ α' ∈ K, ∀ β' ∈ K, ∀ γ' ∈ K, α' + β' * u + γ' * u ^ 2 = 0 → α' + β' * u' + γ' * u' ^ 2 = 0 := by
    intro α' h1 β' h2 γ' h3 e
    obtain ⟨e1, e2⟩ := split_zero (α := γ * α' - γ' * α) (β := γ * β' - γ' * β) hu
      (K.sub_mem (K.mul_mem kγ h1) (K.mul_mem h3 kα)) (K.sub_mem (K.mul_mem kγ h2) (K.mul_mem h3 kβ))
      (by linear_combination γ * e - γ' * eq)
    have r : α + β * u' + γ * u' ^ 2 = 0 := by linear_combination eq + (u' - u) * sum
    refine (mul_eq_zero.1 (?_ : γ * _ = 0)).resolve_left g0
    linear_combination e1 + u' * e2 + γ' * r
  let y : V → E := fun v => if v ∈ component x (kRays K b x) v₀ then A v + u' • D v else x v
  have yin : ∀ v ∈ component x (kRays K b x) v₀, y v = A v + u' • D v := fun v h => ite_eq_left h
  have yout : ∀ v ∉ component x (kRays K b x) v₀, y v = x v := fun v h => ite_eq_right h
  have y0 : ∀ v, y v ≠ 0 := fun v => by
    by_cases h : v ∈ component x (kRays K b x) v₀
    · rw [yin v h]
      exact fun h' => one_ne_zero ((hp v h).1.indep (hx v) (component_sub (S := kRays K b x) h) 1 u'
        (by rw [one_smul]; exact h')).1
    · rw [yout v h]; exact hx v
  have inn : ∀ v ∈ component x (kRays K b x) v₀, ∀ w ∈ component x (kRays K b x) v₀, (orthGraph x).Adj v w →
      ⟪y v, y w⟫_ℝ = 0 := fun v hv w hw h => by
    obtain ⟨qv, -⟩ := hp v hv
    obtain ⟨qw, -⟩ := hp w hw
    have e := conj _ (qv.left.inner hG qw.left) _ (K.add_mem (qv.left.inner hG qw.right) (qv.right.inner hG qw.left)) _
      (qv.right.inner hG qw.right) (edge_equation qv qw h.2)
    have := pair_expand (A v) (D v) (A w) (D w) 1 u'
    rw [one_smul, one_smul] at this
    rw [yin v hv, yin w hw, this]; linear_combination e
  have mix : ∀ v ∈ component x (kRays K b x) v₀, ∀ n, IsKRay K b n → ⟪x v, n⟫_ℝ = 0 → ⟪y v, n⟫_ℝ = 0 := fun v hv n hn o => by
    obtain ⟨h1, h2⟩ := (hp v hv).1.split hG hu hn o
    rw [yin v hv, inner_add_left, real_inner_smul_left, h1, h2]; ring
  refine ⟨y, ⟨y0, fun p q hpq o => ?_⟩, ⟨y0, fun v hv n hn o => ?_, inn⟩, yout, fun v hv r h => ?_⟩
  · by_cases h1 : p ∈ component x (kRays K b x) v₀ <;> by_cases h2 : q ∈ component x (kRays K b x) v₀
    · exact inn p h1 q h2 ⟨hpq, o⟩
    · rw [yout q h2]; exact mix p h1 _ (component_out (S := kRays K b x) h1 h2 ⟨hpq, o⟩) o
    · rw [yout p h1, real_inner_comm]
      have o' : ⟪x q, x p⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
      exact mix q h2 _ (component_out (S := kRays K b x) h2 h1 ⟨hpq.symm, o'⟩) o'
    · rw [yout p h1, yout q h2]; exact o
  · rw [real_inner_comm]; exact mix v hv n hn (by rw [real_inner_comm]; exact o)
  · have hi := (hp v hv).1.indep (hx v) (component_sub (S := kRays K b x) hv)
    obtain ⟨-, -, c, hc, e⟩ := (hp v hv).1
    rw [yin v hv, e] at h
    obtain ⟨h1, h2⟩ := hi (1 - r * c) (u' - r * c * u) (by
      rw [show (1 - r * c) • A v + (u' - r * c * u) • D v = (A v + u' • D v) - r • c • (A v + u • D v) by module, h, sub_self])
    exact ne (by linear_combination h2 - u * h1)

end LinearRelations
