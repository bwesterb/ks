import Symmetry.Statement

/-!
Geometry of ℝ³ used in the reduction: two non-parallel vectors have exactly one common
perpendicular ray; an orthogonal map fixing two non-parallel vectors and a common
perpendicular is the identity.
-/

open scoped InnerProductSpace Classical

namespace KSSym

lemma mul_app (a b : E ≃ₗᵢ[ℝ] E) (x : E) : (a * b) x = a (b x) := rfl

lemma linInd_pair {a1 a2 : E} (h1 : a1 ≠ 0) (h2 : ∀ r : ℝ, a2 ≠ r • a1) :
    LinearIndependent ℝ ![a1, a2] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have ht : t = 0 := by
    by_contra ht
    apply h2 (-s / t)
    have e : t • a2 = -(s • a1) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hst
    calc a2 = t⁻¹ • (t • a2) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = (-s / t) • a1 := by
        rw [e, smul_neg, smul_smul, ← neg_smul]; congr 1; field_simp
  subst ht
  simp only [zero_smul, add_zero, smul_eq_zero] at hst
  exact ⟨hst.resolve_right h1, rfl⟩

lemma finrank_orth_pair {a1 a2 : E} (h1 : a1 ≠ 0) (h2 : ∀ r : ℝ, a2 ≠ r • a1) :
    Module.finrank ℝ ↥(Submodule.span ℝ (Set.range ![a1, a2]))ᗮ = 1 := by
  have hli := linInd_pair h1 h2
  have h := finrank_span_eq_card hli
  have h3 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range ![a1, a2]))
  have h4 : Module.finrank ℝ E = 3 := by simp
  simp only [Fintype.card_fin] at h
  omega

lemma mem_orth_pair {a1 a2 b : E} (h1 : ⟪a1, b⟫_ℝ = 0) (h2 : ⟪a2, b⟫_ℝ = 0) :
    b ∈ (Submodule.span ℝ (Set.range ![a1, a2]))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.union_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul r x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- Two non-parallel vectors have at most one common perpendicular ray. -/
lemma common_perp {a1 a2 b1 b2 : E} (h1 : a1 ≠ 0) (h2 : ∀ r : ℝ, a2 ≠ r • a1)
    (hb1 : b1 ≠ 0) (h11 : ⟪a1, b1⟫_ℝ = 0) (h21 : ⟪a2, b1⟫_ℝ = 0)
    (h12 : ⟪a1, b2⟫_ℝ = 0) (h22 : ⟪a2, b2⟫_ℝ = 0) : ∃ r : ℝ, b2 = r • b1 := by
  have hf := finrank_orth_pair h1 h2
  have hne : (⟨b1, mem_orth_pair h11 h21⟩ :
      ↥(Submodule.span ℝ (Set.range ![a1, a2]))ᗮ) ≠ 0 := by
    intro h; exact hb1 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hf ⟨b2, mem_orth_pair h12 h22⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Two non-parallel vectors have a common perpendicular. -/
lemma exists_perp {a1 a2 : E} (h1 : a1 ≠ 0) (h2 : ∀ r : ℝ, a2 ≠ r • a1) :
    ∃ u : E, u ≠ 0 ∧ ⟪a1, u⟫_ℝ = 0 ∧ ⟪a2, u⟫_ℝ = 0 := by
  have hf := finrank_orth_pair h1 h2
  have hpos : 0 < Module.finrank ℝ ↥(Submodule.span ℝ (Set.range ![a1, a2]))ᗮ := by omega
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  refine ⟨u, fun h => hu (Subtype.ext h), ?_, ?_⟩
  · exact (Submodule.mem_orthogonal _ _).1 u.2 a1 (Submodule.subset_span (by simp))
  · exact (Submodule.mem_orthogonal _ _).1 u.2 a2 (Submodule.subset_span (by simp))

lemma nonpar_of_orth {a1 a2 : E} (h2 : a2 ≠ 0) (h : ⟪a1, a2⟫_ℝ = 0) :
    ∀ r : ℝ, a2 ≠ r • a1 := by
  intro r hr
  have : ⟪a2, a2⟫_ℝ = 0 := by
    nth_rewrite 1 [hr]; rw [inner_smul_left, h, mul_zero]
  exact h2 (inner_self_eq_zero.1 this)

lemma nonpar_of_raysDistinct {S : Finset E} (hS : RaysDistinct S) {v w : E} (hv : v ∈ S)
    (hw : w ∈ S) (hne : v ≠ w) : ∀ r : ℝ, w ≠ r • v :=
  fun r hr => hne (hS v hv w hw r hr).symm

/-- An orthogonal map fixing two non-parallel vectors and a common perpendicular of them
is the identity. -/
lemma fix3 (h : E ≃ₗᵢ[ℝ] E) {v1 v2 v : E} (h1 : v1 ≠ 0) (h2 : ∀ r : ℝ, v2 ≠ r • v1)
    (hv : v ≠ 0) (o1 : ⟪v1, v⟫_ℝ = 0) (o2 : ⟪v2, v⟫_ℝ = 0)
    (f1 : h v1 = v1) (f2 : h v2 = v2) (f : h v = v) : ∀ x, h x = x := by
  intro x
  have key : ∀ y : E, h y = y → ⟪y, h x - x⟫_ℝ = 0 := by
    intro y hy
    rw [inner_sub_right]; nth_rewrite 1 [← hy]; rw [h.inner_map_map, sub_self]
  obtain ⟨t, ht⟩ := common_perp h1 h2 hv o1 o2 (key v1 f1) (key v2 f2)
  have e3 := key v f
  rw [ht, inner_smul_right] at e3
  have t0 : t = 0 := by
    rcases mul_eq_zero.1 e3 with h | h
    · exact h
    · exact absurd (inner_self_eq_zero.1 h) hv
  rw [t0, zero_smul, sub_eq_zero] at ht
  exact ht

lemma sign_of_fix (h : E ≃ₗᵢ[ℝ] E) {v : E} (hv : v ≠ 0) {r : ℝ} (hr : h v = r • v) :
    r = 1 ∨ r = -1 := by
  have e := h.norm_map v
  rw [hr, norm_smul] at e
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have e2 : ‖r‖ = 1 := by
    have : ‖r‖ * ‖v‖ = 1 * ‖v‖ := by rw [e, one_mul]
    exact mul_right_cancel₀ hn this
  rw [Real.norm_eq_abs] at e2
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 e2 with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma fix_or_neg (h : E ≃ₗᵢ[ℝ] E) {v : E} (hv : v ≠ 0) (hr : ∃ r : ℝ, h v = r • v) :
    h v = v ∨ h v = -v := by
  obtain ⟨r, hr⟩ := hr
  rcases sign_of_fix h hv hr with rfl | rfl
  · left; simpa using hr
  · right; simpa using hr

/-- A vector fixed by `h` and a vector negated by `h` are orthogonal. -/
lemma orth_of_fix_neg (h : E ≃ₗᵢ[ℝ] E) {a b : E} (ha : h a = a) (hb : h b = -b) :
    ⟪a, b⟫_ℝ = 0 := by
  have e := h.inner_map_map a b
  rw [ha, hb, inner_neg_right] at e
  linarith

/-- If `h` maps two non-parallel vectors to multiples of themselves, `h ∘ h = id`. -/
lemma sq_fix_of_two (h : E ≃ₗᵢ[ℝ] E) {v w : E} (hv : v ≠ 0) (hvw : ∀ r : ℝ, w ≠ r • v)
    {a b : ℝ} (ha : h v = a • v) (hb : h w = b • w) : ∀ x, h (h x) = x := by
  have hw : w ≠ 0 := fun h0 => hvw 0 (by rw [h0, zero_smul])
  obtain ⟨u, hu, o1, o2⟩ := exists_perp hv hvw
  have perp : ∀ (y : E) (c : ℝ), y ≠ 0 → h y = c • y → ⟪y, u⟫_ℝ = 0 → ⟪y, h u⟫_ℝ = 0 := by
    intro y c hy hc ho
    have e := h.inner_map_map y u
    rw [hc, inner_smul_left, ho] at e
    have hc0 : c ≠ 0 := by
      rcases sign_of_fix h hy hc with rfl | rfl <;> norm_num
    simpa [hc0] using e
  obtain ⟨c, hc⟩ := common_perp hv hvw hu o1 o2 (perp v a hv ha o1) (perp w b hw hb o2)
  have sq : ∀ (y : E) (c : ℝ), y ≠ 0 → h y = c • y → (h * h) y = y := by
    intro y c hy hc
    have : c * c = 1 := by
      rcases sign_of_fix h hy hc with rfl | rfl <;> norm_num
    rw [mul_app, hc, map_smul, hc, smul_smul, this, one_smul]
  exact fix3 (h * h) hv hvw hu o1 o2 (sq v a hv ha) (sq w b hw hb) (sq u c hu hc)

/-- The negative of an orthogonal map. -/
noncomputable def negIso (h : E ≃ₗᵢ[ℝ] E) : E ≃ₗᵢ[ℝ] E := h.trans (LinearIsometryEquiv.neg ℝ)

@[simp] lemma negIso_apply (h : E ≃ₗᵢ[ℝ] E) (x : E) : negIso h x = -h x := by
  simp [negIso]

/-- `h` cannot both fix two vectors of `S` and negate two vectors of `S`. -/
lemma not_two_two (h : E ≃ₗᵢ[ℝ] E) {S : Finset E} (hS0 : ∀ v ∈ S, v ≠ 0)
    (hS : RaysDistinct S) :
    ¬(1 < ({v ∈ S | h v = v} : Finset E).card ∧ 1 < ({v ∈ S | h v = -v} : Finset E).card) := by
  rintro ⟨hA, hB⟩
  obtain ⟨a1, ha1, a2, ha2, hane⟩ := Finset.one_lt_card.1 hA
  obtain ⟨b1, hb1, b2, hb2, hbne⟩ := Finset.one_lt_card.1 hB
  rw [Finset.mem_filter] at ha1 ha2 hb1 hb2
  obtain ⟨r, hr⟩ := common_perp (hS0 a1 ha1.1) (nonpar_of_raysDistinct hS ha1.1 ha2.1 hane)
    (hS0 b1 hb1.1) (orth_of_fix_neg h ha1.2 hb1.2) (orth_of_fix_neg h ha2.2 hb1.2)
    (orth_of_fix_neg h ha1.2 hb2.2) (orth_of_fix_neg h ha2.2 hb2.2)
  exact hbne (hS b1 hb1.1 b2 hb2.1 r hr).symm

/-- An orthogonal map that fixes every ray of a Kochen-Specker system and negates at most
one of its vectors is the identity. -/
lemma id_of_fixes_rays_aux (g : E ≃ₗᵢ[ℝ] E) {S : Finset E} (hKS : IsKS S)
    (hfix : ∀ v ∈ S, g v = v ∨ g v = -v)
    (hB : ({v ∈ S | g v = -v} : Finset E).card ≤ 1) : ∀ x, g x = x := by
  obtain ⟨hS0, hnc⟩ := hKS
  -- a base consists of three nonzero pairwise orthogonal vectors
  have base : ∀ t ∈ bases S, ∃ x y z, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ t = {x, y, z} ∧
      ⟪x, y⟫_ℝ = 0 ∧ ⟪x, z⟫_ℝ = 0 ∧ ⟪y, z⟫_ℝ = 0 := by
    intro t ht
    rw [bases, Finset.mem_filter, Finset.mem_powerset] at ht
    obtain ⟨hsub, hc, ho⟩ := ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hc
    exact ⟨x, y, z, hsub (by simp), hsub (by simp), hsub (by simp), rfl,
      ho x (by simp) y (by simp) hxy, ho x (by simp) z (by simp) hxz,
      ho y (by simp) z (by simp) hyz⟩
  by_cases hne : ({v ∈ S | g v = -v} : Finset E).Nonempty
  · exfalso
    obtain ⟨b, hb⟩ := hne
    have hb' := Finset.mem_filter.1 hb
    have hfix' : ∀ v ∈ S, v ≠ b → g v = v := by
      intro v hv hvb
      rcases hfix v hv with h | h
      · exact h
      · exact absurd (Finset.card_le_one.1 hB v (Finset.mem_filter.2 ⟨hv, h⟩) b hb) hvb
    apply hnc
    refine ⟨fun x => decide (x = b), ?_, ?_⟩
    · intro v hv w _ ho ⟨h1, h2⟩
      simp only [decide_eq_true_eq] at h1 h2
      rw [h1, h2] at ho
      exact hS0 b hb'.1 (inner_self_eq_zero.1 ho)
    · intro t ht
      by_contra hcon
      obtain ⟨x, y, z, hx, hy, hz, rfl, oxy, oxz, oyz⟩ := base t ht
      have hxb : x ≠ b := fun h => hcon ⟨x, by simp, by simp [h]⟩
      have hyb : y ≠ b := fun h => hcon ⟨y, by simp, by simp [h]⟩
      have hzb : z ≠ b := fun h => hcon ⟨z, by simp, by simp [h]⟩
      obtain ⟨r, hr⟩ := common_perp (hS0 x hx) (nonpar_of_orth (hS0 y hy) oxy) (hS0 z hz)
        oxz oyz (orth_of_fix_neg g (hfix' x hx hxb) hb'.2)
        (orth_of_fix_neg g (hfix' y hy hyb) hb'.2)
      have e := orth_of_fix_neg g (hfix' z hz hzb) hb'.2
      rw [hr, inner_smul_right] at e
      rcases mul_eq_zero.1 e with h | h
      · exact hS0 b hb'.1 (by rw [hr, h, zero_smul])
      · exact hS0 z hz (inner_self_eq_zero.1 h)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hfix' : ∀ v ∈ S, g v = v := by
      intro v hv
      rcases hfix v hv with h | h
      · exact h
      · have : v ∈ ({v ∈ S | g v = -v} : Finset E) := Finset.mem_filter.2 ⟨hv, h⟩
        rw [hne] at this; simp at this
    have hex : ∃ t, t ∈ bases S := by
      by_contra hcon
      apply hnc
      refine ⟨fun _ => false, ?_, ?_⟩
      · intro v _ w _ _ h; simp at h
      · intro t ht; exact absurd ⟨t, ht⟩ hcon
    obtain ⟨t, ht⟩ := hex
    obtain ⟨x, y, z, hx, hy, hz, rfl, oxy, oxz, oyz⟩ := base t ht
    exact fix3 g (hS0 x hx) (nonpar_of_orth (hS0 y hy) oxy) (hS0 z hz) oxz oyz
      (hfix' x hx) (hfix' y hy) (hfix' z hz)

/-- An orthogonal map that fixes every ray of a Kochen-Specker system is `±1`. -/
lemma pm_id_of_fixes_rays (g : E ≃ₗᵢ[ℝ] E) {S : Finset E} (hKS : IsKS S)
    (hS : RaysDistinct S) (hfix : ∀ v ∈ S, ∃ r : ℝ, g v = r • v) :
    (∀ x, g x = x) ∨ (∀ x, g x = -x) := by
  have hfix' : ∀ v ∈ S, g v = v ∨ g v = -v := fun v hv => fix_or_neg g (hKS.1 v hv) (hfix v hv)
  by_cases hB : ({v ∈ S | g v = -v} : Finset E).card ≤ 1
  · exact Or.inl (id_of_fixes_rays_aux g hKS hfix' hB)
  · right
    have hA : ({v ∈ S | g v = v} : Finset E).card ≤ 1 := by
      by_contra hA
      exact not_two_two g hKS.1 hS ⟨by omega, by omega⟩
    have h := id_of_fixes_rays_aux (negIso g) hKS
      (fun v hv => by
        rcases hfix' v hv with h | h
        · right; simp [h]
        · left; simp [h])
      (by simpa [neg_eq_iff_eq_neg] using hA)
    intro x
    have := h x
    rw [negIso_apply] at this
    exact neg_eq_iff_eq_neg.1 this

/-- **The bound for a symmetry of order two**, when at most one vector is negated. -/
lemma p2_aux (h : E ≃ₗᵢ[ℝ] E) {S : Finset E} (hS0 : ∀ v ∈ S, v ≠ 0) (hS : RaysDistinct S)
    (hperm : ∀ v ∈ S, ∃ w ∈ S, ∃ r : ℝ, h v = r • w)
    (hdeg : ∀ v ∈ S, 3 ≤ deg S v)
    (hmove : ∃ v ∈ S, ∀ r : ℝ, h v ≠ r • v)
    (hB : ({v ∈ S | h v = -v} : Finset E).card ≤ 1) :
    3 * ({v ∈ S | ∃ r : ℝ, h v = r • v} : Finset E).card ≤ S.card + 2 := by
  set A : Finset E := {v ∈ S | h v = v} with hA
  set B : Finset E := {v ∈ S | h v = -v} with hBdef
  set Fx : Finset E := {v ∈ S | ∃ r : ℝ, h v = r • v} with hFx
  set NF : Finset E := {v ∈ S | ¬∃ r : ℝ, h v = r • v} with hNF
  have hsplit : Fx.card + NF.card = S.card :=
    Finset.card_filter_add_card_filter_not ..
  have hFxAB : Fx.card ≤ A.card + B.card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le A B)
    intro v hv
    rw [hFx, Finset.mem_filter] at hv
    rw [Finset.mem_union, hA, hBdef, Finset.mem_filter, Finset.mem_filter]
    rcases fix_or_neg h (hS0 v hv.1) hv.2 with h1 | h1
    · exact Or.inl ⟨hv.1, h1⟩
    · exact Or.inr ⟨hv.1, h1⟩
  -- the non-fixed neighbours of a fixed vector
  let N : E → Finset E := fun v => {w ∈ NF | ⟪v, w⟫_ℝ = 0}
  have hNdisj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (N x) (N y) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro w hwx hwy
    rw [Finset.mem_filter] at hwx hwy
    rw [hA, Finset.mem_filter] at hx hy
    have hw := (Finset.mem_filter.1 hwx.1)
    have ox : ⟪x, h w⟫_ℝ = 0 := by
      have e := h.inner_map_map x w
      rw [hx.2] at e; rw [e]; exact hwx.2
    have oy : ⟪y, h w⟫_ℝ = 0 := by
      have e := h.inner_map_map y w
      rw [hy.2] at e; rw [e]; exact hwy.2
    exact hw.2 (common_perp (hS0 x hx.1) (nonpar_of_raysDistinct hS hx.1 hy.1 hxy)
      (hS0 w hw.1) hwx.2 hwy.2 ox oy)
  have hN2 : ∀ v ∈ A, 2 ≤ (N v).card := by
    intro v hv
    rw [hA, Finset.mem_filter] at hv
    have hd := hdeg v hv.1
    rw [deg] at hd
    have hsub : ({w ∈ S | ⟪v, w⟫_ℝ = 0} : Finset E) ⊆
        ({w ∈ A | ⟪v, w⟫_ℝ = 0} ∪ B) ∪ N v := by
      intro w hw
      rw [Finset.mem_filter] at hw
      by_cases hf : ∃ r : ℝ, h w = r • w
      · rcases fix_or_neg h (hS0 w hw.1) hf with h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hw.1, h1⟩, hw.2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨hw.1, h1⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hw.1, hf⟩, hw.2⟩)
    have hA1 : ({w ∈ A | ⟪v, w⟫_ℝ = 0} : Finset E).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w1 hw1 w2 hw2
      by_contra hne
      rw [Finset.mem_filter, hA, Finset.mem_filter] at hw1 hw2
      obtain ⟨x, hx, hxm⟩ := hmove
      have hid := fix3 h (hS0 w1 hw1.1.1) (nonpar_of_raysDistinct hS hw1.1.1 hw2.1.1 hne)
        (hS0 v hv.1) (by rw [real_inner_comm]; exact hw1.2) (by rw [real_inner_comm]; exact hw2.2)
        hw1.1.2 hw2.1.2 hv.2
      exact hxm 1 (by rw [hid x, one_smul])
    have hc := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le ({w ∈ A | ⟪v, w⟫_ℝ = 0} ∪ B) (N v)
    have hc3 := Finset.card_union_le ({w ∈ A | ⟪v, w⟫_ℝ = 0} : Finset E) B
    have hpos : 0 < (N v).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
    have hw' := Finset.mem_filter.1 hw
    have hwNF := Finset.mem_filter.1 hw'.1
    obtain ⟨w', hw'S, r, hr⟩ := hperm w hwNF.1
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hr
      exact hS0 w hwNF.1 (by simpa using hr)
    have hne : w' ≠ w := by
      rintro rfl
      exact hwNF.2 ⟨r, hr⟩
    have hw'N : w' ∈ N v := by
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hw'S, ?_⟩, ?_⟩
      · rintro ⟨t, ht⟩
        have ht0 : t ≠ 0 := by
          rintro rfl
          rw [zero_smul] at ht
          exact hS0 w' hw'S (by simpa using ht)
        have e : h w = h ((r / t) • w') := by
          rw [map_smul, ht, smul_smul, div_mul_cancel₀ r ht0, hr]
        exact hne (hS w' hw'S w hwNF.1 _ (h.injective e)).symm
      · have e := h.inner_map_map v w
        rw [hv.2, hr, inner_smul_right, hw'.2] at e
        exact (mul_eq_zero.1 e).resolve_left hr0
    have : 1 < (N v).card := Finset.one_lt_card.2 ⟨w', hw'N, w, hw, hne⟩
    omega
  have hcount : 2 * A.card ≤ NF.card := by
    have h1 : (A.biUnion N).card = ∑ v ∈ A, (N v).card := Finset.card_biUnion hNdisj
    have h2 : (A.biUnion N).card ≤ NF.card := by
      apply Finset.card_le_card
      intro w hw
      rw [Finset.mem_biUnion] at hw
      obtain ⟨v, _, hw⟩ := hw
      exact (Finset.mem_filter.1 hw).1
    have h3 : ∑ _v ∈ A, 2 ≤ ∑ v ∈ A, (N v).card := Finset.sum_le_sum hN2
    rw [Finset.sum_const, smul_eq_mul] at h3
    omega
  omega

/-- **The bound for a symmetry of order two.** -/
lemma p2_bound (h : E ≃ₗᵢ[ℝ] E) {S : Finset E} (hS0 : ∀ v ∈ S, v ≠ 0) (hS : RaysDistinct S)
    (hperm : ∀ v ∈ S, ∃ w ∈ S, ∃ r : ℝ, h v = r • w)
    (hdeg : ∀ v ∈ S, 3 ≤ deg S v)
    (hmove : ∃ v ∈ S, ∀ r : ℝ, h v ≠ r • v) :
    3 * ({v ∈ S | ∃ r : ℝ, h v = r • v} : Finset E).card ≤ S.card + 2 := by
  by_cases hB : ({v ∈ S | h v = -v} : Finset E).card ≤ 1
  · exact p2_aux h hS0 hS hperm hdeg hmove hB
  · have hA : ({v ∈ S | h v = v} : Finset E).card ≤ 1 := by
      by_contra hA
      exact not_two_two h hS0 hS ⟨by omega, by omega⟩
    have key := p2_aux (negIso h) hS0 hS
      (fun v hv => by
        obtain ⟨w, hw, r, hr⟩ := hperm v hv
        exact ⟨w, hw, -r, by rw [negIso_apply, hr, neg_smul]⟩)
      hdeg
      (by
        obtain ⟨v, hv, hm⟩ := hmove
        exact ⟨v, hv, fun r hr => hm (-r) (by
          rw [negIso_apply] at hr; rw [neg_smul, ← hr, neg_neg])⟩)
      (by simpa [neg_eq_iff_eq_neg] using hA)
    have hset : ({v ∈ S | ∃ r : ℝ, negIso h v = r • v} : Finset E) =
        {v ∈ S | ∃ r : ℝ, h v = r • v} := by
      apply Finset.filter_congr
      intro v _
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨-r, by rw [negIso_apply] at hr; rw [neg_smul, ← hr, neg_neg]⟩
      · rintro ⟨r, hr⟩
        exact ⟨-r, by rw [negIso_apply, hr, neg_smul]⟩
    rw [hset] at key
    exact key

end KSSym
