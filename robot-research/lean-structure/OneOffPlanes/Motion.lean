import OneOffPlanes.Field
import CosineField.General
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.Algebra.AlgebraicCard

/-! # From fields to motions (072d, section 3)

The text repeats the argument of sections 1 and 2 with the time as parameter.  Here the field theorem is used at one well chosen time: take a countable
field `K`, closed under real roots of polynomials, over which the fixed planes are defined.  A direction that moves continuously takes uncountably many
values, so at some time it is no `K`-ray. -/

open scoped InnerProductSpace
open TriangleRules LinearRelations

namespace OneOffPlanes

variable {V : Type}

/-- A countable field that contains `s` and all real roots of its polynomials. -/
theorem exists_closed_field {s : Set ℝ} (hs : s.Countable) : ∃ K : Subfield ℝ, s ⊆ K ∧ (K : Set ℝ).Countable ∧
    ∀ n u, RootOfDegree K n u → u ∈ K := by
  let K₀ := Subfield.closure s
  have c0 : Countable K₀ := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max s).trans (max_le (Cardinal.mk_le_aleph0_iff.2 hs.to_subtype) le_rfl)
  let A := algebraicClosure K₀ ℝ
  have mA : ∀ r, r ∈ A.toSubfield ↔ IsAlgebraic K₀ r := fun r => mem_algebraicClosure_iff
  refine ⟨A.toSubfield, fun r hr => (mA r).2 ?_, ?_, fun n u h => (mA u).2 ?_⟩
  · exact isAlgebraic_algebraMap (⟨r, Subfield.subset_closure hr⟩ : K₀)
  · exact (Algebraic.countable K₀ ℝ).mono fun r hr => (mA r).1 hr
  · obtain ⟨p, p0, -, hp⟩ := h
    have h1 : IsAlgebraic A u := ⟨p, p0, hp⟩
    exact h1.restrictScalars K₀

theorem countable_kvec {K : Subfield ℝ} (hK : (K : Set ℝ).Countable) (b : Module.Basis (Fin 3) ℝ E) : {q : E | KVec K b q}.Countable := by
  have : Countable K := hK.to_subtype
  refine (Set.countable_range fun c : Fin 3 → K => ∑ i, (c i : ℝ) • b i).mono ?_
  intro q hq
  exact ⟨fun i => ⟨b.repr q i, hq i⟩, b.sum_repr q⟩

theorem cosSq_smul_right {p q : E} {c : ℝ} (hc : c ≠ 0) : CosineField.cosSq p (c • q) = CosineField.cosSq p q := by
  unfold CosineField.cosSq
  rw [real_inner_smul_right, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  by_cases h : ‖p‖ ^ 2 * ‖q‖ ^ 2 = 0
  · rw [h, show ‖p‖ ^ 2 * (c ^ 2 * ‖q‖ ^ 2) = c ^ 2 * (‖p‖ ^ 2 * ‖q‖ ^ 2) by ring, h]; simp
  · rw [show ‖p‖ ^ 2 * (c ^ 2 * ‖q‖ ^ 2) = c ^ 2 * (‖p‖ ^ 2 * ‖q‖ ^ 2) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- **A direction that moves continuously takes uncountably many values.** -/
theorem constant_of_countable {J : Set ℝ} (hJ : IsPreconnected J) {f : ℝ → E} (hf : ContinuousOn f J) (f0 : ∀ t ∈ J, f t ≠ 0) {Q : Set E}
    (hQ : Q.Countable) (h : ∀ t ∈ J, ∃ q ∈ Q, ∃ c : ℝ, f t = c • q) : ∀ s ∈ J, ∀ t ∈ J, ∃ r : ℝ, f t = r • f s := by
  intro s hs t ht
  let g : ℝ → ℝ := fun t => CosineField.cosSq (f s) (f t)
  have cg : ContinuousOn g J := by
    simp only [g, CosineField.cosSq]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have := norm_ne_zero_iff.2 (f0 s hs); have := norm_ne_zero_iff.2 (f0 t ht); positivity
  have cnt : (g '' J).Countable := by
    refine (hQ.image fun q => CosineField.cosSq (f s) q).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨q, hq, c, e⟩ := h t ht
    have c0 : c ≠ 0 := by rintro rfl; exact f0 t ht (by rw [e, zero_smul])
    exact ⟨q, hq, by simp only [g]; rw [e, cosSq_smul_right c0]⟩
  have pc : IsPreconnected (g '' J) := hJ.image g cg
  have no : ∀ a ∈ g '' J, ∀ c ∈ g '' J, ¬a < c := fun a ha c hc hac => by
    have : (Set.Icc a c).Countable := cnt.mono (pc.Icc_subset ha hc)
    exact absurd (this.mono Set.Ioo_subset_Icc_self) (by
      rw [← Cardinal.le_aleph0_iff_set_countable] <;> simp [Cardinal.mk_Ioo_real hac, Cardinal.aleph0_lt_continuum])
  have e : g t = g s := le_antisymm (not_lt.1 (no _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩)) (not_lt.1 (no _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩))
  have g1 : g s = 1 := (CosineField.cosSq_eq_one (f0 s hs) (f0 s hs)).2 ⟨1, (one_smul _ _).symm⟩
  exact (CosineField.cosSq_eq_one (f0 s hs) (f0 t ht)).1 (e.trans g1)

/-- `Escapes`: the vectors of the trajectory span the space. -/
theorem escapes_iff_span (y : ℝ → V → E) (J : Set ℝ) (v : V) : Escapes y J v ↔ Submodule.span ℝ ((fun t => y t v) '' J) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  have m : ∀ n : E, n ∈ (Submodule.span ℝ ((fun t => y t v) '' J))ᗮ ↔ ∀ t ∈ J, ⟪n, y t v⟫_ℝ = 0 := fun n => by
    rw [Submodule.mem_orthogonal']
    constructor
    · exact fun h t ht => h _ (Submodule.subset_span ⟨t, ht, rfl⟩)
    · intro h w hw
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨t, ht, rfl⟩ := hw; exact h t ht
      | zero => exact inner_zero_right _
      | add a c _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
      | smul r a _ h1 => rw [real_inner_smul_right, h1, mul_zero]
  constructor
  · intro h n hn
    by_contra n0
    obtain ⟨t, ht, h1⟩ := h n n0
    exact h1 ((m n).1 hn t ht)
  · intro h n n0
    by_contra hc
    push Not at hc
    exact n0 (h n ((m n).2 hc))

/-- **The motion theorem**, from `NoCollision` and `Third`. -/
theorem two_escape_of [Countable V] {x : V → E} (hx : ∀ v, x v ≠ 0) (nc : NoCollision x) (h3 : ∀ v, Third x v) {J : Set ℝ} (hJ : IsPreconnected J)
    {y : ℝ → V → E} (hy : Motion x J y) {v₀ : V} (h₀ : v₀ ∉ stationary y J) :
    ∃ v ∈ component x (stationary y J) v₀, ∃ w ∈ component x (stationary y J) v₀, v ≠ w ∧ Escapes y J v ∧ Escapes y J w := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  -- a normal of the fixed plane, and a direction of each stationary ray
  have ex : ∀ v, ∃ n : E, ¬Escapes y J v → n ≠ 0 ∧ ∀ t ∈ J, ⟪n, y t v⟫_ℝ = 0 := fun v => by
    by_cases h : Escapes y J v
    · exact ⟨0, fun h' => absurd h h'⟩
    · unfold Escapes at h; push Not at h
      obtain ⟨n, h⟩ := h; exact ⟨n, fun _ => h⟩
  choose N hN using ex
  obtain ⟨t₀, ht₀⟩ : J.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact h₀ fun s hs => absurd hs (by rw [h]; exact Set.notMem_empty s)
  obtain ⟨K, sK, cK, clK⟩ := exists_closed_field (s := (Set.range fun a : V × Fin 3 => b.repr (N a.1) a.2) ∪
    Set.range fun a : V × Fin 3 => b.repr (y t₀ a.1) a.2) ((Set.countable_range _).union (Set.countable_range _))
  have kN : ∀ v, KVec K b (N v) := fun v i => sK (Or.inl ⟨(v, i), rfl⟩)
  have kY : ∀ v, KVec K b (y t₀ v) := fun v i => sK (Or.inr ⟨(v, i), rfl⟩)
  have hG : GramIn K b := fun i j => by
    rw [OrthonormalBasis.coe_toBasis, orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i j]
    split_ifs
    exacts [K.one_mem, K.zero_mem]
  -- a time at which `v₀` is no `K`-ray
  obtain ⟨τ, hτ, hk⟩ : ∃ τ ∈ J, ¬IsKRay K b (y τ v₀) := by
    by_contra hc
    push Not at hc
    refine h₀ (constant_of_countable hJ (hy.cont v₀) (fun t ht => (hy.placed t ht).ne_zero v₀) (countable_kvec cK b) fun t ht => ?_)
    obtain ⟨q, kq, -, c, -, e⟩ := (hc t ht).vec
    exact ⟨q, kq, c, e⟩
  have pl := hy.placed τ hτ
  have sub : stationary y J ⊆ kRays K b (y τ) := fun v hv => by
    obtain ⟨r, hr⟩ := hv t₀ ht₀ τ hτ
    exact isKRay_iff.2 ⟨pl.ne_zero v, _, kY v, r, hr⟩
  have plane : ∀ v, ¬Escapes y J v → OnKPlane K b (y τ v) := fun v hv =>
    (onKPlane_iff hG _).2 ⟨N v, isKRay_iff.2 ⟨(hN v hv).1, _, kN v, 1, (one_smul _ _).symm⟩, (hN v hv).2 τ hτ⟩
  -- the component of `v₀` at that time
  have cl : ∀ {n u}, u ∉ K → ¬RootOfDegree K n u := fun h1 h2 => h1 (clK _ _ h2)
  obtain ⟨v, hv, nv⟩ : ∃ v ∈ component x (kRays K b (y τ)) v₀, ¬OnKPlane K b (y τ v) := by
    by_contra hc
    push Not at hc
    obtain ⟨u, h1, h2, -⟩ := component_all hG nc h3 pl hk hc
    exact cl h1 h2
  obtain ⟨w, hw, wv, nw⟩ : ∃ w ∈ component x (kRays K b (y τ)) v, w ≠ v ∧ ¬OnKPlane K b (y τ w) := by
    by_contra hc
    push Not at hc
    obtain ⟨u, h1, h2, -⟩ := component_one hG hx nc h3 pl nv (component_sub hv) hc
    exact cl h1 h2
  exact ⟨v, component_mono sub hv, w, component_mono sub (component_trans hv hw), wv.symm, by by_contra h; exact nv (plane v h),
    by by_contra h; exact nw (plane w h)⟩

end OneOffPlanes
