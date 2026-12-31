import TwelveUnknown.Unique
import OneOffPlanes.Motion

/-! # Small moving components (072g section 7, 072h) -/

open scoped InnerProductSpace
open TriangleRules BowTies LinearRelations OneOffPlanes OneCut

namespace TwelveUnknown

variable {V : Type} {x : V → E}

/-- A field that contains all real roots of its polynomials contains every finite extension of its subfields. -/
theorem absorb {A K M : Subfield ℝ} (cl : ∀ n u, RootOfDegree A n u → u ∈ A) (h : K ≤ A) (h1 : K ≤ M) (h2 : K.relfinrank M ≠ 0) : M ≤ A := by
  letI := (Subfield.inclusion h1).toAlgebra
  have e : Module.finrank K M = K.relfinrank M := (Subfield.relfinrank_eq_finrank_of_le h1).symm ▸ rfl
  have : FiniteDimensional K M := Module.finite_of_finrank_pos (by rw [e]; exact Nat.pos_of_ne_zero h2)
  intro u hu
  have alg : IsAlgebraic K (⟨u, hu⟩ : M) := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨P, P0, hP⟩ := alg
  refine cl _ u ⟨P.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 P0, le_rfl, ?_⟩
  have h1 := congrArg (Subfield.subtype M) hP
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h1

/-- Over such a field nothing becomes known. -/
theorem known_of_closed {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} (cl : ∀ n u, RootOfDegree K n u → u ∈ K) {n : ℕ} {C : Set E} (h : Within K b n C) :
    ∀ p ∈ C, IsKRay K b p := by
  obtain ⟨L, l1, l2, -, l4⟩ := h
  exact fun p hp => kray_mono (absorb cl le_rfl l1 l2) (l4 p hp)

/-- **Small moving components.**  During a motion that keeps all right angles, a connected component of the moving rays with at most twelve members (thirteen, with
the second table) is a pair of loose bases joined by one right angle. -/
theorem moving [Fintype V] (hx : IsSmallestKS x) (T : Thresholds) (tab : TableTwelve) (hn : Fintype.card V ≤ 31) {J : Set ℝ} (hJ : IsPreconnected J)
    {y : ℝ → V → E} (hy : Motion x J y) {v₀ : V} (h₀ : v₀ ∉ stationary y J) (hc : Small (component x (stationary y J) v₀).ncard) :
    ∃ f g p q s t, LoosePair x f g p q s t ∧ sixSet f g = component x (stationary y J) v₀ := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have nc := noCollision_of_smallest hx
  obtain ⟨t₀, ht₀⟩ : J.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact h₀ fun s hs => absurd hs (by rw [h]; exact Set.notMem_empty s)
  obtain ⟨K, sK, cK, clK⟩ := exists_closed_field (s := Set.range fun a : V × Fin 3 => b.repr (y t₀ a.1) a.2) (Set.countable_range _)
  have kY : ∀ v, KVec K b (y t₀ v) := fun v i => sK ⟨(v, i), rfl⟩
  have hG : GramIn K b := fun i j => by
    rw [OrthonormalBasis.coe_toBasis, orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i j]
    split_ifs
    exacts [K.one_mem, K.zero_mem]
  -- every ray of the component is in such a pair inside the component
  have one : ∀ v ∈ component x (stationary y J) v₀, ∃ f g p q s t, LoosePair x f g p q s t ∧ v ∈ sixSet f g ∧ sixSet f g ⊆ component x (stationary y J) v₀ := by
    intro v hv
    have hv' : v ∉ stationary y J := component_sub hv
    obtain ⟨τ, hτ, hk⟩ : ∃ τ ∈ J, ¬IsKRay K b (y τ v) := by
      by_contra hc
      push Not at hc
      refine hv' (constant_of_countable hJ (hy.cont v) (fun t ht => (hy.placed t ht).ne_zero v) (countable_kvec cK b) fun t ht => ?_)
      obtain ⟨q, kq, -, c, -, e⟩ := (hc t ht).vec
      exact ⟨q, kq, c, e⟩
    have pl := hy.placed τ hτ
    have sub : stationary y J ⊆ kRays K b (y τ) := fun w hw => by
      obtain ⟨r, hr⟩ := hw t₀ ht₀ τ hτ
      exact isKRay_iff.2 ⟨pl.ne_zero w, _, kY w, r, hr⟩
    have inc : component x (kRays K b (y τ)) v ⊆ component x (stationary y J) v₀ := fun w hw => component_trans hv (component_mono sub hw)
    have le := Set.ncard_le_ncard inc (Set.toFinite _)
    have sm : Small (component x (kRays K b (y τ)) v).ncard := by
      rcases hc with h | ⟨h, t⟩
      · exact Or.inl (by omega)
      · by_cases e : (component x (kRays K b (y τ)) v).ncard ≤ 12
        exacts [Or.inl e, Or.inr ⟨by omega, t⟩]
    rcases step hx T tab hn hG pl hk sm with ⟨C, hC, n, w, hp⟩ | six
    · exfalso
      obtain ⟨c, hc⟩ : C.Nonempty := by
        rw [Set.nonempty_iff_ne_empty]; rintro rfl
        unfold Pays at hp; rw [Set.ncard_empty] at hp; omega
      exact component_sub (hC hc) (known_of_closed clK w _ ⟨c, hc, rfl⟩)
    · obtain ⟨f, g, p, q, s, t, lp, eq⟩ := loose_of_six hx.ks ((comp_island (b := b) hG nc pl v).outside hG nc pl) six
      exact ⟨f, g, p, q, s, t, lp, by rw [eq]; exact component_self hk, by rw [eq]; exact inc⟩
  obtain ⟨f, g, p, q, s, t, lp, -, h2⟩ := one v₀ (component_self h₀)
  refine ⟨f, g, p, q, s, t, lp, h2.antisymm fun v hv => ?_⟩
  obtain ⟨f', g', p', q', s', t', lp', h1, -⟩ := one v hv
  rw [loose_unique (rayCritical_of_smallest hx) T hn lp lp']; exact h1

end TwelveUnknown
