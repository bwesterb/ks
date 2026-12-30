import SinksCandidates.Moore

/-!
# At most eight odd rings with at most 13 centres

The sets of centres that meet every base in an even number of rays form a vector space over the field with two elements, the kernel of the
incidence matrix; its dimension is `w - |T| + c`, `c` the dimension of the functions on the bases that agree at both bases of every centre,
at most the number of components.  By (6) a component with `v` bases and `e ≤ 13` centres has `2e + 3 ≤ 3v`, so the dimension is at most
`w/3`.  Odd rings are odd members, at most half of the space.
-/

open scoped InnerProductSpace

namespace SinksCandidates

open Classical TriangleRules SharedOnce OddCycles
open NoFourfold (Covered Shared through)
open FlatBudget (Flat mem_through shared_iff covered_iff numShared)

lemma comp_num {e v : ℕ} (h : 4 * e ^ 2 ≤ v ^ 2 * (v - 1)) (he : e ≤ 13) (v1 : 1 ≤ v) : 2 * e + 3 ≤ 3 * v := by
  by_contra hc
  have : v ≤ 9 := by omega
  interval_cases v <;> interval_cases e <;> omega

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

/-- The incidence matrix. -/
noncomputable def inc (T : Finset (Finset V)) : Matrix {A // A ∈ T} {v // Shared T v} (ZMod 2) := fun A v => if v.1 ∈ A.1 then 1 else 0

/-- The graph of the bases of `T`. -/
def GT (T : Finset (Finset V)) : SimpleGraph {A // A ∈ T} := (GB V).comap Subtype.val

/-- The bases of a component. -/
noncomputable def part (κ : (GT T).ConnectedComponent) : Finset (Finset V) := T.filter fun A => ∃ h : A ∈ T, (GT T).connectedComponentMk ⟨A, h⟩ = κ

lemma mem_part {κ : (GT T).ConnectedComponent} {A : Finset V} : A ∈ part κ ↔ ∃ h : A ∈ T, (GT T).connectedComponentMk ⟨A, h⟩ = κ := by
  unfold part; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun ⟨h, e⟩ => ⟨h, h, e⟩⟩

section
variable (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T)

include hF

omit [Fintype V] in
lemma two_bases {v : V} (hv : Shared T v) : ∃ A B, A ∈ T ∧ B ∈ T ∧ A ≠ B ∧ through T v = {A, B} := by
  obtain ⟨A, B, h, e⟩ := Finset.card_eq_two.1 (le_antisymm (hF v) (shared_iff.1 hv))
  exact ⟨A, B, (mem_through.1 (show A ∈ through T v by rw [e]; simp)).1, (mem_through.1 (show B ∈ through T v by rw [e]; simp)).1, h, e⟩

include hx hT

/-- `3(w - |T| + c) ≤ w`. -/
lemma comps (hw : numShared T ≤ 13) : 2 * numShared T + 3 * Fintype.card (GT T).ConnectedComponent ≤ 3 * T.card := by
  -- the bases
  have e1 : ∑ κ : (GT T).ConnectedComponent, (part κ).card = T.card := by
    have : ∀ A ∈ T, (Finset.univ.filter fun κ : (GT T).ConnectedComponent => A ∈ part κ).card = 1 := fun A hA => by
      refine Finset.card_eq_one.2 ⟨(GT T).connectedComponentMk ⟨A, hA⟩, ?_⟩
      ext κ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_part, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨hA, h.symm⟩⟩
    have s := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (Finset.univ : Finset (GT T).ConnectedComponent)) (t := T)
      (fun κ A => A ∈ part κ)
    replace s := s.trans (Finset.sum_congr rfl fun A hA => this A hA)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at s
    rw [← s]
    refine Finset.sum_congr rfl fun κ _ => ?_
    congr 1; ext A; rw [Finset.bipartiteAbove, Finset.mem_filter]
    exact ⟨fun h => ⟨(mem_part.1 h).1, h⟩, fun h => h.2⟩
  -- the centres
  have e2 : numShared T ≤ ∑ κ : (GT T).ConnectedComponent, (inner T (part κ)).card := by
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro v hv
    have hv := (Finset.mem_filter.1 hv).2
    obtain ⟨A, B, hA, hB, n, e⟩ := two_bases hF hv
    refine Finset.mem_biUnion.2 ⟨(GT T).connectedComponentMk ⟨A, hA⟩, Finset.mem_univ _, mem_inner.2 ⟨hv, ?_⟩⟩
    have a : (GT T).Adj ⟨B, hB⟩ ⟨A, hA⟩ := gb_adj.2 ⟨n.symm, v, (mem_through.1 (show B ∈ through T v by rw [e]; simp)).2,
      (mem_through.1 (show A ∈ through T v by rw [e]; simp)).2⟩
    rw [e]; intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact mem_part.2 ⟨hA, rfl⟩
    · exact mem_part.2 ⟨hB, SimpleGraph.ConnectedComponent.sound a.reachable⟩
  have e3 : ∀ κ ∈ (Finset.univ : Finset (GT T).ConnectedComponent), 2 * (inner T (part κ)).card + 3 ≤ 3 * (part κ).card := fun κ _ => by
    refine comp_num (six hx hT hF (Finset.filter_subset _ _)) ((Finset.card_le_card fun v hv => ?_).trans hw) ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_inner.1 hv).1⟩
    · induction κ using SimpleGraph.ConnectedComponent.ind with
      | h A => exact Finset.card_pos.2 ⟨A.1, mem_part.2 ⟨A.2, rfl⟩⟩
  have s := Finset.sum_le_sum e3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1, Finset.sum_const, smul_eq_mul, Finset.card_univ] at s
  omega

omit hx hT in
/-- The functions on the bases that agree at the two bases of every centre. -/
lemma cokernel : Module.finrank (ZMod 2) (LinearMap.ker (inc T).transpose.mulVecLin) ≤ Fintype.card (GT T).ConnectedComponent := by
  have two : ∀ f ∈ LinearMap.ker (inc T).transpose.mulVecLin, ∀ A B : {A // A ∈ T}, (GT T).Adj A B → f A = f B := by
    intro f hf A B h
    obtain ⟨n, v, vA, vB⟩ := gb_adj.1 h
    have hv : Shared T v := ⟨A.1, A.2, B.1, B.2, n, vA, vB⟩
    have g := congrFun (LinearMap.mem_ker.1 hf) ⟨v, hv⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, inc, Pi.zero_apply, ite_mul, one_mul, zero_mul] at g
    rw [← Finset.sum_filter] at g
    have : (Finset.univ.filter fun C : {A // A ∈ T} => v ∈ C.1) = {A, B} := by
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro vC
        by_cases e : A = C
        · exact Or.inl e.symm
        · exact Or.inr (Subtype.ext (flat_three hF A.2 B.2 C.2 vA vB vC n fun h => e (Subtype.ext h))).symm
      · rintro (rfl | rfl) <;> assumption
    rw [this, Finset.sum_pair fun e => n (congrArg Subtype.val e)] at g
    have := eq_neg_of_add_eq_zero_left g
    rwa [ZMod.neg_eq_self_mod_two] at this
  have conn : ∀ f ∈ LinearMap.ker (inc T).transpose.mulVecLin, ∀ A B : {A // A ∈ T}, (GT T).Reachable A B → f A = f B := by
    rintro f hf A B ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (two f hf _ _ h).trans ih
  let φ : LinearMap.ker (inc T).transpose.mulVecLin →ₗ[ZMod 2] ((GT T).ConnectedComponent → ZMod 2) :=
    { toFun := fun f κ => f.1 κ.out
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective φ := by
    intro f g h
    refine Subtype.ext (funext fun A => ?_)
    have r : (GT T).Reachable A ((GT T).connectedComponentMk A).out :=
      SimpleGraph.ConnectedComponent.exact (Quot.out_eq ((GT T).connectedComponentMk A)).symm
    rw [conn f.1 f.2 _ _ r, conn g.1 g.2 _ _ r]
    exact congrFun h ((GT T).connectedComponentMk A)
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_fintype_fun_eq_card] at this

/-- The space of even sets has dimension at most `w/3`. -/
lemma kernel (hw : numShared T ≤ 13) : Module.finrank (ZMod 2) (LinearMap.ker (inc T).mulVecLin) ≤ 4 := by
  have r1 := LinearMap.finrank_range_add_finrank_ker (inc T).mulVecLin
  have r2 := LinearMap.finrank_range_add_finrank_ker (inc T).transpose.mulVecLin
  have r3 : Module.finrank (ZMod 2) (LinearMap.range (inc T).transpose.mulVecLin) = Module.finrank (ZMod 2) (LinearMap.range (inc T).mulVecLin) :=
    Matrix.rank_transpose (inc T)
  rw [Module.finrank_fintype_fun_eq_card] at r1 r2
  have c := cokernel hF (T := T)
  have m := comps hx hT hF hw
  have c1 : Fintype.card {v // Shared T v} = numShared T := Fintype.card_subtype _
  have c2 : Fintype.card {A // A ∈ T} = T.card := Fintype.card_coe T
  omega

/-- **At most eight odd rings.** -/
lemma eight_of (hw : numShared T ≤ 13) : (oddRings T).card ≤ 8 := by
  let K := LinearMap.ker (inc T).mulVecLin
  have nb : ∀ v, (linked T v).card ≤ 2 := fun v => (Finset.card_le_card fun A hA => mem_through.2
    ⟨(Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2.1⟩).trans (hF v)
  have cK : Fintype.card K ≤ 16 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact (Nat.pow_le_pow_right (by norm_num) (kernel hx hT hF hw)).trans (by norm_num)
  -- the indicator of a ring
  let ι : Finset V → ({v // Shared T v} → ZMod 2) := fun R v => if v.1 ∈ R then 1 else 0
  have facts : ∀ R ∈ oddRings T, Odd R.card ∧ (∀ v ∈ R, Shared T v) ∧ ∀ v ∈ R, ∀ A ∈ T, v ∈ A →
      ∃ w ∈ A, w ≠ v ∧ w ∈ R ∧ ∀ u ∈ A, u ∈ R → u = v ∨ u = w := fun R hR => by
    obtain ⟨o, -, f⟩ := ring_facts nb hR
    have sub : ∀ v, linked T v ⊆ through T v := fun v A hA => mem_through.2 ⟨(Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2.1⟩
    refine ⟨o, fun v hv => shared_iff.2 ((f v hv).1.ge.trans (Finset.card_le_card (sub v))), fun v hv A hA vA => (f v hv).2 A ?_⟩
    rw [Finset.eq_of_subset_of_card_le (sub v) (by rw [(f v hv).1]; exact hF v)]
    exact mem_through.2 ⟨hA, vA⟩
  have card_sum : ∀ R : Finset V, (∀ v ∈ R, Shared T v) → ∑ v : {v // Shared T v}, ι R v = (R.card : ZMod 2) := fun R hR => by
    simp only [ι]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun v _ => v.1) (fun v hv => (Finset.mem_filter.1 hv).2) (fun _ _ _ _ h => Subtype.ext h)
      fun v hv => ⟨⟨v, hR v hv⟩, by simpa using hv, rfl⟩
  have inK : ∀ R ∈ oddRings T, ι R ∈ K := fun R hR => by
    obtain ⟨-, sh, f⟩ := facts R hR
    refine LinearMap.mem_ker.2 (funext fun A => ?_)
    have e : ∑ v : {v // Shared T v}, inc T A v * ι R v = ∑ v : {v // Shared T v}, ι (R ∩ A.1) v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [inc, ι, Finset.mem_inter]
      by_cases a : v.1 ∈ A.1 <;> by_cases b : v.1 ∈ R <;> simp [a, b]
    change ∑ v : {v // Shared T v}, inc T A v * ι R v = 0
    rw [e, card_sum _ fun v hv => sh v (Finset.mem_inter.1 hv).1]
    rcases (R ∩ A.1).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · rw [h]; simp
    · obtain ⟨vR, vA⟩ := Finset.mem_inter.1 hv
      obtain ⟨w, wA, wv, wR, o⟩ := f v vR A.1 A.2 vA
      have : R ∩ A.1 = {v, w} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => o u h.2 h.1, by rintro (rfl | rfl); exacts [⟨vR, vA⟩, ⟨wR, wA⟩]⟩
      rw [this, Finset.card_pair wv.symm]; rfl
  let σ : K → ZMod 2 := fun f => ∑ v, f.1 v
  let O : Finset K := Finset.univ.filter fun f => σ f = 1
  have cO : (oddRings T).card ≤ O.card := by
    refine Finset.card_le_card_of_injOn (fun R => if h : ι R ∈ K then ⟨ι R, h⟩ else 0) (fun R hR => ?_) fun R hR R' hR' h => ?_
    · have hR : R ∈ oddRings T := hR
      simp only [dite_eq_left (inK R hR)]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      obtain ⟨o, sh, -⟩ := facts R hR
      exact (card_sum R sh).trans ((ZMod.natCast_eq_one_iff_odd).2 o)
    · have hR : R ∈ oddRings T := hR
      have hR' : R' ∈ oddRings T := hR'
      simp only [dite_eq_left (inK R hR), dite_eq_left (inK R' hR'), Subtype.mk.injEq] at h
      ext v
      by_cases s : Shared T v
      · have := congrFun h ⟨v, s⟩
        simp only [ι] at this
        by_cases a : v ∈ R <;> by_cases b : v ∈ R' <;> simp [a, b] at this ⊢
      · exact ⟨fun h => absurd ((facts R hR).2.1 v h) s, fun h => absurd ((facts R' hR').2.1 v h) s⟩
  -- at most half of the space is odd
  rcases O.eq_empty_or_nonempty with h | ⟨f₀, h₀⟩
  · rw [h, Finset.card_empty] at cO; omega
  have add : ∀ f g : K, σ (f + g) = σ f + σ g := fun f g => Finset.sum_add_distrib
  have dj : Disjoint O (O.image fun f => f + f₀) := Finset.disjoint_left.2 fun f h1 h2 => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h2
    have a := (Finset.mem_filter.1 h1).2
    rw [add, (Finset.mem_filter.1 hg).2, (Finset.mem_filter.1 h₀).2] at a
    exact absurd a (by decide)
  have := Finset.card_le_univ (O ∪ O.image fun f => f + f₀)
  rw [Finset.card_union_of_disjoint dj, Finset.card_image_of_injective _ (add_left_injective f₀)] at this
  have : O.card + O.card ≤ 16 := le_trans (by convert this) cK
  omega

end

theorem eight_rings : EightRings := fun _ _ hx hT hF hw => eight_of hx hT hF hw

end SinksCandidates
