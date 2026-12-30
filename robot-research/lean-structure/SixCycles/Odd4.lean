import SinksCandidates.Odd

/-!
# At most four odd rings, with 14 bases

The space of even sets of centres has dimension at most `w - 14 + c`, `c` the number of components of the graph of bases.  A component with `v`
bases and `e` centres has `2e + 3 ≤ 3v`, with equality only for a single base, and `2e + 4 = 3v` only for `(2, 1)` and `(10, 13)`.  So for 12 centres
there are at most 5 components, and for 13 centres and a base with one centre at most 4: from `(10, 13)` this base leaves `(9, 12)`, which is impossible.
-/

open scoped InnerProductSpace

namespace SixCycles

open Classical TriangleRules SharedOnce OddCycles SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget (Flat mem_through shared_iff covered_iff numShared sharedIn)

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

section
variable (hF : Flat T)
include hF

/-- The proof of `SinksCandidates.eight_of`, for any dimension of the space of even sets: at most half of its members are odd. -/
lemma rings_of_rank {r : ℕ} (hr : Module.finrank (ZMod 2) (LinearMap.ker (inc T).mulVecLin) ≤ r + 1) : (oddRings T).card ≤ 2 ^ r := by
  let K := LinearMap.ker (inc T).mulVecLin
  have nb : ∀ v, (linked T v).card ≤ 2 := fun v => (Finset.card_le_card fun A hA => mem_through.2
    ⟨(Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2.1⟩).trans (hF v)
  have cK : Fintype.card K ≤ 2 ^ (r + 1) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact Nat.pow_le_pow_right (by norm_num) hr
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
  · rw [h, Finset.card_empty] at cO; exact cO.trans (Nat.zero_le _)
  have add : ∀ f g : K, σ (f + g) = σ f + σ g := fun f g => Finset.sum_add_distrib
  have dj : Disjoint O (O.image fun f => f + f₀) := Finset.disjoint_left.2 fun f h1 h2 => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h2
    have a := (Finset.mem_filter.1 h1).2
    rw [add, (Finset.mem_filter.1 hg).2, (Finset.mem_filter.1 h₀).2] at a
    exact absurd a (by decide)
  have := Finset.card_le_univ (O ∪ O.image fun f => f + f₀)
  rw [Finset.card_union_of_disjoint dj, Finset.card_image_of_injective _ (add_left_injective f₀)] at this
  have : O.card + O.card ≤ 2 ^ (r + 1) := le_trans (by convert this) cK
  rw [pow_succ] at this; omega

end

/-- The finite check for one component. -/
lemma comp_more {e v : ℕ} (h : 4 * e ^ 2 ≤ v ^ 2 * (v - 1)) (h8 : ¬(v = 8 ∧ e = 10)) (h9 : ¬(v = 9 ∧ e = 12)) (he : e ≤ 13) (v1 : 1 ≤ v) :
    2 * e + 3 ≤ 3 * v ∧ (2 * e + 3 = 3 * v → v = 1) ∧ (2 * e + 4 = 3 * v → v = 2 ∨ v = 10) := by
  by_cases hv : v ≤ 10
  · interval_cases v <;> interval_cases e <;> omega
  · omega

section
variable (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T)
include hx hT hF

/-- The two sums over the components. -/
lemma comp_sums : ∑ κ : (GT T).ConnectedComponent, (part κ).card = T.card ∧
    ∑ κ : (GT T).ConnectedComponent, (inner T (part κ)).card = numShared T ∧ ∀ v, Shared T v → ∃ κ : (GT T).ConnectedComponent, v ∈ inner T (part κ) := by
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
  have ex : ∀ v, Shared T v → ∃ κ : (GT T).ConnectedComponent, v ∈ inner T (part κ) := by
    intro v hv
    obtain ⟨A, B, hA, hB, n, e⟩ := two_bases hF hv
    refine ⟨(GT T).connectedComponentMk ⟨A, hA⟩, mem_inner.2 ⟨hv, ?_⟩⟩
    have a : (GT T).Adj ⟨B, hB⟩ ⟨A, hA⟩ := gb_adj.2 ⟨n.symm, v, (mem_through.1 (show B ∈ through T v by rw [e]; simp)).2,
      (mem_through.1 (show A ∈ through T v by rw [e]; simp)).2⟩
    rw [e]; intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact mem_part.2 ⟨hA, rfl⟩
    · exact mem_part.2 ⟨hB, SimpleGraph.ConnectedComponent.sound a.reachable⟩
  refine ⟨e1, ?_, ex⟩
  have dj : ∀ κ ∈ (Finset.univ : Finset (GT T).ConnectedComponent), ∀ κ' ∈ (Finset.univ : Finset (GT T).ConnectedComponent), κ ≠ κ' →
      Disjoint (inner T (part κ)) (inner T (part κ')) := fun κ _ κ' _ ne => Finset.disjoint_left.2 fun v h1 h2 => by
    obtain ⟨s1, h1⟩ := mem_inner.1 h1
    obtain ⟨-, h2⟩ := mem_inner.1 h2
    obtain ⟨A, hA⟩ := Finset.card_pos.1 (show 0 < (through T v).card by have := shared_iff.1 s1; omega)
    obtain ⟨_, e⟩ := mem_part.1 (h1 hA)
    obtain ⟨_, e'⟩ := mem_part.1 (h2 hA)
    exact ne (e.symm.trans e')
  rw [← Finset.card_biUnion dj]
  unfold numShared; congr 1; ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ => (mem_inner.1 h).1, ex v⟩

/-- Erasing a base. -/
lemma inner_erase {S : Finset (Finset V)} (hS : S ⊆ T) {A : Finset V} (hA : A ∈ S) :
    (inner T (S.erase A)).card + (nb (GB V) S A).card = (inner T S).card := by
  have e := sum_erase (H := GB V) hA
  rw [handshake hx hT hF hS, handshake hx hT hF ((Finset.erase_subset A S).trans hS)] at e
  omega

/-- The number of components. -/
lemma comp_count (h14 : T.card = 14) (h : numShared T = 12 ∨ (numShared T = 13 ∧ ∃ A ∈ T, (sharedIn T A).card = 1)) :
    numShared T + Fintype.card (GT T).ConnectedComponent ≤ 17 := by
  obtain ⟨e1, e2, e3⟩ := comp_sums hx hT hF
  have each : ∀ κ : (GT T).ConnectedComponent, 2 * (inner T (part κ)).card + 3 ≤ 3 * (part κ).card ∧
      (2 * (inner T (part κ)).card + 3 = 3 * (part κ).card → (part κ).card = 1) ∧
      (2 * (inner T (part κ)).card + 4 = 3 * (part κ).card → (part κ).card = 2 ∨ (part κ).card = 10) := fun κ => by
    obtain ⟨f1, f2, f3⟩ := few_centres x T (part κ) hx hT hF (Finset.filter_subset _ _)
    refine comp_more f1 f2 f3 ?_ ?_
    · have := Finset.single_le_sum (f := fun κ : (GT T).ConnectedComponent => (inner T (part κ)).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ κ)
      simp only [e2] at this; omega
    · induction κ using SimpleGraph.ConnectedComponent.ind with
      | h A => exact Finset.card_pos.2 ⟨A.1, mem_part.2 ⟨A.2, rfl⟩⟩
  by_contra hc
  set N := Fintype.card (GT T).ConnectedComponent with hN
  -- the slack of the components
  have s : ∑ κ : (GT T).ConnectedComponent, (3 * (part κ).card - (2 * (inner T (part κ)).card + 3)) + (2 * numShared T + 3 * N) = 42 := by
    have : ∑ κ : (GT T).ConnectedComponent, ((3 * (part κ).card - (2 * (inner T (part κ)).card + 3)) + (2 * (inner T (part κ)).card + 3)) =
        ∑ κ : (GT T).ConnectedComponent, 3 * (part κ).card := Finset.sum_congr rfl fun κ _ => Nat.sub_add_cancel (each κ).1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2, h14, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, ← hN] at this
    omega
  have le1 : ∀ κ : (GT T).ConnectedComponent, 3 * (part κ).card - (2 * (inner T (part κ)).card + 3) ≤
      ∑ κ : (GT T).ConnectedComponent, (3 * (part κ).card - (2 * (inner T (part κ)).card + 3)) := fun κ =>
    Finset.single_le_sum (f := fun κ : (GT T).ConnectedComponent => 3 * (part κ).card - (2 * (inner T (part κ)).card + 3))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ κ)
  -- a component with a centre
  have one : ∀ κ : (GT T).ConnectedComponent, 0 < (inner T (part κ)).card → (part κ).card = 1 → False := fun κ h h' => by
    have := (each κ).1; omega
  rcases h with h | ⟨h, A, hA, cA⟩
  · obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < numShared T by omega)
    obtain ⟨κ, hκ⟩ := e3 v (Finset.mem_filter.1 hv).2
    have := le1 κ
    obtain ⟨g1, g2, -⟩ := each κ
    exact one κ (Finset.card_pos.2 ⟨v, hκ⟩) (g2 (by omega))
  · obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < (sharedIn T A).card by omega)
    obtain ⟨vA, sv⟩ := Finset.mem_filter.1 hv
    obtain ⟨κ, hκ⟩ := e3 v sv
    have l := le1 κ
    obtain ⟨g1, g2, g3⟩ := each κ
    have ne1 : (part κ).card ≠ 1 := one κ (Finset.card_pos.2 ⟨v, hκ⟩)
    have sl : 2 * (inner T (part κ)).card + 4 = 3 * (part κ).card := by
      have : 2 * (inner T (part κ)).card + 3 ≠ 3 * (part κ).card := fun e => ne1 (g2 e)
      omega
    have APκ : A ∈ part κ := (mem_inner.1 hκ).2 (mem_through.2 ⟨hA, vA⟩)
    have pS : part κ ⊆ T := Finset.filter_subset _ _
    have dA : (nb (GB V) (part κ) A).card = 1 := by
      rw [deg_inner hx hT hF pS APκ]
      refine le_antisymm ?_ (Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨vA, hκ⟩⟩)
      rw [← cA]
      exact Finset.card_le_card fun u hu => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).1, (mem_inner.1 (Finset.mem_filter.1 hu).2).1⟩
    have er := inner_erase hx hT hF pS APκ
    rcases g3 sl with g3 | g3
    · -- all other components are single bases without a centre
      have : ∀ κ' : (GT T).ConnectedComponent, κ' ≠ κ → (inner T (part κ')).card = 0 := fun κ' ne => by
        have t := Finset.add_le_sum (s := (Finset.univ : Finset (GT T).ConnectedComponent))
          (f := fun κ => 3 * (part κ).card - (2 * (inner T (part κ)).card + 3)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ κ) (Finset.mem_univ κ') ne.symm
        obtain ⟨k1, k2, -⟩ := each κ'
        have := k2 (by omega)
        omega
      rw [Finset.sum_eq_single κ (fun κ' _ ne => this κ' ne) (fun h => absurd (Finset.mem_univ _) h)] at e2
      omega
    · refine no_nine hx hT hF ((Finset.erase_subset A _).trans pS) (by rw [Finset.card_erase_of_mem APκ, g3]) ?_
      omega

/-- **At most four odd rings.** -/
theorem four_rings (h14 : T.card = 14) (h : numShared T = 12 ∨ (numShared T = 13 ∧ ∃ A ∈ T, (sharedIn T A).card = 1)) :
    (oddRings T).card ≤ 4 := by
  refine (rings_of_rank hF (r := 2) ?_).trans (by norm_num)
  have r1 := LinearMap.finrank_range_add_finrank_ker (inc T).mulVecLin
  have r2 := LinearMap.finrank_range_add_finrank_ker (inc T).transpose.mulVecLin
  have r3 : Module.finrank (ZMod 2) (LinearMap.range (inc T).transpose.mulVecLin) = Module.finrank (ZMod 2) (LinearMap.range (inc T).mulVecLin) :=
    Matrix.rank_transpose (inc T)
  rw [Module.finrank_fintype_fun_eq_card] at r1 r2
  have c := cokernel hF (T := T)
  have m := comp_count hx hT hF h14 h
  have c1 : Fintype.card {v // Shared T v} = numShared T := Fintype.card_subtype _
  have c2 : Fintype.card {A // A ∈ T} = T.card := Fintype.card_coe T
  omega

end

end SixCycles
