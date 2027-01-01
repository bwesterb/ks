import ForcedZeroBound.Colour

/-! # The theorem of 091m, parts 2 and 3

`core`: section 1: a blocked setting with at most eighteen active rays, or with nineteen and at most four pairs, has a selection for the colour zero of the pole; `degree_le`: part 2; `cover`: part 3; `forcedZero`: the statement `NineOff.ForcedZero`. -/

open scoped InnerProductSpace
open Classical
open TriangleRules (E IsKS orthGraph)
open TwoThreefold (bases mul mem_bases base_eq noSquare unc)
open TwoHighStars (sharedMates)
open BowTies (IsRays)
open NineOff (numB)

namespace ForcedZeroBound

variable {V : Type} [Fintype V] {x : V → E} {A : Finset V} {P : Finset (Finset V)} {X : V} {p : E}

theorem basesIn_mono {A' : Finset V} (s : A' ⊆ A) : basesIn x A' ⊆ basesIn x A := fun t ht => by
  obtain ⟨a, b⟩ := Finset.mem_filter.1 ht; exact Finset.mem_filter.2 ⟨a, b.trans s⟩

theorem Setting.part (S : Setting x p A P) {A' : Finset V} (s : A' ⊆ A) : Setting x p A' (within P A') :=
  ⟨S.rays, S.pole, fun a ha => S.active a (s ha), fun q hq => (Finset.mem_filter.1 hq).2, fun q hq => S.pairs q (Finset.mem_filter.1 hq).1, by
    have a := Finset.card_le_card (basesIn_mono (x := x) s)
    have b : (within P A').card ≤ P.card := Finset.card_filter_le _ _
    have := S.ten; omega⟩

/-- **Section 1.** -/
theorem core (R : Runs) (S : Setting x p A P) (k : A.card ≤ 18 ∨ A.card ≤ 19 ∧ P.card ≤ 4) (B : ∀ c, ¬Choice x A P c) : ∃ T, Selection x p A P T := by
  have wA : within P A = P := Finset.filter_true_of_mem S.inside
  -- a smallest blocked set of active rays
  obtain ⟨A', hA', low⟩ := Finset.exists_min_image (A.powerset.filter fun A' => ∀ c, ¬Choice x A' (within P A') c) Finset.card
    ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset_self A, by rw [wA]; exact B⟩⟩
  obtain ⟨s, B'⟩ := Finset.mem_filter.1 hA'
  rw [Finset.mem_powerset] at s
  by_cases h18 : A'.card ≤ 18
  · obtain ⟨c6, c4, -, T, hT⟩ := selection_091 (S.part s) (R.r091g x p A' _ (S.part s) h18 B')
    have a := Finset.card_le_card (basesIn_mono (x := x) s)
    have b : (within P A').card ≤ P.card := Finset.card_filter_le _ _
    have t := S.ten
    have eP : within P A' = P := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have eB : basesIn x A' = basesIn x A := Finset.eq_of_subset_of_card_le (basesIn_mono s) (by omega)
    rw [eP] at hT
    exact ⟨T, hT.sub.trans s, fun t ht => hT.hits t (eB ▸ ht), hT.one, hT.two, hT.three, hT.four⟩
  · have c := Finset.card_le_card s
    obtain ⟨k1, k2⟩ : A.card ≤ 19 ∧ P.card ≤ 4 := k.resolve_left (by omega)
    obtain rfl : A' = A := Finset.eq_of_subset_of_card_le s (by omega)
    have p4 : 4 ≤ P.card := by
      by_contra n
      obtain ⟨c, hc⟩ := R.r091i x p A' P S k1 (by omega)
      exact B c hc
    exact R.r091m x p A' P S (by omega) (by omega) B fun A'' ss => by
      by_contra n
      push Not at n
      have := low A'' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ss.1, n⟩)
      have := Finset.card_lt_card ss
      omega

/-! ### The setting of a family -/

/-- The bases without `X` that contain a neighbour of `X`, and the pairs of active rays in them. -/
noncomputable def touching (x : V → E) (X : V) : Finset (Finset V) := (bases (orthGraph x)).filter fun t => X ∉ t ∧ ∃ h ∈ t, (orthGraph x).Adj X h
noncomputable def pairsOf (x : V → E) (X : V) : Finset (Finset V) := (touching x X).image fun t => t.filter fun a => ¬(orthGraph x).Adj X a

/-- A base without `X` contains at most one neighbour of `X`. -/
theorem erase_eq (h : IsKS x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (Xt : X ∉ t) {k : V} (kt : k ∈ t) (a : (orthGraph x).Adj X k) :
    t.erase k = t.filter fun a => ¬(orthGraph x).Adj X a := by
  ext b
  rw [Finset.mem_erase, Finset.mem_filter]
  constructor
  · exact fun ⟨n, bt⟩ => ⟨bt, fun e => Xt (third_eq h ht kt bt (adj_of ht kt bt n.symm) a.symm e.symm)⟩
  · exact fun ⟨bt, n⟩ => ⟨fun e => n (e ▸ a), bt⟩

theorem mem_pairsOf (h : IsKS x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (Xt : X ∉ t) {k : V} (kt : k ∈ t) (a : (orthGraph x).Adj X k) : t.erase k ∈ pairsOf x X := by
  rw [erase_eq h ht Xt kt a]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ht, Xt, k, kt, a⟩)

theorem of_pairsOf (h : IsKS x) {q : Finset V} (hq : q ∈ pairsOf x X) : ∃ t ∈ bases (orthGraph x), X ∉ t ∧ ∃ k ∈ t, (orthGraph x).Adj X k ∧ q = t.erase k := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨t1, t2, k, kt, a⟩ := Finset.mem_filter.1 ht
  exact ⟨t, t1, t2, k, kt, a, (erase_eq h t1 t2 kt a).symm⟩

theorem normal_erase (h : IsKS x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) {k : V} (kt : k ∈ t) : Normal x (t.erase k) (x k) :=
  ⟨h.ne_zero k, fun _ ha => (adj_of ht kt (Finset.mem_erase.1 ha).2 (Finset.mem_erase.1 ha).1.symm).2⟩

/-- **The setting**: `A` consists of active rays and contains all active rays of the bases without `X`. -/
theorem setting (h : IsKS x) (h10 : numB x ≤ mul (orthGraph x) X + 10) (act : ∀ a ∈ A, a ≠ X ∧ ¬(orthGraph x).Adj X a)
    (all : ∀ t ∈ bases (orthGraph x), X ∉ t → ∀ a ∈ t, ¬(orthGraph x).Adj X a → a ∈ A) : Setting x (x X) A (pairsOf x X) := by
  refine ⟨⟨h.ne_zero, h.not_parallel⟩, h.ne_zero X, fun a ha => ⟨fun k => (act a ha).2 ⟨(act a ha).1.symm, k⟩, fun r => h.not_parallel _ _ (act a ha).1.symm r⟩, fun q hq a ha => ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨t1, t2, -⟩ := Finset.mem_filter.1 ht
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    exact all t t1 t2 a a1 a2
  · obtain ⟨t, ht, Xt, k, kt, a, rfl⟩ := of_pairsOf h hq
    have c := Finset.card_erase_of_mem kt
    rw [(mem_bases.1 ht).2] at c
    obtain ⟨u, v, uv, e⟩ := Finset.card_eq_two.1 c
    have ut : u ∈ t.erase k := by rw [e]; simp
    have vt : v ∈ t.erase k := by rw [e]; simp
    exact ⟨u, v, e, adj_of ht (Finset.mem_erase.1 ut).2 (Finset.mem_erase.1 vt).2 uv, x k, normal_erase h ht kt, a.symm.2⟩
  · have i : (pairsOf x X).card ≤ (touching x X).card := Finset.card_image_le
    have d : Disjoint (basesIn x A) (touching x X) := Finset.disjoint_left.2 fun t h1 h2 => by
      obtain ⟨-, -, k, kt, a⟩ := Finset.mem_filter.1 h2
      exact (act k ((Finset.mem_filter.1 h1).2 kt)).2 a
    have u : basesIn x A ∪ touching x X ⊆ (bases (orthGraph x)).filter fun t => X ∉ t := fun t ht => by
      rcases Finset.mem_union.1 ht with ht | ht
      · obtain ⟨a, b⟩ := Finset.mem_filter.1 ht; exact Finset.mem_filter.2 ⟨a, fun k => (act X (b k)).1 rfl⟩
      · obtain ⟨a, b, -⟩ := Finset.mem_filter.1 ht; exact Finset.mem_filter.2 ⟨a, b⟩
    have c := Finset.card_le_card u
    rw [Finset.card_union_of_disjoint d] at c
    have e := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => X ∈ t
    rw [← NineOff.mul_eq] at e
    unfold numB at h10
    omega

/-- **Part 2 in one statement**: in a family without a colouring the active rays are at least nineteen, and at least twenty if at most four bases without `X` contain a neighbour of `X`;
here `A` need only contain the active rays of the bases without `X`. -/
theorem active_ge (R : Runs) (h : IsKS x) (h10 : numB x ≤ mul (orthGraph x) X + 10) (act : ∀ a ∈ A, a ≠ X ∧ ¬(orthGraph x).Adj X a)
    (all : ∀ t ∈ bases (orthGraph x), X ∉ t → ∀ a ∈ t, ¬(orthGraph x).Adj X a → a ∈ A) : 19 ≤ A.card ∧ ((pairsOf x X).card ≤ 4 → 20 ≤ A.card) := by
  have S := setting h h10 act all
  have b0 : ∀ t ∈ bases (orthGraph x), X ∉ t → (∀ a ∈ t, ¬(orthGraph x).Adj X a) → t ⊆ A := fun t ht Xt n a ha => all t ht Xt a ha (n a ha)
  have b1 : ∀ t ∈ bases (orthGraph x), X ∉ t → ∀ k ∈ t, (orthGraph x).Adj X k → t.erase k ∈ pairsOf x X := fun t ht Xt k kt a => mem_pairsOf h ht Xt kt a
  have key : ¬(A.card ≤ 18 ∨ A.card ≤ 19 ∧ (pairsOf x X).card ≤ 4) := fun k => by
    obtain ⟨T, hT⟩ := core R S k fun c C => choice_ks h act C b0 b1
    exact no_ks h act hT b0 b1
  constructor
  · by_contra n; exact key (Or.inl (by omega))
  · intro k; by_contra n; exact key (Or.inr ⟨by omega, k⟩)

/-- **Part 2**: `d ≤ N - 21`.  (The bound on `N` is not needed.) -/
theorem degree_le (R : Runs) (h : IsKS x) (h10 : numB x ≤ mul (orthGraph x) X + 10) (k4 : (touching x X).card ≤ 4) : (orthGraph x).degree X + 21 ≤ Fintype.card V := by
  have a := (active_ge R h h10 (A := Finset.univ.filter fun a => a ≠ X ∧ ¬(orthGraph x).Adj X a) (fun a ha => (Finset.mem_filter.1 ha).2)
    fun t ht Xt a ha n => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => Xt (e ▸ ha), n⟩).2 (Finset.card_image_le.trans k4)
  have e : (Finset.univ.filter fun a => a ≠ X ∧ ¬(orthGraph x).Adj X a) = (insert X ((orthGraph x).neighborFinset X))ᶜ := by
    ext a; simp
  rw [e, Finset.card_compl, Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree] at a
  omega

/-! ### Part 3 -/

/-- The rays of the bases without `X`. -/
noncomputable def union (x : V → E) (X : V) : Finset V := Finset.univ.filter fun a => ∃ t ∈ bases (orthGraph x), X ∉ t ∧ a ∈ t

theorem not_selectable (h : IsKS x) : ¬Selectable x (insert X (union x X)) X := by
  rintro ⟨c, -, Xc, ind, hit⟩
  obtain ⟨t, ht, miss⟩ := unc h {a | a ∈ c} ind
  by_cases Xt : X ∈ t
  · exact miss X Xt Xc
  · obtain ⟨a, a1, a2⟩ := hit t (Finset.mem_filter.2 ⟨ht, fun a ha => Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, t, ht, Xt, ha⟩)⟩)
    exact miss a a1 a2

/-- **Part 3**: the bases away from `X` cover at least 23 rays. -/
theorem cover (R : Runs) (h : IsKS x) (h10 : numB x ≤ mul (orthGraph x) X + 10) : 23 ≤ (union x X).card := by
  by_contra n
  have XU : X ∉ union x X := fun k => by obtain ⟨-, t, -, a, b⟩ := Finset.mem_filter.1 k; exact a b
  have rays : IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  have cB : (insert X (union x X)).card ≤ 23 := by rw [Finset.card_insert_of_notMem XU]; omega
  have hor : (insert X (union x X)).filter (fun a => (orthGraph x).Adj X a) = (union x X).filter fun a => (orthGraph x).Adj X a := by
    rw [Finset.filter_insert, if_neg (by simp)]
  have split := Finset.card_filter_add_card_filter_not (s := union x X) fun a => (orthGraph x).Adj X a
  have miss10 : ((basesIn x (insert X (union x X))).filter fun t => X ∉ t).card ≤ 10 := by
    have e := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => X ∈ t
    rw [← NineOff.mul_eq] at e
    have : ((basesIn x (insert X (union x X))).filter fun t => X ∉ t).card ≤ ((bases (orthGraph x)).filter fun t => X ∉ t).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    unfold numB at h10
    omega
  have sub : ∀ t ∈ bases (orthGraph x), X ∉ t → t ∈ basesIn x (insert X (union x X)) := fun t ht Xt =>
    Finset.mem_filter.2 ⟨ht, fun a ha => Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, t, ht, Xt, ha⟩)⟩
  have act : ∀ a ∈ (union x X).filter fun a => ¬(orthGraph x).Adj X a, a ≠ X ∧ ¬(orthGraph x).Adj X a := fun a ha => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha; exact ⟨fun e => XU (e ▸ a1), a2⟩
  have all : ∀ t ∈ bases (orthGraph x), X ∉ t → ∀ a ∈ t, ¬(orthGraph x).Adj X a → a ∈ (union x X).filter fun a => ¬(orthGraph x).Adj X a := fun t ht Xt a ha k =>
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, t, ht, Xt, ha⟩, k⟩
  have g := active_ge R h h10 act all
  by_cases h2 : ((union x X).filter fun a => (orthGraph x).Adj X a).card ≤ 2
  · exact not_selectable h (R.r091p x _ X rays (Finset.mem_insert_self _ _) cB (by rw [hor]; exact h2) miss10)
  -- exactly three horizontal rays and nineteen active ones
  have h3 : ((union x X).filter fun a => (orthGraph x).Adj X a).card = 3 := by omega
  have k5 : 5 ≤ (pairsOf x X).card := by
    by_contra k
    have := g.2 (by omega)
    omega
  refine not_selectable h (R.r091k x _ X rays (Finset.mem_insert_self _ _) cB (by rw [hor]; exact h3) (fun a ha e => ?_) miss10 ?_)
  · obtain ⟨-, t, ht, Xt, at'⟩ := Finset.mem_filter.1 (Finset.mem_of_mem_insert_of_ne ha e.ne')
    exact ⟨t, sub t ht Xt, Xt, at'⟩
  · refine (k5.trans Finset.card_image_le).trans (Finset.card_le_card fun t ht => ?_)
    obtain ⟨t1, t2, t3⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨sub t t1 t2, t2, t3⟩

/-- The `2r` mates of `X`: those in the union of the other bases are shared. -/
theorem union_le (h : IsKS x) (X : V) : (union x X).card + 1 + 2 * mul (orthGraph x) X ≤ Fintype.card V + sharedMates (orthGraph x) X := by
  let M := ((bases (orthGraph x)).filter fun t => X ∈ t).biUnion fun t => t.erase X
  have c : M.card = mul (orthGraph x) X * 2 := by
    rw [NineOff.mul_eq, Finset.card_biUnion, Finset.sum_const_nat (m := 2)]
    · intro t ht
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      rw [Finset.card_erase_of_mem t2, (mem_bases.1 t1).2]
    · intro t ht s hs n
      rw [Function.onFun, Finset.disjoint_left]
      intro u h1 h2
      obtain ⟨u1, u2⟩ := Finset.mem_erase.1 h1
      obtain ⟨-, u3⟩ := Finset.mem_erase.1 h2
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
      exact n (base_eq (noSquare h) t1 s1 u1 u2 t2 u3 s2)
  have i : union x X ∩ M ⊆ Finset.univ.filter fun w => (orthGraph x).Adj X w ∧ TwoThreefold.Together (orthGraph x) X w ∧ 2 ≤ mul (orthGraph x) w := by
    intro w hw
    obtain ⟨hU, hM⟩ := Finset.mem_inter.1 hw
    obtain ⟨-, s, s1, s2, s3⟩ := Finset.mem_filter.1 hU
    obtain ⟨t, ht, wt⟩ := Finset.mem_biUnion.1 hM
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    obtain ⟨wX, wt⟩ := Finset.mem_erase.1 wt
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, adj_of t1 t2 wt wX.symm, ⟨t, t1, t2, wt⟩, ?_⟩
    rw [NineOff.mul_eq, ← Finset.card_pair (show s ≠ t from fun e => s2 (e ▸ t2))]
    refine Finset.card_le_card fun r hr => ?_
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact Finset.mem_filter.2 ⟨s1, s3⟩
    · rw [Finset.mem_singleton.1 hr]; exact Finset.mem_filter.2 ⟨t1, wt⟩
  have Xn : X ∉ union x X ∪ M := fun k => by
    rcases Finset.mem_union.1 k with k | k
    · obtain ⟨-, t, -, a, b⟩ := Finset.mem_filter.1 k; exact a b
    · obtain ⟨t, -, b⟩ := Finset.mem_biUnion.1 k; exact (Finset.mem_erase.1 b).1 rfl
  have a := Finset.card_union_add_card_inter (union x X) M
  have b := Finset.card_le_univ (insert X (union x X ∪ M))
  rw [Finset.card_insert_of_notMem Xn] at b
  have d : (union x X ∩ M).card ≤ sharedMates (orthGraph x) X := Finset.card_le_card i
  omega

/-- **091m, parts 2 and 3**, in the form in which other libraries assume it. -/
theorem forcedZero (R : Runs) : NineOff.ForcedZero := by
  intro V _ x h _ X h10
  refine ⟨fun k => degree_le R h h10 k, ?_⟩
  have := cover R h h10
  have := union_le h X
  omega

end ForcedZeroBound
