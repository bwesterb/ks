import ClosedNeighbourhood.Rows
import NineRequired.Main
import TwoZeros.Main

/-! # Section 3: the bases of a set of rays, the count of all bases, the size tests -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide

namespace ClosedNeighbourhood

variable {V : Type} {x : V → E} {v h : V} {S W A c : Set V}

/-! ### Bases as sets -/

theorem isBase_triple (hx : IsRays x) {a b d : V} (ab : Orth x a b) (ad : Orth x a d) (bd : Orth x b d) [DecidableEq V] :
    Exchange.IsBase x {a, b, d} :=
  SimpleGraph.is3Clique_triple_iff.2 ⟨orthGraph_adj.2 ⟨hx.ne_of_orth ab, ab⟩, orthGraph_adj.2 ⟨hx.ne_of_orth ad, ad⟩,
    orthGraph_adj.2 ⟨hx.ne_of_orth bd, bd⟩⟩

theorem triple_of_isBase [DecidableEq V] {t : Finset V} (ht : Exchange.IsBase x t) :
    ∃ a b d, Orth x a b ∧ Orth x a d ∧ Orth x b d ∧ t = {a, b, d} := by
  obtain ⟨a, b, d, h1, h2, h3, e⟩ := SimpleGraph.is3Clique_iff.1 ht
  exact ⟨a, b, d, (orthGraph_adj.1 h1).2, (orthGraph_adj.1 h2).2, (orthGraph_adj.1 h3).2, by convert e⟩

theorem mem_bases [Fintype V] {t : Finset V} : t ∈ Cutting.bases x ↔ Exchange.IsBase x t := by
  classical
  unfold Cutting.bases; simp

theorem mem_through [Fintype V] {t : Finset V} : t ∈ Cutting.through x v ↔ Exchange.IsBase x t ∧ v ∈ t := by
  classical
  unfold Cutting.through; rw [Finset.mem_filter, mem_bases]

theorem mem_basesIn [Fintype V] {t : Finset V} : t ∈ basesIn x A ↔ Exchange.IsBase x t ∧ ∀ a ∈ t, a ∈ A := by
  classical
  unfold basesIn; rw [Finset.mem_filter, mem_bases]

theorem mem_pairBases [Fintype V] {t : Finset V} : t ∈ pairBases x v h ↔ Exchange.IsBase x t ∧ h ∈ t ∧ v ∉ t := by
  classical
  unfold pairBases; rw [Finset.mem_filter, mem_bases]

/-- The three kinds of bases, for bases as sets. -/
theorem kinds (hx : IsRays x) [DecidableEq V] {t : Finset V} (ht : Exchange.IsBase x t) :
    v ∈ t ∨ (∃ h p q, Orth x v h ∧ IsPair x v h p q ∧ t = {h, p, q}) ∨ ∀ a ∈ t, a ∈ active x v := by
  obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := triple_of_isBase ht
  refine base_cases (v := v) hx ab ad bd ?_ (fun h p q vh pq e => ?_) (fun k1 k2 k3 => ?_)
  · rintro (rfl | rfl | rfl) <;> simp
  · refine Or.inr (Or.inl ⟨h, p, q, vh, pq, ?_⟩)
    ext w
    have := Set.ext_iff.1 e w
    simpa using this
  · exact Or.inr (Or.inr (by simp [k1, k2, k3]))

/-- A base with a horizontal ray `h`, without `v`: `{h, p, q}` with a pair of `M_h`. -/
theorem pair_of_base (hx : IsRays x) [DecidableEq V] {t : Finset V} (ht : Exchange.IsBase x t) (vh : Orth x v h) (ht' : h ∈ t)
    (hv : v ∉ t) : ∃ p q, IsPair x v h p q ∧ t = {h, p, q} := by
  rcases kinds (v := v) hx ht with k | ⟨g, p, q, vg, pq, rfl⟩ | k
  · exact absurd k hv
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    exacts [⟨p, q, pq, rfl⟩, absurd vh pq.left.2, absurd vh pq.right.2]
  · exact absurd vh (k h ht').2

/-- **The bases that miss `v` and contain a ray of `U`** are counted once in `∑ |M_h|`. -/
theorem lostBases_eq [Fintype V] [DecidableEq V] (hx : IsRays x) {U : Set V} (hU : U ⊆ horizontal x v) :
    ∃ F : Finset (Finset V), F.card = lostBases x v U ∧
      ∀ t, t ∈ F ↔ Exchange.IsBase x t ∧ v ∉ t ∧ ∃ h ∈ U, h ∈ t := by
  classical
  refine ⟨(Finset.univ.filter (· ∈ U)).biUnion fun h => pairBases x v h, ?_, fun t => ?_⟩
  · unfold lostBases
    refine Finset.card_biUnion fun h hh k hk hne => Finset.disjoint_left.2 fun t h1 h2 => hne ?_
    have hh := hU (Finset.mem_filter.1 hh).2
    have hk := hU (Finset.mem_filter.1 hk).2
    rw [mem_pairBases] at h1 h2
    obtain ⟨p, q, pq, rfl⟩ := pair_of_base hx h1.1 hh h1.2.1 h1.2.2
    have := h2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | rfl | rfl
    exacts [e.symm, absurd hk pq.left.2, absurd hk pq.right.2]
  · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_pairBases]
    tauto

/-- **`T = t + r(v) + ∑ |M_h|`** (section 1). -/
theorem bases_count [Fintype V] (hx : IsRays x) (v : V) :
    (Cutting.bases x).card = (basesIn x (active x v)).card + (Cutting.through x v).card +
      lostBases x v (horizontal x v) := by
  classical
  obtain ⟨F, hF, hm⟩ := lostBases_eq (v := v) hx (subset_refl (horizontal x v))
  rw [← hF, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    simp only [Finset.mem_union, mem_bases, mem_basesIn, mem_through, hm]
    constructor
    · intro ht
      by_cases hv : v ∈ t
      · exact Or.inl (Or.inr ⟨ht, hv⟩)
      rcases kinds (v := v) hx ht with k | ⟨g, p, q, vg, pq, rfl⟩ | k
      exacts [absurd k hv, Or.inr ⟨ht, hv, g, vg, by simp⟩, Or.inl (Or.inl ⟨ht, k⟩)]
    · rintro ((h | h) | h) <;> exact h.1
  · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    rw [Finset.mem_union, mem_basesIn, mem_through] at h1
    obtain ⟨-, hv, g, vg, hg⟩ := (hm t).1 h2
    rcases h1 with h1 | h1
    exacts [(h1.2 g hg).2 vg, hv h1.2]
  · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    rw [mem_basesIn] at h1
    exact not_active_self (h1.2 v (mem_through.1 h2).2)

/-- **`d(v) - 2 r(v)` horizontal rays are unpaired.** -/
theorem unpaired_count [Fintype V] (hx : IsRays x) (v : V) :
    (unpaired x v).ncard + 2 * (Cutting.through x v).card = (horizontal x v).ncard := by
  classical
  have e : horizontal x v = unpaired x v ∪ ↑((Cutting.through x v).biUnion fun t => t.erase v) := by
    ext h
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_biUnion, mem_through, Finset.mem_erase]
    constructor
    · intro vh
      by_cases hu : ∃ k, Orth x v k ∧ Orth x h k
      · obtain ⟨k, vk, hk⟩ := hu
        exact Or.inr ⟨{v, h, k}, ⟨isBase_triple hx vh vk hk, by simp⟩, hor_ne hx vh, by simp⟩
      · exact Or.inl ⟨vh, fun k vk hk => hu ⟨k, vk, hk⟩⟩
    · rintro (h | ⟨t, ⟨ht, hv⟩, hne, hh⟩)
      · exact h.1
      · exact (orthGraph_adj.1 (ht.isClique hv hh (Ne.symm hne))).2
  have two : ((Cutting.through x v).biUnion fun t => t.erase v).card = 2 * (Cutting.through x v).card := by
    rw [Finset.card_biUnion, Finset.sum_const_nat (m := 2), mul_comm]
    · intro t ht
      obtain ⟨ht, hv⟩ := mem_through.1 ht
      rw [Finset.card_erase_of_mem hv, ht.card_eq]
    · intro s hs t ht hst
      refine Finset.disjoint_left.2 fun h h1 h2 => hst ?_
      obtain ⟨hs, vs⟩ := mem_through.1 hs
      obtain ⟨ht, vt⟩ := mem_through.1 ht
      obtain ⟨hv, h1⟩ := Finset.mem_erase.1 h1
      have h2 := Finset.mem_of_mem_erase h2
      have third : ∀ t : Finset V, Exchange.IsBase x t → v ∈ t → h ∈ t → ∃ k, Orth x v k ∧ Orth x h k ∧ t = {v, h, k} := by
        intro t ht vt h2
        obtain ⟨k, hk⟩ : ∃ k, k ∈ (t.erase v).erase h := by
          apply Finset.card_pos.1
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hv, h2⟩), Finset.card_erase_of_mem vt, ht.card_eq]; norm_num
        simp only [Finset.mem_erase] at hk
        have o : ∀ {a b}, a ∈ t → b ∈ t → a ≠ b → Orth x a b := fun ha hb hab => (orthGraph_adj.1 (ht.isClique ha hb hab)).2
        refine ⟨k, o vt hk.2.2 (Ne.symm hk.2.1), o h2 hk.2.2 (Ne.symm hk.1), (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          exacts [vt, h2, hk.2.2]
        · rw [ht.card_eq, Finset.card_eq_three.2 ⟨v, h, k, Ne.symm hv, Ne.symm hk.2.1, Ne.symm hk.1, rfl⟩]
      obtain ⟨k, vk, hk, rfl⟩ := third s hs vs h1
      obtain ⟨k', vk', hk', rfl⟩ := third t ht vt h2
      have vh : Orth x v h := (orthGraph_adj.1 (hs.isClique vs h1 (Ne.symm hv))).2
      rw [partner_unique hx vh vk vk' hk hk']
  rw [e, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.ncard_coe_finset, two]
  refine Set.disjoint_left.2 fun h h1 h2 => ?_
  simp only [Finset.mem_coe, Finset.mem_biUnion, mem_through, Finset.mem_erase] at h2
  obtain ⟨t, ⟨ht, hv⟩, hne, hh⟩ := h2
  obtain ⟨k, hk⟩ : ∃ k, k ∈ (t.erase v).erase h := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, hh⟩), Finset.card_erase_of_mem hv, ht.card_eq]; norm_num
  simp only [Finset.mem_erase] at hk
  exact h1.2 k (orthGraph_adj.1 (ht.isClique hv hk.2.2 (Ne.symm hk.2.1))).2
    (orthGraph_adj.1 (ht.isClique hh hk.2.2 (Ne.symm hk.1))).2

/-! ### Numbers for a set `A` of rays that forces a value -/

/-- **A ray forced to 0 on `A`: at least `k` bases in `A` miss it** (`k = 9` by 027c). -/
theorem zero_bases [Fintype V] {k : ℕ} (hk : Cutting.BasePrice k) (hx : IsRays x) (hA : AllZero x A h) (hh : h ∈ A) :
    multIn x A h + k ≤ (basesIn x A).card := by
  classical
  have key : k ≤ ((basesIn x A).filter fun t => h ∉ t).card := by
    refine hk x h _ ⟨hx.ne_zero, hx.not_parallel⟩ (fun t ht => ?_) fun c hc hhc => ?_
    · rw [Finset.mem_filter, mem_basesIn] at ht; exact ⟨ht.1.1, ht.2⟩
    · by_contra hn
      push Not at hn
      refine hA (c ∩ A) (col_mk (fun _ h => h.2) (fun a ha b hb o => hc a ha.1 b hb.1 (hx.ne_of_orth o) o)
        fun a b d ha hb hd ab ad bd => ?_) ⟨hhc, hh⟩
      by_cases hm : h ∈ ({a, b, d} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        exacts [Or.inl ⟨hhc, hh⟩, Or.inr (Or.inl ⟨hhc, hh⟩), Or.inr (Or.inr ⟨hhc, hh⟩)]
      · obtain ⟨w, hw, hwc⟩ := hn {a, b, d} (by
          rw [Finset.coe_filter, Set.mem_ofPred_eq, mem_basesIn]
          exact ⟨⟨isBase_triple hx ab ad bd, by simp [ha, hb, hd]⟩, hm⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [Or.inl ⟨hwc, ha⟩, Or.inr (Or.inl ⟨hwc, hb⟩), Or.inr (Or.inr ⟨hwc, hd⟩)]
  have := Finset.card_filter_add_card_filter_not (s := basesIn x A) (fun t => h ∈ t)
  unfold multIn
  convert_to ((basesIn x A).filter fun t => h ∈ t).card + k ≤ _
  omega

theorem one_zero (hx : IsRays x) (hA : AllOne x A v) (vh : Orth x v h) : AllZero x A h :=
  fun c hc hh => col_indep hx hc (hA c hc) hh vh

theorem degIn_eq (A : Set V) (hh : h ∈ A) : degIn x A h = (horizontal (fun w : A => x w) ⟨h, hh⟩).ncard := by
  unfold degIn
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨w, h1⟩, h2, rfl⟩
  · rintro ⟨⟨w, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩

theorem alwaysOne_sub (hA : AllOne x A v) (hv : v ∈ A) : ForcedOne.AlwaysOne (fun w : A => x w) ⟨v, hv⟩ :=
  fun _ hc => (mem_image' hv).1 (hA _ (isColouring_image hc))

/-- 037 on `A`: a neighbour of a ray forced to 1. -/
theorem one_degree [Fintype V] {m : ℕ} (hm : OneDegree m) (hx : IsRays x) (hA : AllOne x A v) (hv : v ∈ A) (hh : h ∈ A)
    (vh : Orth x v h) : degIn x A h + m ≤ A.ncard := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, degIn_eq A hh]
  exact hm A _ ⟨v, hv⟩ ⟨h, hh⟩ (isRays_sub hx) (alwaysOne_sub hA hv) vh

/-- A colouring of the side `A` is one of the rays `A` on their own. -/
theorem col_sub (hc : IsColouring x A c) : IsColouring (fun w : A => x w) Set.univ (Subtype.val ⁻¹' c) :=
  ⟨fun _ _ => trivial, fun a ha b hb hab => hc.not_orth a ha b hb fun e => hab (Subtype.ext e),
    fun T hT _ => hc.meets (fun i => T i) hT fun i => (T i).2⟩

/-- 051g on `A`. -/
theorem low_mates [Fintype V] {N : ℕ} (hN : LowMatesNeed N) (hx : IsRays x) (hA : AllOne x A v) (hv : v ∈ A)
    (hc : ∃ c, IsColouring x A c) (hd : ∀ a ∈ A, ∀ b ∈ A, Orth x v a → Orth x v b → Orth x a b → degIn x A a ≤ 3) :
    N ≤ A.ncard := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  obtain ⟨c, hc⟩ := hc
  exact hN A _ ⟨v, hv⟩ (isRays_sub hx) ⟨_, col_sub hc⟩ (alwaysOne_sub hA hv) fun a b va vb ab => by
    rw [← degIn_eq A a.2]; exact hd a a.2 b b.2 va vb ab

/-- 051e on `A`: a forced 0 in a base. -/
theorem zero_in_base [Fintype V] {N : ℕ} (hN : ZeroInBaseNeeds N) (hx : IsRays x) (hA : AllZero x A v) (hv : v ∈ A)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A) (va : Orth x v a) (vb : Orth x v b) (ab : Orth x a b) : N ≤ A.ncard := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hN A _ ⟨v, hv⟩ ⟨a, ha⟩ ⟨b, hb⟩ (isRays_sub hx) (fun c hc k => hA _ (isColouring_image hc) ((mem_image' hv).2 k)) va vb ab

/-! ### The kept rays `Y` -/

theorem self_kept : v ∈ kept x v W := Or.inl rfl

theorem kept_not (hvW : v ∉ W) {a : V} (ha : a ∈ kept x v W) : a ∉ W := by
  rcases ha with rfl | ⟨T, -, hT, i, rfl⟩
  exacts [hvW, hT i]

theorem triple_kept {a b d : V} (ab : Orth x a b) (ad : Orth x a d) (bd : Orth x b d) (ha : a ∉ W) (hb : b ∉ W)
    (hd : d ∉ W) : a ∈ kept x v W ∧ b ∈ kept x v W ∧ d ∈ kept x v W := by
  have h1 := isBase_of ab ad bd
  have h2 : ∀ i, (![a, b, d] : Fin 3 → V) i ∉ W := by intro i; fin_cases i <;> assumption
  exact ⟨Or.inr ⟨_, h1, h2, 0, rfl⟩, Or.inr ⟨_, h1, h2, 1, rfl⟩, Or.inr ⟨_, h1, h2, 2, rfl⟩⟩

/-- **Discarded rays outside `W` can be restored at 0**: colourings of `Y` are colourings of the system without `W`. -/
theorem kept_col (hvW : v ∉ W) (hc : IsColouring x (kept x v W) c) : IsColouring x Wᶜ c := by
  refine ⟨fun a ha => kept_not hvW (hc.subset ha), hc.not_orth, fun T hT hA => hc.meets T hT fun i => ?_⟩
  exact Or.inr ⟨T, hT, hA, i, rfl⟩

/-- And back, by restriction. -/
theorem col_kept (hvW : v ∉ W) (hc : IsColouring x Wᶜ c) : IsColouring x (kept x v W) (c ∩ kept x v W) :=
  ⟨fun _ h => h.2, fun a ha b hb => hc.not_orth a ha.1 b hb.1, fun T hT hA => by
    obtain ⟨i, hi⟩ := hc.meets T hT fun i => kept_not hvW (hA i)
    exact ⟨i, hi, hA i⟩⟩

theorem kept_allOne (hvW : v ∉ W) : AllOne x (kept x v W) v ↔ AllOne x Wᶜ v :=
  ⟨fun h _ hc => (h _ (col_kept hvW hc)).1, fun h c hc => h c (kept_col hvW hc)⟩

theorem kept_allZero (hvW : v ∉ W) : AllZero x (kept x v W) v ↔ AllZero x Wᶜ v :=
  ⟨fun h _ hc hv => h _ (col_kept hvW hc) ⟨hv, self_kept⟩, fun h c hc => h c (kept_col hvW hc)⟩

/-- `T'`: the bases in `Y` are the bases that avoid `W`. -/
theorem mem_basesIn_kept [Fintype V] (hvW : v ∉ W) {t : Finset V} :
    t ∈ basesIn x (kept x v W) ↔ Exchange.IsBase x t ∧ ∀ a ∈ t, a ∉ W := by
  classical
  rw [mem_basesIn]
  refine and_congr_right fun ht => ⟨fun h a ha => kept_not hvW (h a ha), fun h => ?_⟩
  obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := triple_of_isBase ht
  obtain ⟨h1, h2, h3⟩ := triple_kept (v := v) (W := W) ab ad bd (h a (by simp)) (h b (by simp)) (h d (by simp))
  simp [h1, h2, h3]

/-- `v` lies in a base of `Y` as soon as it is forced to 1 there and there is a colouring: otherwise switch it off. -/
theorem one_in_base (hx : IsRays x) (hc : ∃ c, IsColouring x A c) (hA : AllOne x A v) :
    ∃ a ∈ A, ∃ b ∈ A, Orth x v a ∧ Orth x v b ∧ Orth x a b := by
  by_contra hn
  push Not at hn
  obtain ⟨c, hc⟩ := hc
  refine (hA (c \ {v}) (col_mk (Set.sdiff_subset.trans hc.subset) (fun a ha b hb => col_indep hx hc ha.1 hb.1)
    fun a b d ha hb hd ab ad bd => ?_)).2 rfl
  have av : a ≠ v := by rintro rfl; exact hn b hb d hd ab ad bd
  have bv : b ≠ v := by rintro rfl; exact hn a ha d hd (orth_symm ab) bd ad
  have dv : d ≠ v := by rintro rfl; exact hn a ha b hb (orth_symm ad) (orth_symm bd) ab
  exact (col_hit hc ha hb hd ab ad bd).imp (fun h => ⟨h, av⟩) (Or.imp (fun h => ⟨h, bv⟩) fun h => ⟨h, dv⟩)

/-! ### The named inputs from the finished libraries -/

theorem oneDegree_19 (h : FifteenActive.Enumeration) (h16 : SeventeenActive.OnlyOne16) (h17 : ForcedOne.PrescribedAt17) :
    OneDegree 19 := by
  classical
  intro Y _ y u w hy hu uw
  have h1 := ForcedOne.degree_add_19_of_one h h16 h17 hy hu (orthGraph_adj.2 ⟨hy.ne_of_orth uw, uw⟩)
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
  have : (horizontal y w).ncard = ((orthGraph y).neighborFinset w).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext a
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, orthGraph_adj]
    exact ⟨fun h => ⟨hy.ne_of_orth h, h⟩, fun h => h.2⟩
  rw [this]; exact h1

theorem zeroInBase_21 (h : FifteenActive.Enumeration) (h16 : SeventeenActive.OnlyOne16)
    (h17 : TwoZeros.Search17With EighteenActive.graphs17) : ZeroInBaseNeeds 21 := by
  intro Y _ y u a b hy hu ua ub ab
  have h1 := SeventeenActive.zeroNeeds_twenty h h16 Y y u hy hu
  by_contra hn
  have h2 := TwoZeros.forced_twenty_unique h h16 h17 hy hu (by omega)
  obtain ⟨c, hc, ha, hb⟩ := h2.zero_zero hy ua ub
  rcases col_hit hc (Set.mem_univ u) (Set.mem_univ a) (Set.mem_univ b) ua ub ab with k | k | k
  exacts [hu c hc k, ha k, hb k]

end ClosedNeighbourhood
