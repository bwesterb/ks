import ClosedNeighbourhood.Drop

/-! # Deleting a ray and all its neighbours: main theorems (math-model 058)

Sections 1 and 2 are in `Basic.lean`, `Criterion.lean` (`extendsOne_iff`, `extendsZero_iff`, `active_test`,
`obstructions_disjoint`) and `Rows.lean` (`row_blocked`, `delete_one_iff`, `delete_zero_iff`, `single_witness`, `only_zz`,
`without_v_iff`, `degree_le_states`, `unpaired_le_states`, `least_one`, `least_zero`); the counts of section 1 in `Sizes.lean`
(`bases_count`, `unpaired_count`); the deletion of section 4 in `Drop.lean` (`forced_one`, `kept_card`, `kept_bases`).
Here: the inequalities. -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide

namespace ClosedNeighbourhood

variable {V : Type} [Fintype V] {x : V → E} {v h : V} {S W A U c : Set V}

/-! ### Section 3 -/

/-- Deleting a nonempty set leaves a colouring. -/
theorem colouring_without (hx : RayCritical x) (hW : W.Nonempty) : ∃ c, IsColouring x Wᶜ c := by
  obtain ⟨w, hw⟩ := hW
  exact colouring_of_needed hx.ks.isRays (hx.needed w) fun k => k hw

omit [Fintype V] in
/-- **No row with all obstructions hit by `W`: `v` is forced to 1 on `Y`**, and conversely. -/
theorem kept_one_iff (hx : IsRays x) (hW : W ⊆ horizontal x v) :
    AllOne x (kept x v W) v ↔ ∀ S, IsRow x v S → ∃ l ∈ obstructions x v S, ¬(l ∩ W).Nonempty := by
  rw [kept_allOne fun k => orth_irr hx v (hW k)]
  have := zero_possible_iff hx hW
  constructor
  · intro H S hS
    by_contra hn
    push Not at hn
    obtain ⟨c, hc, hv⟩ := this.2 ⟨S, hS, hn⟩
    exact hv (H c hc)
  · intro H c hc
    by_contra hv
    obtain ⟨S, hS, hn⟩ := this.1 ⟨c, hc, hv⟩
    obtain ⟨l, hl, h⟩ := H S hS
    exact h (hn l hl)

omit [Fintype V] in
/-- **No row with `P ⊆ W`: `v` is forced to 0 on `Y`**, and conversely. -/
theorem kept_zero_iff (hx : IsRays x) (hW : W ⊆ horizontal x v) :
    AllZero x (kept x v W) v ↔ ∀ S, IsRow x v S → ¬mustOne x v S ⊆ W := by
  rw [kept_allZero fun k => orth_irr hx v (hW k)]
  have := one_possible_iff hx hW
  constructor
  · intro H S hS hP
    obtain ⟨c, hc, hv⟩ := this.2 ⟨S, hS, hP⟩
    exact H c hc hv
  · intro H c hc hv
    obtain ⟨S, hS, hn⟩ := this.1 ⟨c, hc, hv⟩
    exact H S hS hn

/-- **Inequalities (1)**, with the inputs 037b (`OneNeeds 23`) and 037 (`OneDegree 19`) as hypotheses; the part on bases has none. -/
theorem sizes_one (hx : RayCritical x) (hW : W ⊆ horizontal x v) (hne : W.Nonempty)
    (hL : ∀ S, IsRow x v S → ∃ l ∈ obstructions x v S, ¬(l ∩ W).Nonempty) :
    (∃ a ∈ kept x v W, ∃ b ∈ kept x v W, Orth x v a ∧ Orth x v b ∧ Orth x a b) ∧
    (ForcedOne.OneNeeds 23 → 23 ≤ (kept x v W).ncard) ∧
    ∀ h ∈ kept x v W, Orth x v h → multIn x (kept x v W) h + 9 ≤ (basesIn x (kept x v W)).card ∧
      (OneDegree 19 → degIn x (kept x v W) h + 19 ≤ (kept x v W).ncard) := by
  have hr := hx.ks.isRays
  have hvW : v ∉ W := fun k => orth_irr hr v (hW k)
  have h1 := (kept_one_iff hr hW).2 hL
  obtain ⟨c, hc⟩ := colouring_without hx hne
  exact ⟨one_in_base hr ⟨_, col_kept hvW hc⟩ h1, fun h23 => h1.card hr h23 self_kept, fun h hh vh =>
    ⟨zero_bases NineRequired.basePrice_nine hr (one_zero hr h1 vh) hh, fun h19 => one_degree h19 hr h1 self_kept hh vh⟩⟩

/-- **Every surviving mate has degree at most three in `Y`: at least 25 rays**, by 051g. -/
theorem sizes_one_low (hx : RayCritical x) (hW : W ⊆ horizontal x v) (hne : W.Nonempty)
    (hL : ∀ S, IsRow x v S → ∃ l ∈ obstructions x v S, ¬(l ∩ W).Nonempty) (h25 : LowMatesNeed 25)
    (hd : ∀ a ∈ kept x v W, ∀ b ∈ kept x v W, Orth x v a → Orth x v b → Orth x a b → degIn x (kept x v W) a ≤ 3) :
    25 ≤ (kept x v W).ncard := by
  have hr := hx.ks.isRays
  have hvW : v ∉ W := fun k => orth_irr hr v (hW k)
  obtain ⟨c, hc⟩ := colouring_without hx hne
  exact low_mates h25 hr ((kept_one_iff hr hW).2 hL) self_kept ⟨_, col_kept hvW hc⟩ hd

/-- **Inequalities (2)**, with 030/028 (`ZeroNeeds 20`) and 051e (`ZeroInBaseNeeds 21`) as hypotheses; the part on bases has none.
Any system of rays, critical or not, and `W` may be empty. -/
theorem sizes_zero (hx : IsRays x) (hW : W ⊆ horizontal x v) (hP : ∀ S, IsRow x v S → ¬mustOne x v S ⊆ W) :
    multIn x (kept x v W) v + 9 ≤ (basesIn x (kept x v W)).card ∧
    (ThreeLoose.ZeroNeeds 20 → 20 ≤ (kept x v W).ncard) ∧
    (ZeroInBaseNeeds 21 → 0 < multIn x (kept x v W) v → 21 ≤ (kept x v W).ncard) := by
  classical
  have h0 := (kept_zero_iff hx hW).2 hP
  refine ⟨zero_bases NineRequired.basePrice_nine hx h0 self_kept, fun h20 => h0.card hx h20 self_kept, fun h21 hpos => ?_⟩
  unfold multIn at hpos
  obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter, mem_basesIn] at ht
  obtain ⟨⟨ht, hA⟩, hv⟩ := ht
  obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := triple_of_isBase ht
  have ha := hA a (by simp)
  have hb := hA b (by simp)
  have hd := hA d (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  exacts [zero_in_base h21 hx h0 self_kept hb hd ab ad bd, zero_in_base h21 hx h0 self_kept ha hd (orth_symm ab) bd ad,
    zero_in_base h21 hx h0 self_kept ha hb (orth_symm ad) (orth_symm bd) ab]

/-- **A failed size test shows a row** with the bit 0 (first part) or 1 (second part) after deleting `W`. -/
theorem failed_test (hx : RayCritical x) (hW : W ⊆ horizontal x v) (hne : W.Nonempty) :
    (((∃ h ∈ kept x v W, Orth x v h ∧ (basesIn x (kept x v W)).card < multIn x (kept x v W) h + 9) ∨
        (ForcedOne.OneNeeds 23 ∧ (kept x v W).ncard < 23)) →
      ∃ S, IsRow x v S ∧ ∀ l ∈ obstructions x v S, (l ∩ W).Nonempty) ∧
    (((basesIn x (kept x v W)).card < multIn x (kept x v W) v + 9 ∨ (ThreeLoose.ZeroNeeds 20 ∧ (kept x v W).ncard < 20)) →
      ∃ S, IsRow x v S ∧ mustOne x v S ⊆ W) := by
  constructor
  · intro H
    by_contra hn
    push Not at hn
    obtain ⟨-, h2, h3⟩ := sizes_one hx hW hne fun S hS => by
      obtain ⟨l, hl, k⟩ := hn S hS; exact ⟨l, hl, by rw [k]; exact Set.not_nonempty_empty⟩
    rcases H with ⟨h, hh, vh, k⟩ | ⟨h23, k⟩
    · have := (h3 h hh vh).1; omega
    · have := h2 h23; omega
  · intro H
    by_contra hn
    push Not at hn
    obtain ⟨h1, h2, -⟩ := sizes_zero hx.ks.isRays hW hn
    rcases H with k | ⟨h20, k⟩
    · omega
    · have := h2 h20; omega

/-! ### Section 4 -/

omit [Fintype V] in
/-- A ray of a covered set that is an unpaired horizontal is in a pair of `M_h`. -/
theorem pair_exists (hx : IsRays x) (hc : Covered x) (hh : h ∈ unpaired x v) : ∃ a b, IsPair x v h a b := by
  obtain ⟨a, b, ha, hb, ab⟩ := hc h
  refine ⟨a, b, isPair_of hx hh.1 ha hb ab ?_ ?_⟩
  · rintro rfl; exact hh.2 b ab hb
  · rintro rfl; exact hh.2 a (orth_symm ab) ha

/-- **Each deleted ray takes at least one base with it.** -/
theorem card_le_lostBases (hx : IsRays x) (hc : Covered x) (hU : U ⊆ removable x v) : U.ncard ≤ lostBases x v U := by
  classical
  have e : U.ncard = ∑ h with h ∈ U, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset]; congr 1; ext; simp
  unfold lostBases
  rw [e]
  refine Finset.sum_le_sum fun h hh => ?_
  have hh := hU (Finset.mem_filter.1 hh).2
  obtain ⟨a, b, p⟩ := pair_exists hx hc hh.1
  refine Finset.card_pos.2 ⟨{h, a, b}, mem_pairBases.2 ⟨isBase_triple hx p.ha p.hb p.ab, by simp, ?_⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨(hor_ne hx hh.1.1).symm, p.left.1.symm, p.right.1.symm⟩

/-- **The simultaneous deletion bounds with any numbers**: `k` bases to force a 0, `N` rays to force a 1, `m` for the degree of a
neighbour of a forced one.  For every subset `U` of the set `W = removable x v` of the text. -/
theorem deletion_bounds_general (hx : RayCritical x) (hU : U ⊆ removable x v) {k : ℕ} (hk : Cutting.BasePrice k) :
    lostBases x v U + k + 1 ≤ (Cutting.bases x).card ∧
    (∀ N, ForcedOne.OneNeeds N → lostRays x v U + N ≤ Fintype.card V) ∧
    ∀ h, Orth x v h → h ∉ U → lostBases x v U + (Cutting.through x h).card + k ≤ (Cutting.bases x).card ∧
      ∀ m, OneDegree m → lostRays x v U + (horizontal x h).ncard + m ≤ Fintype.card V := by
  have hr := hx.ks.isRays
  have hc := covered_of hx
  have h1 : AllOne x (kept x v U) v := (kept_allOne (not_mem_U hr hU)).2 (forced_one hx.ks hU)
  have hb := kept_bases hr hU
  have hn := kept_card hr hc hU
  have key : ∀ h, Orth x v h → h ∉ U → lostBases x v U + (Cutting.through x h).card + k ≤ (Cutting.bases x).card ∧
      ∀ m, OneDegree m → lostRays x v U + (horizontal x h).ncard + m ≤ Fintype.card V := by
    intro h vh hh
    have hk' := (neighbours_kept hr hc hU vh hh).1
    have := zero_bases hk hr (one_zero hr h1 vh) hk'
    rw [kept_mult hr hc hU vh hh] at this
    refine ⟨by omega, fun m hm => ?_⟩
    have := one_degree hm hr h1 self_kept hk' vh
    rw [kept_deg hr hc hU vh hh] at this
    omega
  refine ⟨?_, fun N hN => ?_, key⟩
  · classical
    obtain ⟨a, b, va, vb, ab⟩ := hc v
    have := (key a va (mate_not hU vb ab)).1
    have : 0 < (Cutting.through x a).card :=
      Finset.card_pos.2 ⟨{a, v, b}, mem_through.2 ⟨isBase_triple hr (orth_symm va) ab vb, by simp⟩⟩
    omega
  · have := h1.card hr hN self_kept; omega

/-- **The simultaneous deletion bounds** of the text, for every subset `U` of `W`.  No search and no hypothesis for the bases (027c);
037b and 037 for the rays.  `U` may be empty. -/
theorem deletion_bounds (hx : RayCritical x) (hU : U ⊆ removable x v) :
    lostBases x v U + 10 ≤ (Cutting.bases x).card ∧
    (ForcedOne.OneNeeds 23 → lostRays x v U + 23 ≤ Fintype.card V) ∧
    ∀ h, Orth x v h → h ∉ U → lostBases x v U + (Cutting.through x h).card + 9 ≤ (Cutting.bases x).card ∧
      (OneDegree 19 → lostRays x v U + (horizontal x h).ncard + 19 ≤ Fintype.card V) := by
  obtain ⟨h1, h2, h3⟩ := deletion_bounds_general hx hU NineRequired.basePrice_nine
  exact ⟨h1, h2 23, fun h vh hh => ⟨(h3 h vh hh).1, (h3 h vh hh).2 19⟩⟩

omit [Fintype V] in
/-- **General form of section 4**, for any set of rays: deleting rays of `W` does not change whether `v` can be 0. -/
theorem zero_unchanged (hx : IsRays x) (hU : U ⊆ removable x v) :
    (∃ c, IsColouring x Uᶜ c ∧ v ∉ c) ↔ ∃ c, IsColouring x Set.univ c ∧ v ∉ c := by
  constructor
  · rintro ⟨c, hc, hv⟩; exact restore hx hU hc hv
  · rintro ⟨c, hc, hv⟩
    exact ⟨c ∩ Uᶜ, ⟨fun _ h => h.2, fun a ha b hb => hc.not_orth a ha.1 b hb.1, fun T hT hA => by
      obtain ⟨i, hi⟩ := hc.meets T hT fun _ => trivial
      exact ⟨i, hi, hA i⟩⟩, fun h => hv h.1⟩

/-- **All mates of `v` of degree at most three and something deleted: `c ≤ n - 25`**, by 051g. -/
theorem deletion_bound_low (hx : RayCritical x) (hU : U ⊆ removable x v) (hne : U.Nonempty) (h25 : LowMatesNeed 25)
    (hd : ∀ a b, Orth x v a → Orth x v b → Orth x a b → (horizontal x a).ncard ≤ 3) :
    lostRays x v U + 25 ≤ Fintype.card V := by
  have hr := hx.ks.isRays
  have hc := covered_of hx
  have hvU := not_mem_U hr hU
  obtain ⟨c, hc'⟩ := colouring_without hx hne
  have := low_mates h25 hr ((kept_allOne hvU).2 (forced_one hx.ks hU)) self_kept ⟨_, col_kept hvU hc'⟩
    fun a _ b _ va vb ab => by rw [kept_deg hr hc hU va (mate_not hU vb ab)]; exact hd a b va vb ab
  have := kept_card hr hc hU
  omega

/-- One deleted ray: `c = 1 +` its unmarked contacts. -/
theorem lostRays_single (v h : V) : lostRays x v {h} = 1 + {a | a ∈ contact x v h ∧ ¬Marked x v a}.ncard := by
  classical
  unfold lostRays
  rw [Set.ncard_singleton]
  congr 1
  exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans (Finset.sum_singleton _ h)

/-! ### Rays that point to `v`, for any number of bases -/

/-- **A private ray with three neighbours points to exactly one ray.** -/
theorem pointsTo_unique (hx : IsRays x) (h1 : (Cutting.through x h).card = 1) (h3 : (horizontal x h).ncard = 3) :
    ∃! v, PointsTo x h v := by
  classical
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h1
  have htm : t ∈ Cutting.through x h := by rw [ht]; simp
  obtain ⟨hb, hht⟩ := mem_through.1 htm
  have hsub : (↑(t.erase h) : Set V) ⊆ horizontal x h := fun a ha => by
    have ha := Finset.mem_erase.1 (Finset.mem_coe.1 ha)
    exact (orthGraph_adj.1 (hb.isClique hht ha.2 (Ne.symm ha.1))).2
  have hdiff : (horizontal x h \ ↑(t.erase h)).ncard = 1 := by
    have := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hht, hb.card_eq, h3] at this
    omega
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.1 hdiff
  have mem : ∀ w, PointsTo x h w ↔ w ∈ horizontal x h \ ↑(t.erase h) := fun w => by
    constructor
    · exact fun p => ⟨p.orth, fun k => p.extra t htm (Finset.mem_of_mem_erase (Finset.mem_coe.1 k))⟩
    · rintro ⟨k1, k2⟩
      refine ⟨h1, h3, k1, fun s hs hw => k2 ?_⟩
      rw [ht, Finset.mem_singleton] at hs
      subst hs
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨(hx.ne_of_orth k1).symm, hw⟩)
  exact ⟨v, (mem v).2 (by rw [hv]; rfl), fun w hw => by have := (mem w).1 hw; rw [hv] at this; exact this⟩

/-- **A ray that points to `v` is in the set `W` at `v`**, and its deletion loses one base. -/
theorem PointsTo.removable (hx : IsRays x) (p : PointsTo x h v) : h ∈ removable x v ∧ (pairBases x v h).card = 1 := by
  classical
  have vh := orth_symm p.orth
  have hu : h ∈ unpaired x v := ⟨vh, fun k vk hk =>
    p.extra {v, h, k} (mem_through.2 ⟨isBase_triple hx vh vk hk, by simp⟩) (by simp)⟩
  refine ⟨⟨hu, Or.inr ?_⟩, ?_⟩
  · have : contact x v h = horizontal x h \ {v} := by
      ext a
      constructor
      · exact fun k => ⟨k.2, k.1.1⟩
      · exact fun k => ⟨⟨k.2, fun va => hu.2 a va k.1⟩, k.1⟩
    rw [this, Set.ncard_sdiff_singleton_of_mem (show v ∈ horizontal x h from p.orth), p.three]
  · rw [← p.priv]
    congr 1
    ext t
    rw [mem_pairBases, mem_through]
    exact ⟨fun k => ⟨k.1, k.2.1⟩, fun k => ⟨k.1, k.2, p.extra t (mem_through.2 k)⟩⟩

theorem lostBases_pointers (hx : IsRays x) (hU : ∀ h ∈ U, PointsTo x h v) : lostBases x v U = U.ncard := by
  classical
  unfold lostBases
  rw [Finset.sum_congr rfl fun h hh => ((hU h (Finset.mem_filter.1 hh).2).removable hx).2, Finset.sum_const, smul_eq_mul,
    mul_one, ← Set.ncard_coe_finset]
  congr 1; ext; simp

/-- **At most `T - 10` rays point to the same ray `v`**, and at most `T - 9 - m` if another neighbour of `v` is in `m` bases. -/
theorem pointers_le (hx : RayCritical x) (v : V) :
    {h | PointsTo x h v}.ncard + 10 ≤ (Cutting.bases x).card ∧
    ∀ k, Orth x v k → ¬PointsTo x k v → {h | PointsTo x h v}.ncard + (Cutting.through x k).card + 9 ≤ (Cutting.bases x).card := by
  have hr := hx.ks.isRays
  have hU : {h | PointsTo x h v} ⊆ removable x v := fun h p => (PointsTo.removable hr p).1
  have e := lostBases_pointers (U := {h | PointsTo x h v}) hr fun h k => k
  obtain ⟨h1, -, h3⟩ := deletion_bounds hx hU
  rw [e] at h1 h3
  exact ⟨h1, fun k vk hk => (h3 k vk hk).1⟩

/-- **Deleting a ray that points to `v`, and any of its private mates `D`, forces `v` to 1.**  The bases left are those
without `h`: `T - 1`. -/
theorem pointer_forces (hx : IsKS x) (p : PointsTo x h v) {D : Set V}
    (hD : ∀ a ∈ D, (Cutting.through x a).card = 1 ∧ ∃ b, Orth x h a ∧ Orth x h b ∧ Orth x a b) :
    AllOne x (insert h D)ᶜ v ∧ (basesIn x (insert h D)ᶜ).card + 1 = (Cutting.bases x).card := by
  classical
  have hr := hx.isRays
  -- a base without `h` has no ray of `D`
  have key : ∀ t, Exchange.IsBase x t → h ∉ t → ∀ a ∈ t, a ∉ D := by
    intro t ht hh a ha haD
    obtain ⟨h1, b, h2, h3, h4⟩ := hD a haD
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h1
    have m1 : t ∈ Cutting.through x a := mem_through.2 ⟨ht, ha⟩
    have m2 : ({h, a, b} : Finset V) ∈ Cutting.through x a := mem_through.2 ⟨isBase_triple hr h2 h3 h4, by simp⟩
    rw [hs, Finset.mem_singleton] at m1 m2
    exact hh (by rw [m1, ← m2]; simp)
  constructor
  · intro c hc
    refine forced_one hx (U := {h}) (by rintro _ rfl; exact (p.removable hr).1) c ⟨fun a ha k => hc.subset ha (Or.inl k), hc.not_orth,
      fun T hT hA => hc.meets T hT fun i => ?_⟩
    rintro (k | k)
    · exact hA i k
    · refine key {T 0, T 1, T 2} (isBase_triple hr (hT 0 1 (by decide)) (hT 0 2 (by decide)) (hT 1 2 (by decide))) ?_ (T i) ?_ k
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hA 0 e.symm, fun e => hA 1 e.symm, fun e => hA 2 e.symm⟩
      · fin_cases i <;> simp
  · have e : basesIn x (insert h D)ᶜ = (Cutting.bases x).filter fun t => h ∉ t := by
      ext t
      rw [mem_basesIn, Finset.mem_filter, mem_bases]
      refine and_congr_right fun ht => ⟨fun k hh => k h hh (Or.inl rfl), fun k a ha => ?_⟩
      rintro (rfl | haD)
      exacts [k ha, key t ht k a ha haD]
    have h2 : (Cutting.bases x).filter (fun t => h ∈ t) = Cutting.through x h := by
      ext t; rw [Finset.mem_filter, mem_bases, mem_through]
    have h3 := Finset.card_filter_add_card_filter_not (s := Cutting.bases x) (fun t => h ∈ t)
    rw [h2, p.priv] at h3
    rw [e]; omega

/-! ### At eleven bases -/

/-- **At eleven bases different private rays with three neighbours point to different rays.** -/
theorem eleven_different (hx : RayCritical x) (h11 : (Cutting.bases x).card = 11) {h h' v : V} (p : PointsTo x h v)
    (p' : PointsTo x h' v) : h = h' := by
  have h1 := (pointers_le hx v).1
  have h2 : {h | PointsTo x h v}.ncard ≤ 1 := by omega
  exact (Set.ncard_le_one (Set.toFinite _)).1 h2 h p h' p'

/-- **At eleven bases every neighbour of a target is private.** -/
theorem eleven_private (hx : RayCritical x) (h11 : (Cutting.bases x).card = 11) (p : PointsTo x h v) {k : V}
    (vk : Orth x v k) : (Cutting.through x k).card = 1 := by
  classical
  have hr := hx.ks.isRays
  by_cases pk : PointsTo x k v
  · exact pk.priv
  have h1 := (pointers_le hx v).2 k vk pk
  have h2 : 0 < {h | PointsTo x h v}.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨h, p⟩
  obtain ⟨a, b, ka, kb, ab⟩ := covered_of hx k
  have : 0 < (Cutting.through x k).card := Finset.card_pos.2 ⟨{k, a, b}, mem_through.2 ⟨isBase_triple hr ka kb ab, by simp⟩⟩
  omega

/-- **At eleven bases the ten bases without `h` force its target to 1**, also without any of the private mates of `h`. -/
theorem eleven_forced (hx : RayCritical x) (h11 : (Cutting.bases x).card = 11) (p : PointsTo x h v) {D : Set V}
    (hD : ∀ a ∈ D, (Cutting.through x a).card = 1 ∧ ∃ b, Orth x h a ∧ Orth x h b ∧ Orth x a b) :
    AllOne x (insert h D)ᶜ v ∧ (basesIn x (insert h D)ᶜ).card = 10 := by
  obtain ⟨h1, h2⟩ := pointer_forces hx.ks p hD
  exact ⟨h1, by omega⟩

/-- **At eleven bases a ray with a shared neighbour is no target**; in particular a private ray with a shared mate. -/
theorem eleven_not_target (hx : RayCritical x) (h11 : (Cutting.bases x).card = 11) {k a : V} (ka : Orth x k a)
    (ha : 2 ≤ (Cutting.through x a).card) (g : V) : ¬PointsTo x g k := fun p => by
  have := eleven_private hx h11 p ka; omega

/-- An unpaired horizontal ray is in no base with `v`. -/
theorem pairBases_unpaired (hx : IsRays x) (hh : h ∈ unpaired x v) : pairBases x v h = Cutting.through x h := by
  classical
  ext t
  rw [mem_pairBases, mem_through]
  refine ⟨fun k => ⟨k.1, k.2.1⟩, fun k => ⟨k.1, k.2, fun hv => ?_⟩⟩
  obtain ⟨ht, hht⟩ := k
  obtain ⟨d, hd⟩ : ∃ d, d ∈ (t.erase v).erase h := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hor_ne hx hh.1, hht⟩), Finset.card_erase_of_mem hv, ht.card_eq]; norm_num
  simp only [Finset.mem_erase] at hd
  exact hh.2 d (orthGraph_adj.1 (ht.isClique hv hd.2.2 (Ne.symm hd.2.1))).2 (orthGraph_adj.1 (ht.isClique hht hd.2.2 (Ne.symm hd.1))).2

/-- **At eleven bases the whole set `W` at `v` has at most one ray, and if it has one, every neighbour of `v` is private** (not in
the text, which says this for rays that point to `v`). -/
theorem eleven_removable (hx : RayCritical x) (h11 : (Cutting.bases x).card = 11) (hh : h ∈ removable x v) :
    removable x v = {h} ∧ ∀ k, Orth x v k → (Cutting.through x k).card = 1 := by
  classical
  have hr := hx.ks.isRays
  have hc := covered_of hx
  have h1 := card_le_lostBases hr hc (subset_refl (removable x v))
  obtain ⟨h2, -, h3⟩ := deletion_bounds hx (subset_refl (removable x v))
  have h4 : (removable x v).ncard ≤ 1 := by omega
  have e : removable x v = {h} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hh, fun k hk => (Set.ncard_le_one (Set.toFinite _)).1 h4 k hk h hh⟩
  have h5 : lostBases x v {h} = (Cutting.through x h).card := by
    unfold lostBases
    rw [← pairBases_unpaired hr hh.1]
    exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans (Finset.sum_singleton _ h)
  have pos : ∀ k, 0 < (Cutting.through x k).card := fun k => by
    obtain ⟨a, b, ka, kb, ab⟩ := hc k
    exact Finset.card_pos.2 ⟨{k, a, b}, mem_through.2 ⟨isBase_triple hr ka kb ab, by simp⟩⟩
  rw [e] at h2 h3
  have := pos h
  refine ⟨e, fun k vk => ?_⟩
  have := pos k
  by_cases kh : k = h
  · subst kh; omega
  · have := (h3 k vk kh).1; omega

/-! ### With the searches as the only hypotheses -/

/-- The bounds of section 4 for the rays, from the three searches of 037b (15, 16, 17 rays). -/
theorem deletion_bounds_of_searches (hx : RayCritical x) (hU : U ⊆ removable x v) (h : FifteenActive.Enumeration)
    (h16 : SeventeenActive.OnlyOne16) (h17 : ForcedOne.PrescribedAt17) :
    lostRays x v U + 23 ≤ Fintype.card V ∧
      ∀ h, Orth x v h → h ∉ U → lostRays x v U + (horizontal x h).ncard + 19 ≤ Fintype.card V := by
  obtain ⟨-, h2, h3⟩ := deletion_bounds hx hU
  exact ⟨h2 (ForcedOne.oneNeeds_23 h h16 h17), fun k vk hk => (h3 k vk hk).2 (oneDegree_19 h h16 h17)⟩

end ClosedNeighbourhood
