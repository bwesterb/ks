import ForcedCosts.Triangle
import ForcedCosts.Degree
import ForcedCosts.Variant

/-! # Main theorems (math-model 056bk, 056bl section 3, 056bi section 4, 056bj introduction)

The results of computer searches are the hypotheses `CoplanarFive` (056bi section 3), `NineBases` (056bj; `NineBasesUpTo 4`: only `k ≤ 4`),
`UniqueTwenty` (056bi, theorem), `ZeroBases 21 10` (056bl), `ForcedOne.OneNeeds 23` (037b) and `ClosedNeighbourhood.OneDegree 19` (037).  The last two
follow from the searches at 15, 16 and 17 active rays (`inputs_037`).  027c, 036 and 057c section 2 are theorems.

`TenRays` below is the statement of 056bk sections 2 and 3; it is proved from the searches in two ways:
`tenRays hj h5 h19 h23` (`Ten.lean`: `NineBases`, `CoplanarFive`, 037, 037b) and
`tenRays_variant h4 hU h5 h19 h23` (`Variant.lean`, section 5: `NineBasesUpTo 4` and `UniqueTwenty` instead of `NineBases`).

Lists of bases: `nine_perp` (`Nine.lean`), `ten_one` (`Ten.lean`), `ten_one_variant` (`Variant.lean`), `ten_perp`, `small_free_ten` (`Twenty.lean`).  Below: finite sets of rays. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows Classical
open ClosedNeighbourhood (OneDegree)

namespace ForcedCosts

/-- 037 and 037b from the searches at 15, 16 and 17 active rays. -/
theorem inputs_037 (h : FifteenActive.Enumeration) (h16 : SeventeenActive.OnlyOne16) (h17 : ForcedOne.PrescribedAt17) :
    OneDegree 19 ∧ ForcedOne.OneNeeds 23 := ⟨ClosedNeighbourhood.oneDegree_19 h h16 h17, ForcedOne.oneNeeds_23 h h16 h17⟩

/-! ### 056bk sections 1 to 3 -/

section lists
variable {V : Type} {x : V → E} {F : Finset (Finset V)} {a u w : V}

/-- **056bk section 1, the common perpendicular `a` among the 21 rays** (not in the text): the bound 22 holds if the ten bases `F` and `a, u, w` are all
bases on their rays, that is, if neither `u` nor `w` makes a base with two rays of `F`. -/
theorem nine_perp_mate (h10 : TenRays) (hG : Geometric x F) (h9 : F.card = 9)
    (ha : a ∈ cover F) (au : (orthGraph x).Adj a u) (aw : (orthGraph x).Adj a w) (uw : (orthGraph x).Adj u w) (hu : Never x F u) (hw : Never x F w)
    (hG' : Geometric x (insert {a, u, w} F)) : 22 ≤ (cover F).ncard := by
  have hu' : u ∉ cover F := not_cover.2 (by have := never_mult hG.rays hG.base hu; omega)
  have hn : ({a, u, w} : Finset V) ∉ F := fun k => hu' ⟨_, k, by simp⟩
  have k := h10 V x _ a hG' (by rw [Finset.card_insert_of_notMem hn, h9]) fun c hc => by
    have k' := colours_mono hc (Finset.subset_insert _ F)
    obtain ⟨z, hz, hzc⟩ := hc.meets _ (Finset.mem_insert_self _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [hzc, absurd hzc (hu c k'), absurd hzc (hw c k')]
  have hsub : cover (insert {a, u, w} F) ⊆ cover F ∪ {u, w} := by
    rintro z ⟨t, ht, hz⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [Or.inl ha, Or.inr (by simp), Or.inr (by simp)]
    · exact Or.inl ⟨t, ht, hz⟩
  have k1 := Set.ncard_le_ncard hsub (cover_finite.union (by simp))
  have k2 := Set.ncard_union_le (cover F) {u, w}
  have k3 := Set.ncard_pair uw.ne
  omega

end lists

variable {V : Type} [Fintype V] {x : V → E} {D : Finset (Finset V)} {A B C : Finset V} {a c u v w y z : V}

/-- **056bk sections 2 and 3, for a finite set of rays**: with exactly ten bases and a ray that is 1 in every colouring there are at least 24 rays. -/
theorem ten_bases_one (h10 : TenRays) (hx : Cutting.IsRays x)
    (hT : (bases x).card = 10) (hu : ∀ c, Colours (orthGraph x) (bases x) c → u ∈ c) : 24 ≤ Fintype.card V := by
  have k := h10 V x _ u ⟨hx, fun t ht => Cutting.mem_bases.1 ht, fun t ht _ => Cutting.mem_bases.2 ht⟩ hT hu
  exact k.trans (by rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _)

/-! ### 056bk section 4 -/

/-- **056bk section 4, trees**, `T` bases, `n` rays, ray-critical; `D` a tree of `d = T - 9` bases joined by mutual pairs.  At least 22 rays in the nine
other bases; `n ≥ 24 + 2 d` (`28` for `d = 2`); `n ≥ 22 +` the number of rays of the tree. -/
theorem trees (h4 : NineBasesUpTo 4) (h5 : CoplanarFive) (h19 : OneDegree 19) (h : OneCut.RayCritical x) (hD : MutualTree x (bases x) D)
    (he : D.card + 9 = (bases x).card) : 22 ≤ (cover (bases x \ D)).ncard ∧ 24 + 2 * D.card ≤ Fintype.card V ∧
      22 + (D.biUnion id).card ≤ Fintype.card V :=
  ⟨tree_22 h4 h5 h19 h hD he, (tree_rays_all h4 h5 h19 h hD he).2, (tree_rays_all h4 h5 h19 h hD he).1⟩

/-- **Twelve bases, at most 29 rays: no base takes part in two mutual pairs.** -/
theorem no_two_mutual (h4 : NineBasesUpTo 4) (h5 : CoplanarFive) (h19 : OneDegree 19) (h : OneCut.RayCritical x) (hT : (bases x).card = 12)
    (hn : Fintype.card V ≤ 29) (h1 : (mutualGraph x (bases x)).Adj A B) (h2 : (mutualGraph x (bases x)).Adj A C) : B = C := by
  by_contra hBC
  obtain ⟨hD, h3⟩ := tree_of_two h1 h2 hBC
  have := (trees h4 h5 h19 h hD (by omega)).2.1
  omega

/-- The same for the arrows: at most one ray of a base is an end of a mutual pair. -/
theorem one_mutual_end (h4 : NineBasesUpTo 4) (h5 : CoplanarFive) (h19 : OneDegree 19) (h : OneCut.RayCritical x) (hT : (bases x).card = 12)
    (hn : Fintype.card V ≤ 29) (s : Source x (bases x) A a v) (s' : Source x (bases x) B v a) (t : Source x (bases x) A c w)
    (t' : Source x (bases x) C w c) : a = c := by
  obtain rfl := no_two_mutual h4 h5 h19 h hT hn ⟨a, v, s, s'⟩ ⟨c, w, t, t'⟩
  exact (link_unique (listed_of h.ks) s s' t t').1

/-- **Twelve bases, at most 30 rays: in a tree of three bases the two leaves share a ray.** -/
theorem three_share (h4 : NineBasesUpTo 4) (h5 : CoplanarFive) (h19 : OneDegree 19) (h : OneCut.RayCritical x) (hT : (bases x).card = 12)
    (hn : Fintype.card V ≤ 30) (hD : MutualTree x (bases x) D) (h3 : D.card = 3) :
    ∃ A B C, D = {A, B, C} ∧ (mutualGraph x (bases x)).Adj A B ∧ (mutualGraph x (bases x)).Adj B C ∧ (A ∩ C).card = 1 := by
  have k := (trees h4 h5 h19 h hD (by omega)).2.2
  obtain ⟨A, B, C, -, -, -, e, l1, l2, -, -, -, ⟨-, h9, -⟩ | ⟨h1, -⟩, -⟩ := three_bases (listed_of h.ks) (sourceCritical_of h) hD h3
  · omega
  · exact ⟨A, B, C, e, l1, l2, h1⟩

/-- **At least 13 bases, at most 31 rays: no tree of mutual pairs has `T - 9` bases.** -/
theorem no_large_tree (h4 : NineBasesUpTo 4) (h5 : CoplanarFive) (h19 : OneDegree 19) (h : OneCut.RayCritical x) (hT : 13 ≤ (bases x).card)
    (hn : Fintype.card V ≤ 31) (hD : MutualTree x (bases x) D) : D.card + 9 < (bases x).card := by
  have k := tree_card (listed_of h.ks) (sourceCritical_of h) hD
  by_contra hlt
  have := (trees h4 h5 h19 h hD (by omega)).2.1
  omega

/-- **Twelve bases, at most 29 rays: a predecessor set of two bases does not consist of two loose bases**; no predecessor set contains two. -/
theorem predecessors_loose (h10 : TenRays) (h : IsKS x)
    (hT : (bases x).card = 12) (hn : Fintype.card V ≤ 29) (y : V) : ((pred x (bases x) {y}).filter (LooseBase (bases x))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro A hA B hB
  rw [Finset.mem_filter] at hA hB
  by_contra hAB
  exact no_two_loose h10 h hT hn hA.2 hB.2 hAB hA.1 hB.1

/-! ### 056bl section 3 -/

/-- **056bl section 3, twelve bases.**  Arrows from two different bases `A`, `C` to different private rays of `B`: `B` is loose, disjoint from `A`
and `C`, and the nine other bases have at least 21 rays; with at most 29 rays `A` and `C` are not both loose. -/
theorem two_targets_in_one (h0 : ZeroBases 21 10) (h : IsKS x) (hT : (bases x).card = 12) (s : Source x (bases x) A a v)
    (s' : Source x (bases x) C c w) (hAC : A ≠ C) (hB : B ∈ bases x) (hv : PrivateSlot (bases x) B v) (hw : PrivateSlot (bases x) B w) (hvw : v ≠ w) :
    LooseBase (bases x) B ∧ Disjoint A B ∧ Disjoint C B ∧ 21 ≤ (cover (bases x \ {A, B, C})).ncard ∧
      (Fintype.card V ≤ 29 → ¬(LooseBase (bases x) A ∧ LooseBase (bases x) C)) := by
  obtain ⟨k1, k2, k3, k4⟩ := two_into_twelve h0 h hT s s' hAC hv hw hvw hB
  exact ⟨k1, k2, k3, k4, fun hn k => not_both_loose h0 h hT hn s s' hAC hv hw hvw hB k.1 k.2⟩

/-- **056bl section 3, twelve bases, at most 29 rays.**  Among the loose bases, with an arrow `A → B` if a private ray of `A` has its only extra neighbour
in `B`: at most one arrow enters each base; there is no path `A → B → C` with three different bases; every component is an isolated point, a mutual pair
or a star directed outwards, with at most three arrows. -/
theorem loose_arrows (h10 : TenRays) (h0 : ZeroBases 21 10) (h : IsKS x)
    (hT : (bases x).card = 12) (hn : Fintype.card V ≤ 29) :
    (∀ A B C, LooseArrow x (bases x) A C → LooseArrow x (bases x) B C → A = B) ∧
    (∀ A B C, LooseArrow x (bases x) A B → LooseArrow x (bases x) B C → A = C) ∧
    ∀ A, IsStar (LooseArrow x (bases x)) (component (LooseArrow x (bases x)) A) ∧ {B | LooseArrow x (bases x) A B}.ncard ≤ 3 :=
  ⟨fun _ _ _ => loose_into h10 h0 h hT hn, fun _ _ _ => loose_path h10 h hT hn, fun A =>
    ⟨component_star (fun _ => loose_irrefl) (fun _ _ _ => loose_into h10 h0 h hT hn) (fun _ _ _ => loose_path h10 h hT hn) A,
      star_size h A⟩⟩

/-! ### 056bi section 4: what the uniqueness of the twenty rays alone gives (weaker than the lines above, fewer hypotheses) -/

/-- **Two targets at equality: at least 21 residual rays**, from `UniqueTwenty` alone. -/
theorem pair_21 (hU : UniqueTwenty) (h : IsKS x) (he : (pred x (bases x) {y, z}).card + 9 = (bases x).card) :
    21 ≤ (cover (bases x \ pred x (bases x) {y, z})).ncard := by
  have hL := listed_of h
  by_contra hlt
  obtain ⟨c, hc, h0⟩ := small_free_ten hU hL.rays (base_rest (P := pred x (bases x) {y, z}) hL)
    (by have := card_rest (pred_sub (x := x) (F := bases x) (S := {y, z})); omega) (by omega) (Z := {y, z}) Finset.card_le_two
  obtain ⟨s, hs, k⟩ := union_forbids hL hc
  exact h0 s (by simpa using hs) k

/-- **Trees of `d = T - 9` bases: `n ≥ 23 + 2 d`**, without 056bi section 3 and 056bj. -/
theorem trees_bi (hU : UniqueTwenty) (h19 : OneDegree 19) (h23 : ForcedOne.OneNeeds 23) (h : OneCut.RayCritical x) (hD : MutualTree x (bases x) D)
    (he : D.card + 9 = (bases x).card) : 21 ≤ (cover (bases x \ D)).ncard ∧ 23 + 2 * D.card ≤ Fintype.card V := by
  have hL := listed_of h.ks
  have hs := sourceCritical_of h
  obtain ⟨A, hA, e, u, v, h3, -, hu, hv⟩ := exists_leaf hL hs hD
  have k := ten_perp hU h19 h23 hL.rays (base_rest (P := D) hL) (by have := card_rest hD.sub; omega)
    (adj_in (hL.base A (hD.sub hA)) ((h3.2.2.2 u).2 (by simp)) ((h3.2.2.2 v).2 (by simp)) h3.2.2.1) (fun c hc => free_never hL hD hu hc)
    fun c hc => free_never hL hD hv hc
  have k2 := lost (x := x) (P := D) (D.biUnion id) (tree_lost h hD he)
  have k3 := card_free hL hs hD
  have k4 := four_free hL hs hD
  exact ⟨k, by omega⟩

/-! ### Everything from the searches

056bk section 5: with `NineBasesUpTo 4` (four or fewer common multiplicities) for all results of 056bk. -/

/-- **Twelve bases, ray-critical, at most 29 rays**, from the results of searches, 056bj only for `k ≤ 4`: no base takes part in two mutual pairs; no
predecessor set contains two loose bases; the components of the arrows between loose bases are stars. -/
theorem twelve_29 (h4 : NineBasesUpTo 4) (hU : UniqueTwenty) (h5 : CoplanarFive) (h0 : ZeroBases 21 11) (e15 : FifteenActive.Enumeration)
    (h16 : SeventeenActive.OnlyOne16) (h17 : ForcedOne.PrescribedAt17) (h : OneCut.RayCritical x) (hT : (bases x).card = 12) (hn : Fintype.card V ≤ 29) :
    (∀ A B C, (mutualGraph x (bases x)).Adj A B → (mutualGraph x (bases x)).Adj A C → B = C) ∧
    (∀ y, ((pred x (bases x) {y}).filter (LooseBase (bases x))).card ≤ 1) ∧
    ∀ A, IsStar (LooseArrow x (bases x)) (component (LooseArrow x (bases x)) A) := by
  obtain ⟨h19, h23⟩ := inputs_037 e15 h16 h17
  have h10 := tenRays_variant h4 hU h5 h19 h23
  exact ⟨fun _ _ _ => no_two_mutual h4 h5 h19 h hT hn, predecessors_loose h10 h.ks hT hn,
    fun A => ((loose_arrows h10 (h0.mono (by norm_num)) h.ks hT hn).2.2 A).1⟩

end ForcedCosts
