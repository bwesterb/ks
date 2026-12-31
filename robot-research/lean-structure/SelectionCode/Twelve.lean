import SelectionCode.Short
import SelectionCode.Sites
import SelectionCode.Rado

/-!
# Twelve bases on 29 or 30 rays (082b, section 4; 082c, section 3)
-/

open scoped InnerProductSpace

namespace SelectionCode

open Classical Module TriangleRules
open TwoThreefold (bases mul)

variable {V : Type} [Fintype V] {x : V → E}

/-! ### Geometry -/

lemma tri_bases (x : V → E) : Tri (orthGraph x) (bases (orthGraph x)) := fun _ ht => SixUntouched.mem_clique.1 ht

/-- **Different rays of 3-space**: a list of bases satisfies `Girth5`. -/
theorem girth_of_rays (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : Tri (orthGraph x) T) : Girth5 T := by
  have lin : ∀ s ∈ T, ∀ t ∈ T, ∀ a ∈ s, ∀ b ∈ s, a ∈ t → b ∈ t → s ≠ t → a = b := by
    intro s hs t ht a as b bs at' bt n
    have := FlatBudget.linear_of_embedding (G := orthGraph x) (x := x) ⟨hx.ne_zero, hx.not_parallel, fun _ _ h => h.2⟩ hT s hs t ht n
    exact Finset.card_le_one.1 this a (Finset.mem_inter.2 ⟨as, at'⟩) b (Finset.mem_inter.2 ⟨bs, bt⟩)
  have ring : ∀ {a b c d : V}, (orthGraph x).Adj a b → (orthGraph x).Adj b c → (orthGraph x).Adj c d → (orthGraph x).Adj d a → a = c ∨ b = d := by
    intro a b c d h1 h2 h3 h4
    by_contra n
    push Not at n
    exact BowTies.no_ring_of_four hx n.1 n.2 h1.2 h2.2 h3.2 h4.2
  have adj : ∀ {t}, t ∈ T → ∀ {a b}, a ∈ t → b ∈ t → a ≠ b → (orthGraph x).Adj a b := fun ht _ _ ha hb n => (hT _ ht).isClique ha hb n
  refine ⟨lin, ?_, ?_⟩
  · intro s hs t ht u hu a b c as at' bt bu cu cs st tu us
    by_contra ab
    have ca : c ≠ a := fun e => ab (lin t ht u hu a at' b bt (e ▸ cu) bu tu)
    have cb : c ≠ b := fun e => ab (lin s hs t ht a as b (e ▸ cs) at' bt st)
    -- the third ray of `t` is `c`
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (show 0 < ((t.erase a).erase b).card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm ab, bt⟩), Finset.card_erase_of_mem at', (hT t ht).card_eq]; norm_num)
    simp only [Finset.mem_erase] at hz
    obtain ⟨zb, za, zt⟩ := hz
    have e : z = c := (ring (adj ht zt at' za) (adj hs as cs ca.symm) (adj hu cu bu cb) (adj ht bt zt zb.symm)).resolve_right ab
    subst e
    exact cb (lin t ht u hu _ zt _ bt cu bu tu)
  · intro r hr s hs t ht u hu a b c d ar as bs bt ct cu du dr ab bc cd da
    exact ring (adj hs as bs ab) (adj ht bt ct bc) (adj hu cu du cd) (adj hr dr ar da)

lemma TwelveCovered.rays (h : TwelveCovered x) : BowTies.IsRays x := ⟨h.ks.ne_zero, h.ks.not_parallel⟩

lemma thr_card (v : V) : (thr (bases (orthGraph x)) v).card = mul (orthGraph x) v := by
  rw [TenAway.mul_eq]; congr 1

/-- **Flat**, by 056ay. -/
theorem TwelveCovered.flat (h : TwelveCovered x) (N : TenAway.RuleOfTen) (hn : Fintype.card V ≤ 30) : FlatBudget.Flat (bases (orthGraph x)) := by
  intro v
  have h1 := N x h.ks hn v
  have h2 := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => v ∈ t)
  have h3 := h.twelve
  change (Finset.filter (fun t => v ∈ t) (bases (orthGraph x))).card ≤ 2
  omega

/-- **Ray-critical**, by 056x: deleting a ray removes a base. -/
theorem TwelveCovered.critical (h : TwelveCovered x) (N : TwelveThroughThirty.TwelveBases) (hn : Fintype.card V ≤ 30) : OneCut.RayCritical x := by
  refine ⟨h.ks, ?_⟩
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub h.ks
  have sub := TenAway.part_bases h.ks S
  have h12 := N _ hS.ks ((Fintype.card_subtype_le _).trans hn)
  have e := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_map, h.twelve]; exact h12)
  have all : ∀ v, v ∈ S := fun v => by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (h.covered v)
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    rw [← e] at t1
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 t1
    obtain ⟨u, -, hu⟩ := Finset.mem_map.1 t2
    exact hu ▸ u.2
  intro v
  obtain ⟨c, h1, h2, h3⟩ := hS.needed ⟨v, all v⟩
  refine ⟨{u | (⟨u, all u⟩ : {v // v ∈ S}) ∈ c}, h1, fun a ha b hb ab => h2 _ ha _ hb ⟨fun e => ab.1 (congrArg Subtype.val e), ab.2⟩, fun t ht hv => ?_⟩
  have ht' : t ∈ bases (orthGraph x) := SixUntouched.mem_clique.2 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
  rw [← e] at ht'
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht'
  obtain ⟨u, us, uc⟩ := h3 s (by have h' := hs; unfold TwoThreefold.bases at h'; convert h') fun m => hv (Finset.mem_map.2 ⟨_, m, rfl⟩)
  exact ⟨u.1, Finset.mem_map.2 ⟨u, us, rfl⟩, uc⟩

lemma crit_of (h : OneCut.RayCritical x) : Crit (orthGraph x) (bases (orthGraph x)) := fun v => by
  obtain ⟨c, h1, h2, h3⟩ := h.needed v
  exact ⟨c, h1, h2, fun t ht hv => h3 t (SimpleGraph.mem_cliqueFinset_iff.2 (SixUntouched.mem_clique.1 ht)) hv⟩

lemma TwelveCovered.thr_pos (h : TwelveCovered x) (v : V) : 1 ≤ (thr (bases (orthGraph x)) v).card := by rw [thr_card]; exact h.covered v

/-- `36 - n` shared rays. -/
theorem TwelveCovered.card_shared (h : TwelveCovered x) (N : TenAway.RuleOfTen) (hn : Fintype.card V ≤ 30) : Fintype.card V + (shared (bases (orthGraph x))).card = 36 := by
  have s : ∑ t ∈ bases (orthGraph x), t.card = ∑ v, (thr (bases (orthGraph x)) v).card := by
    simp only [thr, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by simp
  rw [Finset.sum_congr rfl fun t ht => (tri_bases x t ht).card_eq, Finset.sum_const, h.twelve, smul_eq_mul] at s
  have e : ∑ v, (thr (bases (orthGraph x)) v).card = ∑ v : V, (1 + if 2 ≤ (thr (bases (orthGraph x)) v).card then 1 else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 := h.thr_pos v
    have h2 : (thr (bases (orthGraph x)) v).card ≤ 2 := by rw [show thr _ v = NoFourfold.through (bases (orthGraph x)) v by ext t; simp [thr, NoFourfold.through]]; exact h.flat N hn v
    split_ifs <;> omega
  rw [e, Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at s
  exact s.symm

/-- **What is used of the 29 or 30 rays.** -/
structure Facts {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop where
  tri : Tri G T
  flat : FlatBudget.Flat T
  girth : Girth5 T
  seven : (shared T).card ≤ 7
  covered : ∀ v, 1 ≤ (thr T v).card
  twelve : T.card = 12
  unc : GraphUncolourable G T
  crit : Crit G T

theorem TwelveCovered.facts (h : TwelveCovered x) (N : Inputs) (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) : Facts (orthGraph x) (bases (orthGraph x)) where
  tri := tri_bases x
  flat := h.flat N.ten (by omega)
  girth := girth_of_rays h.rays (tri_bases x)
  seven := by have := h.card_shared N.ten (by omega); omega
  covered := h.thr_pos
  twelve := h.twelve
  unc := TwoThreefold.unc h.ks
  crit := crit_of (h.critical N.twelve (by omega))

/-! ### The number of tests (082c, section 3) -/

section
variable {G : SimpleGraph V} {T : Finset (Finset V)}

/-- The dimension is `n - 12`. -/
theorem Facts.dim (h : Facts G T) : finrank F2 (code T) + 12 = Fintype.card V := by
  rw [← h.twelve]; exact dim_code_independent (independent_of_girth h.tri h.flat h.girth h.seven)

lemma private_iff (h : Facts G T) (v : V) : Private T v ↔ v ∉ shared T := by
  have := h.covered v
  rw [mem_shared, Private]; omega

/-- The list of 082c, section 3: the extra pairs and the bases with two or three shared rays suffice. -/
theorem Facts.suffices (h : Facts G T) : Sufficient T (extraPairs G T ∪ linked T) := by
  refine (omit_two_private h.tri h.unc).mono fun F hF => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hF
  rcases mem_sites.1 h1 with hT | hE
  · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hT, ?_⟩)
    have c : {v ∈ F | v ∈ shared T}.card + {v ∈ F | Private T v}.card = 3 := by
      rw [← (h.tri F hT).card_eq, ← Finset.card_filter_add_card_filter_not (s := F) (fun v => v ∈ shared T)]
      congr 2; ext v; rw [Finset.mem_filter, Finset.mem_filter, private_iff h]
    have : ¬2 ≤ {v ∈ F | Private T v}.card := fun k => h2 ⟨hT, k⟩
    change 2 ≤ {v ∈ F | v ∈ shared T}.card
    omega
  · exact Finset.mem_union_left _ hE

/-- A word that vanishes at all sites of a sufficient list is a cycle of `H`. -/
lemma Facts.van_cycles (h : Facts G T) {I : Finset (Finset V)} (hI : I ⊆ sites G T) (hS : Sufficient T I) {b : code T} (hb : b ∈ van T (rays I)) : b.1 ∈ cycles T := by
  refine ⟨b.2, fun v hv => ?_⟩
  obtain ⟨F, h1, -, h3⟩ := extra_at_private h.tri h.unc h.crit hI hS ((private_iff h v).2 hv)
  exact mem_van.1 hb v (mem_rays.2 ⟨F, h1, h3⟩)

lemma Facts.finrank_van (h : Facts G T) {I : Finset (Finset V)} (hI : I ⊆ sites G T) (hS : Sufficient T I) : finrank F2 (van T (rays I)) ≤ finrank F2 (cycles T) := by
  rw [← Submodule.finrank_map_subtype_eq (code T) (van T (rays I))]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨b, hb, rfl⟩
  exact h.van_cycles hI hS hb

/-- **The span of an irredundant list has at least `n - 12 - c` dimensions, so it has at least `n - 11 - c` sites.**  For every irredundant list of sites. -/
theorem Facts.sites_ge (h : Facts G T) {I : Finset (Finset V)} (hI : I ⊆ sites G T) (hR : Irredundant T I) :
    Fintype.card V ≤ rk T (rays I) + 12 + finrank F2 (cycles T) ∧ Fintype.card V ≤ I.card + 11 + finrank F2 (cycles T) := by
  have h1 := h.dim
  have h2 := h.finrank_van hI hR.suff
  have h3 := rk_add_van (T := T) (rays I)
  have h4 := card_gt hR
  omega

/-- If a site of the list has a ray of the sole cycle, the span is everything. -/
theorem Facts.sites_ge_cycle (h : Facts G T) {I : Finset (Finset V)} (hI : I ⊆ sites G T) (hR : Irredundant T I) {b : V → F2} (hb : b ∈ cycles T) {v : V} (hv : v ∈ rays I) (h0 : b v ≠ 0) :
    rk T (rays I) + 12 = Fintype.card V ∧ Fintype.card V ≤ I.card + 11 := by
  have h1 := h.dim
  have h3 := rk_add_van (T := T) (rays I)
  have h4 := card_gt hR
  have z : finrank F2 (van T (rays I)) = 0 := by
    rw [← Submodule.finrank_map_subtype_eq (code T) (van T (rays I))]
    have lt : (van T (rays I)).map (code T).subtype < cycles T := by
      refine lt_of_le_of_ne (by rintro _ ⟨b, hb, rfl⟩; exact h.van_cycles hI hR.suff hb) fun e => ?_
      rw [← e] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      exact h0 (mem_van.1 hb v hv)
    have := Submodule.finrank_lt_finrank_of_lt lt
    have := cycles_le_one h.tri h.flat h.girth h.seven
    omega
  omega

/-- **At least `n - 11 - c - h` extra pairs**, in every irredundant list that consists of extra pairs and of the `h` bases with at least two shared rays. -/
theorem Facts.extra_ge (h : Facts G T) {I : Finset (Finset V)} (hI : I ⊆ extraPairs G T ∪ linked T) (hR : Irredundant T I) :
    Fintype.card V ≤ (I ∩ extraPairs G T).card + (linked T).card + 11 + finrank F2 (cycles T) := by
  have hI' : I ⊆ sites G T := hI.trans (Finset.union_subset Finset.subset_union_right ((Finset.filter_subset _ _).trans Finset.subset_union_left))
  have := (h.sites_ge hI' hR).2
  have c : I.card ≤ (I ∩ extraPairs G T).card + (linked T).card := by
    refine (Finset.card_le_card (t := (I ∩ extraPairs G T) ∪ linked T) fun F hF => ?_).trans (Finset.card_union_le _ _)
    rcases Finset.mem_union.1 (hI hF) with h | h
    exacts [Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hF, h⟩), Finset.mem_union_right _ h]
  omega
end

/-- **The test (1) by counting cycles**: `Δ(J)` is the cycle dimension of `K - X(I - J)` minus that of `K - X(I)`. -/
theorem delta_cycles {T : Finset (Finset V)} {I J : Finset (Finset V)} : Delta T I J + finrank F2 (van T (rays I)) = finrank F2 (van T (rays (I \ J))) := by
  have h1 := rk_add_van (T := T) (rays I)
  have h2 := rk_add_van (T := T) (rays (I \ J))
  have h3 : rk T (rays (I \ J)) ≤ rk T (rays I) := Submodule.finrank_mono (labels_mono (rays_mono Finset.sdiff_subset))
  unfold Delta
  omega

end SelectionCode
