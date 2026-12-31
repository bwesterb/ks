import ForcedCosts.Ten

/-! # 056bk section 4: trees of mutual pairs, and predecessor sets

`x` is a finite set of rays, `F = bases x` the list of all bases, `T` their number, `n` the number of rays. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows Classical
open ClosedNeighbourhood (OneDegree degIn mem_basesIn basesIn)

namespace ForcedCosts

/-! ### At least four rays outside the endpoints -/

section list
variable {V : Type} {x : V → E} {F D : Finset (Finset V)} {A B C L t s : Finset V} {a b p q u v w y z : V}

/-- Two bases with two common rays are equal. -/
theorem eq_of_two (hx : Cutting.IsRays x) (ht : IsBase x t) (hs : IsBase x s) (hpq : p ≠ q) (h1 : p ∈ t) (h2 : q ∈ t) (h3 : p ∈ s) (h4 : q ∈ s) : t = s := by
  refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by rw [ht.card_eq, hs.card_eq])
  by_cases e1 : p = w
  · exact e1 ▸ h3
  by_cases e2 : q = w
  · exact e2 ▸ h4
  exact third_in hx hs h3 h4 hpq (adj_in ht h1 hw e1) (adj_in ht h2 hw e2)

/-- **A tree of mutual pairs has at least four different rays that are not endpoints** (the text: for `d ≥ 3`; for `d = 2` there are exactly four). -/
theorem four_free (h : Listed x F) (hs : SourceCritical x F) (hD : MutualTree x F D) : 4 ≤ (free x F D).ncard := by
  by_contra hlt
  have hfin : (free x F D).Finite := (cover_finite (F := D)).subset fun u hu => hu.1
  set U := hfin.toFinset with hUdef
  have mU : ∀ z, z ∈ U ↔ z ∈ free x F D := fun z => hfin.mem_toFinset
  have cU : U.card ≤ 3 := by rw [← Set.ncard_coe_finset U, hfin.coe_toFinset]; omega
  obtain ⟨L, hL, e, h1, p, h3, he, hh, hp⟩ := exists_leaf h hs hD
  obtain ⟨eh, ep, hhp, hm⟩ := h3
  have bs : ∀ C ∈ D, IsBase x C := fun C hC => h.base C (hD.sub hC)
  have eL : e ∈ L := (hm e).2 (by simp)
  have hL1 : h1 ∈ L := (hm h1).2 (by simp)
  have pL : p ∈ L := (hm p).2 (by simp)
  obtain ⟨B, hB, b, s, s'⟩ := endpoint_source (hD.sub hL) eL he
  have hLB := linked_disjoint h s s'
  have hBL : B ≠ L := fun k => s.out (k ▸ s'.mem)
  -- all free rays are among `h1`, `p`, `q`
  obtain ⟨q, hq⟩ : ∃ q, ∀ z ∈ U, z = h1 ∨ z = p ∨ z = q := by
    have hc : ((U.erase h1).erase p).card ≤ 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hhp.symm, (mU p).2 hp⟩), Finset.card_erase_of_mem ((mU h1).2 hh)]; omega
    have : Nonempty V := ⟨p⟩
    rcases Finset.card_le_one_iff_subset_singleton (α := V) |>.1 hc with ⟨q, k⟩
    refine ⟨q, fun z hz => ?_⟩
    by_cases k1 : z = h1
    · exact Or.inl k1
    by_cases k2 : z = p
    · exact Or.inr (Or.inl k2)
    exact Or.inr (Or.inr (Finset.mem_singleton.1 (k (by simp [k1, k2, hz]))))
  have hb : b ∉ U := fun k => ((mU b).1 k).2 ⟨B, hB, L, hL, e, s', s⟩
  have heU : e ∉ U := fun k => ((mU e).1 k).2 he
  -- no other base contains both `h1` and `p`
  have both : ∀ C ∈ D, C ≠ L → h1 ∈ C → p ∈ C → False := fun C hC hne k1 k2 => hne (eq_of_two h.rays (bs C hC) (bs L hL) hhp k1 k2 hL1 pL)
  have eq_q : ∀ z ∈ U, z ∉ L → z = q := fun z hz hzL => by
    rcases hq z hz with rfl | rfl | rfl
    exacts [absurd hL1 hzL, absurd pL hzL, rfl]
  -- a base with two free rays contains `q` and one of `h1`, `p`; then `q ∉ B`
  have two : ∀ C ∈ D, C ≠ L → 2 ≤ (C ∩ U).card → (C ∩ U).card = 2 ∧ q ∈ C ∧ q ∈ U ∧ q ∉ L ∧ ∃ g ∈ L, g ∈ U ∧ g ∈ C := by
    intro C hC hne h2
    have hqL : ∃ z ∈ C ∩ U, z ∉ L := by
      by_contra k
      push Not at k
      obtain ⟨z, hz, z', hz', hzz⟩ := Finset.one_lt_card.1 h2
      exact hne (eq_of_two h.rays (bs C hC) (bs L hL) hzz (Finset.mem_inter.1 hz).1 (Finset.mem_inter.1 hz').1 (k z hz) (k z' hz'))
    obtain ⟨z, hz, hzL⟩ := hqL
    obtain rfl := eq_q z (Finset.mem_inter.1 hz).2 hzL
    obtain ⟨g, hg, hgz⟩ := Finset.exists_mem_ne h2 z
    have hgL : g ∈ L := by
      by_contra k; exact hgz (eq_q g (Finset.mem_inter.1 hg).2 k)
    refine ⟨le_antisymm ?_ h2, (Finset.mem_inter.1 hz).1, (Finset.mem_inter.1 hz).2, hzL, g, hgL, (Finset.mem_inter.1 hg).2, (Finset.mem_inter.1 hg).1⟩
    have hsub : C ∩ U ⊆ {z, g} := fun r hr => by
      rw [Finset.mem_inter] at hr
      by_cases k : r ∈ L
      · by_cases k' : r = g
        · simp [k']
        · exact (hne (eq_of_two h.rays (bs C hC) (bs L hL) k' hr.1 (Finset.mem_inter.1 hg).1 k hgL)).elim
      · simp [eq_q r hr.2 k]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have notB : ∀ C ∈ D, C ≠ L → 2 ≤ (C ∩ U).card → B ∩ U = ∅ := by
    intro C hC hne h2
    obtain ⟨-, k1, k2, k3, g, k4, k5, k6⟩ := two C hC hne h2
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rw [Finset.mem_inter] at hr
    obtain rfl := eq_q r hr.2 (Finset.disjoint_right.1 hLB hr.1)
    have n1 : e ≠ r := fun k => heU (k ▸ k2)
    have n2 : b ≠ g := fun k => hb (k ▸ k5)
    have n3 : r ≠ g := by rintro rfl; exact k3 k4
    exact ns h.rays e b r g n1 n2 s.adj (adj_in (bs B hB) s'.mem hr.1 fun k => hb (k ▸ k2)) (adj_in (bs C hC) k1 k6 n3)
      (adj_in (bs L hL) k4 eL fun k => heU (k ▸ k5))
  have uniq : ∀ C ∈ D, C ≠ L → 2 ≤ (C ∩ U).card → ∀ C' ∈ D, C' ≠ L → 2 ≤ (C' ∩ U).card → C = C' := by
    intro C hC hne h2 C' hC' hne' h2'
    obtain ⟨-, k1, k2, k3, g, k4, k5, k6⟩ := two C hC hne h2
    obtain ⟨-, l1, -, -, g', l4, l5, l6⟩ := two C' hC' hne' h2'
    by_cases k : g = g'
    · subst k; exact eq_of_two h.rays (bs C hC) (bs C' hC') (show q ≠ g by rintro rfl; exact k3 k4) k1 k6 l1 l6
    · have n1 : g ≠ q := fun k => k3 (k ▸ k4)
      have n2 : g' ≠ q := fun k => k3 (k ▸ l4)
      exact (k3 (third_in h.rays (bs L hL) k4 l4 k (adj_in (bs C hC) k6 k1 n1) (adj_in (bs C' hC') l6 l1 n2))).elim
  -- incidences: `d + 2`
  have inc : ∑ C ∈ D, (C ∩ U).card = D.card + 2 := by
    have hEf : {u | Endpoint x F D u}.Finite := (cover_finite (F := D)).subset (by rintro u ⟨A, hA, _, _, _, s, _⟩; exact ⟨A, hA, s.mem⟩)
    have cE := card_endpoints h hs hD
    rw [Set.ncard_eq_toFinset_card _ hEf] at cE
    have k1 := sum_mult (F := D) hEf.toFinset
    rw [Finset.sum_congr rfl fun z hz => ?_, Finset.sum_const, smul_eq_mul, mul_one] at k1
    · have k2 : ∑ C ∈ D, ((C ∩ U).card + (C ∩ hEf.toFinset).card) = ∑ C ∈ D, 3 := Finset.sum_congr rfl fun C hC => by
        rw [← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left, Finset.inter_eq_left.2, (bs C hC).card_eq]
        · intro z hz
          rw [Finset.mem_union, mU, Set.Finite.mem_toFinset]
          by_cases k : Endpoint x F D z
          · exact Or.inr k
          · exact Or.inl ⟨⟨C, hC, hz⟩, k⟩
        · rw [Finset.disjoint_left]; intro z hz hz'
          rw [Finset.mem_inter] at hz hz'
          exact ((mU z).1 hz.2).2 (hEf.mem_toFinset.1 hz'.2)
      rw [Finset.sum_add_distrib, ← k1, Finset.sum_const, smul_eq_mul] at k2
      omega
    · obtain ⟨A, hA, _, _, _, s, _⟩ := hEf.mem_toFinset.1 hz
      exact mult_one_le hA s.mem fun t ht k => s.only t (hD.sub ht) k
  rw [← Finset.add_sum_erase _ _ hL] at inc
  have cL : (L ∩ U).card ≤ 2 := by
    have : L ∩ U ⊆ L.erase e := fun z hz => by
      rw [Finset.mem_inter] at hz; exact Finset.mem_erase.2 ⟨fun k => heU (k ▸ hz.2), hz.1⟩
    refine (Finset.card_le_card this).trans ?_
    rw [Finset.card_erase_of_mem eL, (bs L hL).card_eq]
  have cD := Finset.card_erase_of_mem hL
  have dpos := hD.two
  by_cases ex : ∃ C ∈ D.erase L, 2 ≤ (C ∩ U).card
  · obtain ⟨C, hC, h2⟩ := ex
    have hC' := Finset.mem_erase.1 hC
    have eB := notB C hC'.2 hC'.1 h2
    have hBC : B ≠ C := by rintro rfl; rw [eB] at h2; simp at h2
    have hBm : B ∈ (D.erase L).erase C := Finset.mem_erase.2 ⟨hBC, Finset.mem_erase.2 ⟨hBL, hB⟩⟩
    rw [← Finset.add_sum_erase _ _ hC, ← Finset.add_sum_erase _ _ hBm, eB, (two C hC'.2 hC'.1 h2).1, Finset.card_empty] at inc
    have k : ∑ C' ∈ ((D.erase L).erase C).erase B, (C' ∩ U).card ≤ ∑ C' ∈ ((D.erase L).erase C).erase B, 1 := Finset.sum_le_sum fun C' h' => by
      simp only [Finset.mem_erase] at h'
      by_contra k
      exact h'.2.1 (uniq C hC'.2 hC'.1 h2 C' h'.2.2.2 h'.2.2.1 (by omega)).symm
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hBm, Finset.card_erase_of_mem hC, cD] at k
    have : 0 < ((D.erase L).erase C).card := Finset.card_pos.2 ⟨B, hBm⟩
    rw [Finset.card_erase_of_mem hC, cD] at this
    omega
  · push Not at ex
    have k : ∑ C' ∈ D.erase L, (C' ∩ U).card ≤ ∑ C' ∈ D.erase L, 1 := Finset.sum_le_sum fun C' h' => by have := ex C' h'; omega
    rw [Finset.sum_const, smul_eq_mul, mul_one, cD] at k
    omega

end list

/-! ### All bases of a finite set of rays -/

variable {V : Type} [Fintype V] {x : V → E} {D P : Finset (Finset V)} {A B C : Finset V} {a b c u v w y z : V} {S : Set V}

theorem geo_of (hx : Cutting.IsRays x) (h : basesIn x (cover (bases x \ P)) = bases x \ P) : Geometric x (bases x \ P) :=
  ⟨hx, fun t ht => Cutting.mem_bases.1 (Finset.mem_sdiff.1 ht).1, fun t ht hc => by rw [← h, mem_basesIn]; exact ⟨ht, hc⟩⟩

/-- **`|P(y)| = T - 10`: at least 24 residual rays** (056bh has 23). -/
theorem pred_24 (h10 : TenRays) (h : IsKS x)
    (he : (pred x (bases x) {y}).card + 10 = (bases x).card) : 24 ≤ (cover (bases x \ pred x (bases x) {y})).ncard := by
  have hL := listed_of h
  exact h10 V x _ _ (geo_of hL.rays pred_basesIn) (by have := card_rest (pred_sub (x := x) (F := bases x) (S := {y})); omega) fun c hc =>
    pred_forces hL hc

/-- **`|P(y, z)| = T - 9` for two targets: at least 22 residual rays** (056bj, introduction; 056bh has 20). -/
theorem pair_22 (hj : NineBases) (h : IsKS x) (he : (pred x (bases x) {y, z}).card + 9 = (bases x).card) :
    22 ≤ (cover (bases x \ pred x (bases x) {y, z})).ncard := by
  have hL := listed_of h
  by_contra hlt
  obtain ⟨c, hc, h0⟩ := small_free (geo_of hL.rays (pred_basesIn (S := {y, z}))) (hj.upTo _) (by have := card_rest (pred_sub (x := x) (F := bases x) (S := {y, z})); omega)
    (by omega) (Z := {y, z}) Finset.card_le_two le_rfl
  obtain ⟨s, hs, k⟩ := union_forbids hL hc
  exact h0 s (by simpa using hs) k

/-- Rays of the deleted bases that are in no other base are lost. -/
theorem lost (Z : Finset V) (hZ : ∀ z ∈ Z, z ∉ cover (bases x \ P)) : (cover (bases x \ P)).ncard + Z.card ≤ Fintype.card V := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_union_eq (Set.disjoint_right.2 hZ) cover_finite (Finset.finite_toSet _), ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

/-- **A tree of `d = T - 9` bases: at least 22 residual rays** (056bh: 20; 056bi: 21). -/
theorem tree_22 (h4 : NineBasesUpTo 4) (h5 : CoplanarFive) (h19 : OneDegree 19) (h : OneCut.RayCritical x) (hD : MutualTree x (bases x) D)
    (he : D.card + 9 = (bases x).card) : 22 ≤ (cover (bases x \ D)).ncard := by
  have hL := listed_of h.ks
  have hs := sourceCritical_of h
  obtain ⟨A, hA, e, u, v, h3, -, hu, hv⟩ := exists_leaf hL hs hD
  have hAb := hL.base A (hD.sub hA)
  have mu := (h3.2.2.2 u).2 (by simp)
  have mv := (h3.2.2.2 v).2 (by simp)
  have hG : Geometric x (bases x \ D) := geo_of hL.rays (by
    have := basesIn_rest (x := x) (P := D) (A := ∅) fun B hB => by
      obtain ⟨a, ha, k⟩ := hD.has_endpoint hB
      obtain ⟨_, _, b, s, _⟩ := endpoint_source (hD.sub hB) ha k
      exact ⟨a, ha, by simp, s.only⟩
    rwa [Set.union_empty] at this)
  refine nine_perp h4 h5 h19 hG (by have := card_rest hD.sub; omega) (adj_in hAb mu mv h3.2.2.1) ?_ (fun c hc => free_never hL hD hu hc)
    fun c hc => free_never hL hD hv hc
  rintro a ⟨t, ht, hat⟩ ⟨k1, k2⟩
  rw [Finset.mem_sdiff] at ht
  exact Finset.disjoint_left.1 (tree_apart hL hD he hA ht.1 ht.2) (third_in hL.rays hAb mu mv h3.2.2.1 k1.symm k2.symm) hat

theorem tree_lost (h : OneCut.RayCritical x) (hD : MutualTree x (bases x) D) (he : D.card + 9 = (bases x).card) :
    ∀ z ∈ D.biUnion id, z ∉ cover (bases x \ D) := by
  rintro z hz ⟨t, ht, k⟩
  obtain ⟨A, hA, hzA⟩ := Finset.mem_biUnion.1 hz
  rw [Finset.mem_sdiff] at ht
  exact Finset.disjoint_left.1 (tree_apart (listed_of h.ks) hD he hA ht.1 ht.2) hzA k

/-- **`n ≥ 24 + 2 d` for a tree of `d = T - 9` bases**, more exactly `n ≥ 22 +` the number of rays of the tree. -/
theorem tree_rays_all (h4 : NineBasesUpTo 4) (h5 : CoplanarFive) (h19 : OneDegree 19) (h : OneCut.RayCritical x) (hD : MutualTree x (bases x) D)
    (he : D.card + 9 = (bases x).card) : 22 + (D.biUnion id).card ≤ Fintype.card V ∧ 24 + 2 * D.card ≤ Fintype.card V := by
  have hL := listed_of h.ks
  have hs := sourceCritical_of h
  have k1 := tree_22 h4 h5 h19 h hD he
  have k2 := lost (x := x) (P := D) (D.biUnion id) (tree_lost h hD he)
  have k3 := card_free hL hs hD
  have k4 := four_free hL hs hD
  omega

/-- Two links at one base make a tree of three bases. -/
theorem tree_of_two (h1 : (mutualGraph x (bases x)).Adj A B) (h2 : (mutualGraph x (bases x)).Adj A C) (hBC : B ≠ C) :
    MutualTree x (bases x) {A, B, C} ∧ ({A, B, C} : Finset (Finset V)).card = 3 := by
  have c3 := Finset.card_eq_three.2 ⟨A, B, C, h1.ne, h2.ne, hBC, rfl⟩
  refine ⟨⟨?_, by omega, ?_⟩, c3⟩
  · obtain ⟨_, _, s1, s2⟩ := h1
    obtain ⟨_, _, -, s3⟩ := h2
    simp [Finset.insert_subset_iff, s1.base, s2.base, s3.base]
  · have mA : A ∈ (({A, B, C} : Finset (Finset V)) : Set (Finset V)) := by simp
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨A, mA⟩, ?_⟩
    rintro ⟨X, hX⟩
    have hX' := hX
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hX'
    rcases hX' with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (show ((mutualGraph x (bases x)).induce _).Adj ⟨A, mA⟩ ⟨X, hX⟩ from h1)
    · exact SimpleGraph.Adj.reachable (show ((mutualGraph x (bases x)).induce _).Adj ⟨A, mA⟩ ⟨X, hX⟩ from h2)

end ForcedCosts
