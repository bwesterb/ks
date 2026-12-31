import PentagonCut.Small
import PentagonCut.Vertex
import PentagonCut.TableMain

/-!
# Eleven bases (055, sections 3 to 5)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut

variable {V : Type} {x : V → E} {c : Fin 5 → V} {A B : Set V}

/-- **Forcing a ray to 1 needs ten bases** (or having no colouring at all). -/
theorem forced_one_ten (hx : IsRays x) {F : Finset (Finset V)} (hF : ∀ t ∈ F, IsBase x t) {v : V}
    (h : ∀ s : Set V, NoRightAngle x s → (∀ t ∈ F, ∃ a ∈ t, a ∈ s) → v ∈ s) : 10 ≤ F.card := by
  classical
  obtain ⟨t, ht, hvt⟩ : ∃ t ∈ F, v ∈ t ∨ mult F v = 0 := by
    by_cases h0 : mult F v = 0
    · obtain ⟨t, ht⟩ : F.Nonempty := by
        by_contra hcon
        rw [Finset.not_nonempty_iff_eq_empty] at hcon
        subst hcon
        exact h ∅ (by simp [NoRightAngle]) (by simp)
      exact ⟨t, ht, Or.inr h0⟩
    · obtain ⟨t, ht⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      rw [Finset.mem_filter] at ht
      exact ⟨t, ht.1, Or.inl ht.2⟩
  obtain ⟨m, hm, hvm, -⟩ := SevenApart.third_of (hF t ht) v v
  have hc := card_avoid F m
  have h1 : 1 ≤ mult F m := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hm⟩⟩
  have h2 := mult_le F m
  by_contra hcon
  obtain ⟨s, s1, s2, s3⟩ := one_can hx (F := {t ∈ F | m ∉ t}) (fun t ht => hF t (Finset.mem_filter.1 ht).1) (by omega) (hx.ne_zero m)
  have n1 : NoRightAngle x ({m} ∪ s) := noRight_union (noRight_single m) s1 (by rintro _ rfl; exact s3)
  have n2 : ∀ t ∈ F, ∃ a ∈ t, a ∈ ({m} ∪ s : Set V) := fun t ht => by
    by_cases h : m ∈ t
    · exact ⟨m, h, Or.inl rfl⟩
    · obtain ⟨a, ha, has⟩ := s2 t (Finset.mem_filter.2 ⟨ht, h⟩); exact ⟨a, ha, Or.inr has⟩
  have hv := h _ n1 n2
  rcases hvt with hvt | h0
  · exact n1 m (Or.inl rfl) v hv hvm.symm ((hF t ht).isClique hm hvt hvm.symm).2
  · refine (h (({m} ∪ s) \ {v}) (fun a ha b hb => n1 a ha.1 b hb.1) fun t ht => ?_).2 rfl
    obtain ⟨a, ha, has⟩ := n2 t ht
    refine ⟨a, ha, has, ?_⟩
    rintro rfl
    exact Finset.notMem_empty t (Finset.card_eq_zero.1 h0 ▸ Finset.mem_filter.2 ⟨ht, ha⟩)

section fin
variable [Fintype V]

/-- In a ray-critical family every ray misses at least nine bases. -/
theorem miss_nine (hK : RayCritical x) (v : V) : mult (bases x) v + 9 ≤ (bases x).card := by
  classical
  have hc := card_avoid (bases x) v
  have h2 := mult_le (bases x) v
  by_contra hcon
  obtain ⟨s, s1, s2, s3⟩ := one_can hK.rays (F := {t ∈ bases x | v ∉ t}) (fun t ht => mem_bases.1 (Finset.mem_filter.1 ht).1) (by omega)
    (hK.rays.ne_zero v)
  have n1 : NoRightAngle x ({v} ∪ s) := noRight_union (noRight_single v) s1 (by rintro _ rfl; exact s3)
  obtain ⟨t, ht, hn⟩ := hK.crit.uncol ({v} ∪ s) fun a ha b hb hab => n1 a ha b hb hab.1 hab.2
  have ht' : IsBase x t := SimpleGraph.mem_cliqueFinset_iff.1 ht
  by_cases h : v ∈ t
  · exact hn v h (Or.inl rfl)
  · obtain ⟨a, ha, has⟩ := s2 t (Finset.mem_filter.2 ⟨mem_bases.2 ht', h⟩)
    exact hn a ha (Or.inr has)

theorem in_some_base (hK : RayCritical x) (v : V) : 1 ≤ mult (bases x) v := by
  classical
  obtain ⟨p, q, h1, h2, h3⟩ := hK.crit.in_triangle v
  exact Finset.card_pos.2 ⟨{v, p, q}, Finset.mem_filter.2 ⟨mem_bases.2 (SimpleGraph.is3Clique_iff.2 ⟨v, p, q, h1, h2, h3, rfl⟩), by simp⟩⟩

/-- **055, section 3, for any number of bases**: if one side has two bases, the other side forces two nonconsecutive vertices of the pentagon to 1
and has at least ten bases. -/
theorem IsCut.two_forces (hK : RayCritical x) (h : IsCut x c A B) (hc : IsPentagon x c) (h2 : (side x c A).card = 2) :
    ∃ i U W u w p q, SmallSide x c A i U W u w p q ∧ (∀ S, Row x c (side x c B) S → S = {i, i + 2}) ∧ 10 ≤ (side x c B).card := by
  classical
  obtain ⟨i, U, W, u, w, p, q, hS⟩ := h.small hK hc h2
  have only : ∀ S, Row x c (side x c B) S → S = {i, i + 2} := fun S hSB => by
    by_contra hne
    exact disjoint_rows hK h hc (hS.rows hK.rays hc h (hSB.indep hc) hne) hSB
  refine ⟨i, U, W, u, w, p, q, hS, only, forced_one_ten hK.rays side_base (v := c i) fun s s1 s2 => ?_⟩
  have := only (Finset.univ.filter fun i => c i ∈ s) ⟨s, s1, s2, fun i => by simp⟩
  have hi : i ∈ Finset.univ.filter fun i => c i ∈ s := by rw [this]; simp
  exact (Finset.mem_filter.1 hi).2

omit [Fintype V] in
/-- A base meets the pentagon in at most two vertices, and if in two, in an edge. -/
theorem base_meets (hx : IsRays x) (hc : IsPentagon x c) {t : Finset V} (ht : IsBase x t) (i : Fin 5) (h1 : c i ∈ t) (h2 : c (i + 2) ∈ t) : False := by
  have d : ∀ i : Fin 5, i ≠ i + 2 := by decide
  exact hc.chord hx i (ht.isClique h1 h2 (hc.ne (d i))).2

omit [Fintype V] in
theorem sideCounts (hx : IsRays x) (hc : IsPentagon x c) {F : Finset (Finset V)} (hF : ∀ t ∈ F, IsBase x t) :
    SideCounts F.card (fun i => mult F (c i)) (EdgeIn c F) where
  first := fun i ⟨t, ht, h1, h2⟩ => by classical exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h1⟩⟩
  second := fun i ⟨t, ht, h1, h2⟩ => by classical exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h2⟩⟩
  both := fun i ⟨t, ht, h1, h2⟩ ⟨t', ht', h3, h4⟩ => by
    classical
    refine Finset.one_lt_card.2 ⟨t, Finset.mem_filter.2 ⟨ht, h2⟩, t', Finset.mem_filter.2 ⟨ht', h3⟩, ?_⟩
    rintro rfl
    rw [i11] at h4
    exact base_meets hx hc (hF t ht) i h1 h4
  total := by
    classical
    have e1 : ∑ i, mult F (c i) = ∑ t ∈ F, (Finset.univ.filter fun i => c i ∈ t).card := by
      unfold mult
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have e2 : ∑ t ∈ F, (Finset.univ.filter fun i => c i ∈ t ∧ c (i + 1) ∈ t).card = ∑ i, (F.filter fun t => c i ∈ t ∧ c (i + 1) ∈ t).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have le1 : ∀ t ∈ F, (Finset.univ.filter fun i => c i ∈ t).card ≤ 1 + (Finset.univ.filter fun i => c i ∈ t ∧ c (i + 1) ∈ t).card := by
      intro t ht
      have d : ∀ M : Finset (Fin 5), (∀ i ∈ M, i + 2 ∉ M) → M.card ≤ 1 + (Finset.univ.filter fun i => i ∈ M ∧ i + 1 ∈ M).card := by decide +kernel
      have := d (Finset.univ.filter fun i => c i ∈ t) fun i h1 h2 =>
        base_meets hx hc (hF t ht) i (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
      simpa using this
    have le2 : ∀ i, (F.filter fun t => c i ∈ t ∧ c (i + 1) ∈ t).card ≤ if EdgeIn c F i then 1 else 0 := by
      intro i
      split_ifs with he
      · refine Finset.card_le_one.2 fun s hs t ht => ?_
        rw [Finset.mem_filter] at hs ht
        by_contra hne
        have d : ∀ i : Fin 5, i ≠ i + 1 := by decide
        exact hc.ne (d i) (SevenApart.triangle_share (SevenApart.noSquare hx) (hF s hs.1) (hF t ht.1) hne hs.2.1 hs.2.2 ht.2.1 ht.2.2)
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun t ht h => he ⟨t, ht, h.1, h.2⟩
    have e3 : {i | EdgeIn c F i}.ncard = ∑ i, if EdgeIn c F i then 1 else 0 := by
      rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
      congr 1; ext i; simp
    rw [e1, e3]
    calc _ ≤ ∑ t ∈ F, (1 + (Finset.univ.filter fun i => c i ∈ t ∧ c (i + 1) ∈ t).card) := Finset.sum_le_sum le1
      _ = F.card + ∑ i, (F.filter fun t => c i ∈ t ∧ c (i + 1) ∈ t).card := by rw [Finset.sum_add_distrib, e2]; simp
      _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum fun i _ => le2 i) _

end fin

/-- **055, section 5.**  `U` a set of rays that contains the pentagon, `F` all its bases, at most six: some singleton row extends. -/
theorem six_single_on (h6 : SixBases) (hS : SixSingleton) (hx : IsRays x) (hc : IsPentagon x c) {F : Finset (Finset V)} (U : Set V)
    (hF : ∀ t, t ∈ F ↔ IsBase x t ∧ ∀ a ∈ t, a ∈ U) (hcard : F.card ≤ 6) : ∃ i, Single x c F i := by
  classical
  have hB : ∀ t ∈ F, IsBase x t := fun t ht => ((hF t).1 ht).1
  have hR := sideRules h6 hx hc hB
  by_cases h0 : ∃ i, mult F (c i) = 0
  · obtain ⟨i, hi⟩ := h0
    rcases hR.some_row i (by omega) with h | h | h
    · exact ⟨i, h⟩
    · exact ⟨i + 2, hR.drop_left i h hi⟩
    · exact ⟨i + 3, hR.drop_right (i + 3) h (by rw [i32]; exact hi)⟩
  push Not at h0
  let K : Finset V := F.biUnion id
  have mK : ∀ v, v ∈ K ↔ ∃ t ∈ F, v ∈ t := fun v => by simp [K]
  have cK : ∀ i, c i ∈ K := fun i => by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (h0 i))
    rw [Finset.mem_filter] at ht
    exact (mK _).2 ⟨t, ht.1, ht.2⟩
  have KU : ∀ v ∈ K, v ∈ U := fun v hv => by
    obtain ⟨t, ht, h⟩ := (mK v).1 hv; exact ((hF t).1 ht).2 v h
  let ι : {v // v ∈ K} ↪ V := Function.Embedding.subtype _
  let G : SimpleGraph {v // v ∈ K} := (orthGraph x).comap ι
  have up : ∀ t : Finset {v // v ∈ K}, G.IsNClique 3 t → t.map ι ∈ F := fun t ht => by
    refine (hF _).2 ⟨?_, fun a ha => ?_⟩
    · obtain ⟨p, q, r, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      exact SimpleGraph.is3Clique_iff.2 ⟨ι p, ι q, ι r, h1, h2, h3, by simp [Finset.map_insert]⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
      exact KU _ b.2
  have down : ∀ t ∈ F, ∃ s : Finset {v // v ∈ K}, G.IsNClique 3 s ∧ s.map ι = t := fun t ht => by
    obtain ⟨p, q, r, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 (hB t ht)
    refine ⟨{⟨p, (mK p).2 ⟨_, ht, by simp⟩⟩, ⟨q, (mK q).2 ⟨_, ht, by simp⟩⟩, ⟨r, (mK r).2 ⟨_, ht, by simp⟩⟩},
      SimpleGraph.is3Clique_iff.2 ⟨⟨p, (mK p).2 ⟨_, ht, by simp⟩⟩, ⟨q, (mK q).2 ⟨_, ht, by simp⟩⟩, ⟨r, (mK r).2 ⟨_, ht, by simp⟩⟩, h1, h2, h3, rfl⟩,
      by simp [Finset.map_insert, ι]⟩
  obtain ⟨i, s, s1, s2, s3⟩ := hS {v // v ∈ K} G (fun i => ⟨c i, cK i⟩)
    (fun a b d e h1 h2 h3 h4 h5 h6 => SevenApart.noSquare hx a b d e (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h)) h3 h4 h5 h6)
    (fun i j h => hc.inj (congrArg Subtype.val h))
    (fun i => by
      have d : ∀ i : Fin 5, i ≠ i + 1 := by decide
      exact ⟨hc.ne (d i), hc.orth i⟩)
    (fun v => by
      obtain ⟨t, ht, hv⟩ := (mK v).1 v.2
      obtain ⟨s, h1, h2⟩ := down t ht
      refine ⟨s, h1, ?_⟩
      rw [← h2] at hv
      obtain ⟨w, hw, e⟩ := Finset.mem_map.1 hv
      rwa [Subtype.ext e] at hw)
    (by
      have : {t | G.IsNClique 3 t}.ncard ≤ (F : Set (Finset V)).ncard :=
        Set.ncard_le_ncard_of_injOn (fun t => t.map ι) (fun t ht => up t ht) (fun s _ t _ h => Finset.map_injective ι h) (Finset.finite_toSet F)
      rw [Set.ncard_coe_finset] at this
      omega)
  refine ⟨i, ι '' s, ?_, fun t ht => ?_, fun j => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne h
    exact s1 a ha b hb ⟨hne, h⟩
  · obtain ⟨r, h1, rfl⟩ := down t ht
    obtain ⟨a, ha, has⟩ := s2 r h1
    exact ⟨ι a, Finset.mem_map_of_mem _ ha, a, has, rfl⟩
  · rw [Finset.mem_singleton, ← s3 j]
    constructor
    · rintro ⟨a, ha, e⟩
      have : a = ⟨c j, cK j⟩ := Subtype.ext e
      rwa [this] at ha
    · exact fun h => ⟨_, h, rfl⟩

/-- **Theorem (055, second further result).**  In any set of rays with at most six bases, every pentagon has a colouring that selects exactly one of
its vertices.  (`F` is the list of all bases; there may be infinitely many rays.) -/
theorem six_single (h6 : SixBases) (hS : SixSingleton) (hx : IsRays x) (hc : IsPentagon x c) {F : Finset (Finset V)}
    (hF : ∀ t, t ∈ F ↔ IsBase x t) (hcard : F.card ≤ 6) : ∃ i, Single x c F i :=
  six_single_on h6 hS hx hc Set.univ (fun t => by rw [hF]; simp) hcard

variable [Fintype V]

/-- **Theorem of 055.**  Exactly eleven bases: deleting the five vertices of any pentagon leaves a connected graph. -/
theorem eleven (h6 : SixBases) (hS : SixSingleton) (hK : RayCritical x) (h11 : (bases x).card = 11) (hc : IsPentagon x c) :
    (rest x c).Connected := by
  by_contra hcon
  obtain ⟨A₀, B₀, h₀⟩ := exists_cut hK hc hcon
  have hx := hK.rays
  -- `A` is the side with fewer bases
  obtain ⟨A, B, h, hle⟩ : ∃ A B, IsCut x c A B ∧ (side x c A).card ≤ (side x c B).card := by
    rcases le_total (side x c A₀).card (side x c B₀).card with h | h
    · exact ⟨_, _, h₀, h⟩
    · exact ⟨_, _, h₀.symm, h⟩
  have sum := h.count_bases hx hc
  rw [h11] at sum
  have two := h.two_le hK hc
  have three : 3 ≤ (side x c A).card := by
    by_contra hlt
    obtain ⟨-, -, -, -, -, -, -, -, -, h10⟩ := h.two_forces hK hc (by omega)
    omega
  have dR : ∀ S, ¬(Row x c (side x c A) S ∧ Row x c (side x c B) S) := fun S h' => disjoint_rows hK h hc h'.1 h'.2
  have key : ∀ A B : Set V, IsCut x c A B → (side x c A).card ≤ 6 ∧ (∀ i, Pair x c (side x c A) i ∧ ¬Single x c (side x c A) i ∧
      1 ≤ mult (side x c A) (c i)) → False := fun A B _ ⟨h1, h2⟩ => by
    obtain ⟨i, hi⟩ := six_single_on h6 hS hx hc (F := side x c A) {v | v ∈ A ∨ ∃ i, v = c i} (fun t => mem_side) h1
    exact (h2 i).2.1 hi
  rcases typeTable (lap x c) _ _ _ _ _ _ _ _ _ _ (lap_pos hx hc) (lap_lt_one hx hc) (lap_rel hx hc) three (by omega) sum
    (sideRules h6 hx hc side_base) (sideRules h6 hx hc side_base) (sideCounts hx hc side_base) (sideCounts hx hc side_base)
    (fun i ⟨⟨t, ht, h1, h2⟩, ⟨t', ht', h3, h4⟩⟩ => by
      have d : ∀ i : Fin 5, i ≠ i + 1 := by decide
      by_cases e : t = t'
      · subst e
        rcases h.side_or hx hc (side_base t ht) with h' | h'
        · exact h'.2 ht'
        · exact h'.2 ht
      · exact hc.ne (d i) (SevenApart.triangle_share (SevenApart.noSquare hx) (side_base t ht) (side_base t' ht') e h1 h2 h3 h4))
    (fun i => by
      have h1 := h.count_mult hx hc (c i)
      have h2 := in_some_base hK (c i)
      have h3 := miss_nine hK (c i)
      constructor <;> omega)
    (fun i => dR _) (fun i => dR _) with h' | h'
  · exact key A B h h'
  · exact key B A h.symm h'

end PentagonCut
