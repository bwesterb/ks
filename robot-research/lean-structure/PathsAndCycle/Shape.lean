import PathsAndCycle.Statement
import PathsAndCycle.Degree

/-!
# Recovering the shape (094c §2), for any graph
-/

open Classical Finset
namespace PathsAndCycle
open LooseFull

variable {W : Type} [Fintype W] {Γ : SimpleGraph W} {g : W → W}

theorem only (h : Pendant Γ g) {v w : W} (hv : Γ.degree v = 3) (hw : Γ.Adj w (g v)) : w = v := by
  have h1 := (h v hv).2
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
  exact card_le_one.1 h1.le _ ((SimpleGraph.mem_neighborFinset _ _ _).2 hw.symm) _
    ((SimpleGraph.mem_neighborFinset _ _ _).2 (h v hv).1.symm)

theorem inj (h : Pendant Γ g) {v w : W} (hv : Γ.degree v = 3) (hw : Γ.degree w = 3) (e : g v = g w) : v = w :=
  only h hw (e ▸ (h v hv).1)

theorem full_mem (h : Pendant Γ g) {v : W} (hv : Γ.degree v = 3) : v ∈ Rest Γ g := by
  rintro ⟨u, hu, e⟩
  have := (h u hu).2; rw [e] at this; omega

/-- Only the full vertices lose an edge. -/
theorem rest_degree (h : Pendant Γ g) (v : Rest Γ g) :
    (rest Γ g).degree v + (if Γ.degree v = 3 then 1 else 0) = Γ.degree v := by
  have e1 : (rest Γ g).degree v = ((Γ.neighborFinset v).filter fun w => w ∈ Rest Γ g).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun w _ => w.1) (fun w hw => ?_) (fun _ _ _ _ => Subtype.ext) fun w hw => ?_
    · rw [SimpleGraph.mem_neighborFinset] at hw
      exact mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hw, w.2⟩
    · rw [mem_filter, SimpleGraph.mem_neighborFinset] at hw
      exact ⟨⟨w, hw.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 hw.1, rfl⟩
  have e2 := card_filter_add_card_filter_not (s := Γ.neighborFinset v) fun w => w ∈ Rest Γ g
  rw [SimpleGraph.card_neighborFinset_eq_degree] at e2
  rw [e1]
  have e3 : ((Γ.neighborFinset v).filter fun w => ¬w ∈ Rest Γ g).card = if Γ.degree v = 3 then 1 else 0 := by
    split_ifs with hv
    · rw [card_eq_one]
      refine ⟨g v, ?_⟩
      ext w
      simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_singleton, Rest, Set.mem_ofPred_eq, not_not]
      constructor
      · rintro ⟨a, u, hu, rfl⟩; rw [only h hu a]
      · rintro rfl; exact ⟨(h v hv).1, v, hv, rfl⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw hn
      simp only [Rest, Set.mem_ofPred_eq, not_not] at hn
      obtain ⟨u, hu, rfl⟩ := hn
      exact hv (only h hu ((SimpleGraph.mem_neighborFinset _ _ _).1 hw) ▸ hu)
  omega

/-- The edges at full vertices are different: at most three of them. -/
theorem full_le (hs : ∑ v, Γ.degree v = 20) (hI : ∀ v w, Γ.degree v = 3 → Γ.degree w = 3 → ¬Γ.Adj v w) :
    (univ.filter fun v => Γ.degree v = 3).card ≤ 3 := by
  have e1 := sum_filter_add_sum_filter_not univ (fun v => Γ.degree v = 3) fun v => Γ.degree v
  rw [hs, sum_congr rfl fun v hv => (mem_filter.1 hv).2, sum_const, smul_eq_mul] at e1
  have e2 : (univ.filter fun v => Γ.degree v = 3).card * 3 ≤
      ∑ v ∈ univ.filter (fun v => ¬Γ.degree v = 3), Γ.degree v := by
    have a : ∀ v ∈ univ.filter (fun v => Γ.degree v = 3),
        3 = ((univ.filter fun w => ¬Γ.degree w = 3).filter fun w => Γ.Adj v w).card := by
      intro v hv
      rw [← (mem_filter.1 hv).2, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext w
      simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
      have hv3 := (mem_filter.1 hv).2
      rw [SimpleGraph.card_neighborFinset_eq_degree, hv3]
      exact ⟨fun h => ⟨fun hw => hI v w hv3 hw h, h⟩, fun h => h.2⟩
    rw [← smul_eq_mul, ← sum_const, sum_congr rfl a]
    simp only [card_filter _ (univ.filter fun w => ¬Γ.degree w = 3)]
    rw [sum_comm]
    refine sum_le_sum fun w _ => ?_
    rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_le_card fun v hv => (SimpleGraph.mem_neighborFinset _ _ _).2 (mem_filter.1 hv).2.symm
  omega

theorem part_degree {U : Type} [Fintype U] {Δ : SimpleGraph U} (c : Δ.ConnectedComponent) (v : c) :
    c.toSimpleGraph.degree v = Δ.degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun w _ => w.1) (fun w hw => ?_) (fun _ _ _ _ => Subtype.ext) fun w hw => ?_
  · rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
  · rw [SimpleGraph.mem_neighborFinset] at hw
    exact ⟨⟨w, c.mem_supp_of_adj_mem_supp v.2 hw⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 hw, rfl⟩

theorem sum_parts {U : Type} [Fintype U] {Δ : SimpleGraph U} (f : U → ℕ) :
    ∑ v, f v = ∑ c : Δ.ConnectedComponent, ∑ v : c, f v.1 := by
  rw [← sum_fiberwise univ Δ.connectedComponentMk f]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_subtype (univ.filter fun v => Δ.connectedComponentMk v = c)]
  intro v; simp only [mem_filter, mem_univ, true_and]; rfl

/-- The components of a graph with degrees at most two, no triangle, no square, at most two isolated
vertices, and three vertices more than edges, at most thirteen vertices. -/
theorem parts {U : Type} [Fintype U] {Δ : SimpleGraph U} (d2 : ∀ v, Δ.degree v ≤ 2)
    (hT : ∀ a b c, Δ.Adj a b → Δ.Adj b c → Δ.Adj a c → False)
    (hC : ∀ u v a b, u ≠ v → a ≠ b → Δ.Adj u a → Δ.Adj u b → Δ.Adj v a → Δ.Adj v b → False)
    (hl : numLoose Δ ≤ 2) (h13 : Fintype.card U ≤ 13) (hs : ∑ v, Δ.degree v + 6 = 2 * Fintype.card U) :
    Nat.card {c : Δ.ConnectedComponent // IsPathPart c} = 3 ∧
    (∀ c : Δ.ConnectedComponent, ¬IsPathPart c →
      ∃ k, 5 ≤ k ∧ k ≤ 9 ∧ Nonempty (c.toSimpleGraph ≃g SimpleGraph.cycleGraph k)) ∧
    (∀ c c' : Δ.ConnectedComponent, ¬IsPathPart c → ¬IsPathPart c' → c = c') ∧
    Nat.card {c : Δ.ConnectedComponent // Nat.card c.supp = 1} ≤ 2 := by
  let n : Δ.ConnectedComponent → ℕ := fun c => Fintype.card c
  let p : Δ.ConnectedComponent → ℕ := fun c => if IsPathPart c then 1 else 0
  have n1 : ∀ c, 1 ≤ n c := fun c => Fintype.card_pos_iff.2 c.nonempty_supp.to_subtype
  have cyc : ∀ c : Δ.ConnectedComponent, ¬IsPathPart c →
      ∃ m, Nonempty (c.toSimpleGraph ≃g SimpleGraph.cycleGraph (m + 3)) := fun c hc =>
    (path_or_cycle c.connected_toSimpleGraph fun v => by rw [part_degree]; exact d2 v.1).resolve_left hc
  have five : ∀ c, ¬IsPathPart c → ∃ m, 5 ≤ m + 3 ∧ n c = m + 3 ∧
      Nonempty (c.toSimpleGraph ≃g SimpleGraph.cycleGraph (m + 3)) := by
    intro c hc
    obtain ⟨m, ⟨e⟩⟩ := cyc c hc
    refine ⟨m, ?_, (sum_cycle e).2, ⟨e⟩⟩
    by_contra hm
    have ad : ∀ i j, (SimpleGraph.cycleGraph (m + 3)).Adj i j → Δ.Adj (e.symm i).1 (e.symm j).1 :=
      fun i j hij => e.symm.map_adj_iff.2 hij
    have ne : ∀ i j, i ≠ j → (e.symm i).1 ≠ (e.symm j).1 := fun i j hij q =>
      hij (e.symm.injective (Subtype.ext q))
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · exact hT _ _ _ (ad 0 1 (by decide)) (ad 1 2 (by decide)) (ad 0 2 (by decide))
    · exact hC _ _ _ _ (ne 0 2 (by decide)) (ne 1 3 (by decide)) (ad 0 1 (by decide)) (ad 0 3 (by decide))
        (ad 2 1 (by decide)) (ad 2 3 (by decide))
  have sc : ∀ c : Δ.ConnectedComponent, ∑ v : c, Δ.degree v.1 + 2 * p c = 2 * n c := by
    intro c
    have e0 : ∑ v : c, Δ.degree v.1 = ∑ v : c, c.toSimpleGraph.degree v :=
      sum_congr rfl fun v _ => (part_degree c v).symm
    rw [e0]
    by_cases hc : IsPathPart c
    · obtain ⟨m, ⟨e⟩⟩ := hc
      have := (sum_path e).1
      simp only [p, if_pos (show IsPathPart c from ⟨m, ⟨e⟩⟩)]; exact this
    · obtain ⟨m, ⟨e⟩⟩ := cyc c hc
      have := (sum_cycle e).1
      simp only [p, if_neg hc]; exact this
  have tn : ∑ c, n c = Fintype.card U := by
    have := sum_parts (Δ := Δ) fun _ => 1
    simp only [sum_const, smul_eq_mul, mul_one, card_univ] at this
    exact this.symm
  have tp : ∑ c, p c = 3 := by
    have e1 := sum_congr rfl fun c (_ : c ∈ univ) => sc c
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_parts fun v => Δ.degree v, tn] at e1
    omega
  have tp' : (univ.filter fun c : Δ.ConnectedComponent => IsPathPart c).card = 3 := by
    rw [card_filter]; exact tp
  have sing : (univ.filter fun c : Δ.ConnectedComponent => n c = 1).card ≤ 2 := by
    refine le_trans ?_ hl
    have pick : ∀ c : Δ.ConnectedComponent, ∃ v, v ∈ c.supp := fun c => c.nonempty_supp
    choose r hr using pick
    refine card_le_card_of_injOn r (fun c hc => ?_) fun c _ c' _ e =>
      SimpleGraph.ConnectedComponent.eq_of_common_vertex (hr c) (e ▸ hr c')
    have hc1 : n c = 1 := (mem_filter.1 hc).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra hd
    obtain ⟨w, hw⟩ := (Δ.degree_pos_iff_exists_adj (r c)).1 (Nat.pos_of_ne_zero hd)
    have := Fintype.card_le_one_iff.1 hc1.le ⟨r c, hr c⟩ ⟨w, c.mem_supp_of_adj_mem_supp (hr c) hw⟩
    exact hw.ne (congrArg Subtype.val this)
  have big : 4 ≤ ∑ c ∈ univ.filter (fun c : Δ.ConnectedComponent => IsPathPart c), n c := by
    by_contra hb
    have : (univ.filter fun c : Δ.ConnectedComponent => IsPathPart c) ⊆ univ.filter fun c => n c = 1 := by
      intro c hc
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have e1 := add_sum_erase _ n hc
      have e2 := card_nsmul_le_sum ((univ.filter fun c : Δ.ConnectedComponent => IsPathPart c).erase c) n 1
        fun c _ => n1 c
      rw [card_erase_of_mem hc, tp', smul_eq_mul] at e2
      have e3 : 2 ≤ ∑ x ∈ (univ.filter fun c : Δ.ConnectedComponent => IsPathPart c).erase c, n x := by
        refine le_trans ?_ e2; norm_num
      have := n1 c
      omega
    have := card_le_card this; omega
  have few : ∑ c ∈ univ.filter (fun c : Δ.ConnectedComponent => ¬IsPathPart c), n c ≤ 9 := by
    have := sum_filter_add_sum_filter_not univ (fun c : Δ.ConnectedComponent => IsPathPart c) n
    omega
  refine ⟨?_, fun c hc => ?_, fun c c' hc hc' => ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact tp'
  · obtain ⟨m, h5, hn, e⟩ := five c hc
    have mem : c ∈ univ.filter (fun c : Δ.ConnectedComponent => ¬IsPathPart c) := mem_filter.2 ⟨mem_univ c, hc⟩
    have := single_le_sum (f := n) (fun _ _ => Nat.zero_le _) mem
    exact ⟨m + 3, h5, by omega, e⟩
  · by_contra hne
    obtain ⟨m, h5, hn, -⟩ := five c hc
    obtain ⟨m', h5', hn', -⟩ := five c' hc'
    have sub : {c, c'} ⊆ univ.filter (fun c : Δ.ConnectedComponent => ¬IsPathPart c) := fun d hd => by
      rw [mem_insert, mem_singleton] at hd
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases hd with h | h <;> rw [h] <;> assumption
    have := sum_le_sum_of_subset (f := n) sub
    rw [sum_pair hne] at this; omega
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine le_trans (card_le_card fun c hc => ?_) sing
    rw [mem_filter] at hc ⊢
    exact ⟨hc.1, (Nat.card_eq_fintype_card (α := c)).symm.trans hc.2⟩

/-- **094c §2**: the shape, for thirteen vertices, ten edges, degrees at most three, no triangle and no
square, at most two isolated vertices, and no two full vertices joined. -/
theorem shape (h3 : ∀ v, Γ.degree v ≤ 3) (h13 : Fintype.card W = 13) (hs : ∑ v, Γ.degree v = 20)
    (hT : ∀ a b c, Γ.Adj a b → Γ.Adj b c → Γ.Adj a c → False)
    (hC : ∀ u v a b, u ≠ v → a ≠ b → Γ.Adj u a → Γ.Adj u b → Γ.Adj v a → Γ.Adj v b → False)
    (hl : numLoose Γ ≤ 2) (hI : ∀ v w, Γ.degree v = 3 → Γ.degree w = 3 → ¬Γ.Adj v w)
    (h : Pendant Γ g) : Shape Γ g := by
  have hf3 := full_le hs hI
  have d2 : ∀ v : Rest Γ g, (rest Γ g).degree v ≤ 2 := fun v => by
    have := rest_degree h v; have := h3 v; split_ifs at * <;> omega
  -- the numbers of vertices and of edges
  have gone : (univ.filter fun w => ¬w ∈ Rest Γ g) = (univ.filter fun v => Γ.degree v = 3).image g := by
    ext w; simp [Rest]
  have cg : (univ.filter fun w => ¬w ∈ Rest Γ g).card = (univ.filter fun v => Γ.degree v = 3).card := by
    rw [gone, card_image_of_injOn]
    intro v hv w hw e
    exact inj h (mem_filter.1 hv).2 (mem_filter.1 hw).2 e
  obtain ⟨f, fd⟩ : ∃ f, f = (univ.filter fun v => Γ.degree v = 3).card := ⟨_, rfl⟩
  rw [← fd] at hf3 cg
  have cr : Fintype.card (Rest Γ g) + f = 13 := by
    rw [Fintype.card_subtype, ← cg, card_filter_add_card_filter_not, card_univ, h13]
  have sr : ∑ v : Rest Γ g, (rest Γ g).degree v + 2 * f = 20 := by
    have e1 : ∑ v : Rest Γ g, (rest Γ g).degree v + f = ∑ v : Rest Γ g, Γ.degree v.1 := by
      have e0 : f = ∑ v : Rest Γ g, if Γ.degree v.1 = 3 then 1 else 0 := by
        rw [fd, ← card_filter]
        symm
        refine card_bij (fun v _ => v.1) (fun v hv => ?_) (fun _ _ _ _ => Subtype.ext) fun v hv => ?_
        · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩
        · exact ⟨⟨v, full_mem h (mem_filter.1 hv).2⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩, rfl⟩
      rw [e0, ← sum_add_distrib]; exact sum_congr rfl fun v _ => rest_degree h v
    have e2 : ∑ v : Rest Γ g, Γ.degree v.1 = ∑ v ∈ univ.filter (fun w => w ∈ Rest Γ g), Γ.degree v := by
      rw [← sum_subtype (univ.filter fun w => w ∈ Rest Γ g) (by simp) fun v => Γ.degree v]
    have e3 := sum_filter_add_sum_filter_not univ (fun w => w ∈ Rest Γ g) fun v => Γ.degree v
    have e4 : ∑ v ∈ univ.filter (fun w => ¬w ∈ Rest Γ g), Γ.degree v = f := by
      rw [← cg, card_eq_sum_ones]
      refine sum_congr rfl fun v hv => ?_
      rw [gone, mem_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact (h u (mem_filter.1 hu).2).2
    omega
  have sing : numLoose (rest Γ g) ≤ 2 := by
    refine le_trans (card_le_card_of_injOn (fun v => v.1) (fun v hv => ?_) fun _ _ _ _ => Subtype.ext) hl
    have d0 : (rest Γ g).degree v = 0 := by convert (mem_filter.1 hv).2
    have := rest_degree h v
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    change Γ.degree v.1 = 0
    split_ifs at this <;> omega
  have key : ∀ s, s + 2 * f = 20 → s + 6 = 2 * Fintype.card (Rest Γ g) := fun s hs => by omega
  obtain ⟨p1, p2, p3, p4⟩ := parts (Δ := rest Γ g) d2 (fun a b c h1 h2 h3 => hT a.1 b.1 c.1 h1 h2 h3)
    (fun u v a b h1 h2 => hC u.1 v.1 a.1 b.1 (fun e => h1 (Subtype.ext e)) fun e => h2 (Subtype.ext e))
    sing (by omega) (by convert key _ sr)
  refine ⟨p1, p2, p3, p4, fun v hv => ⟨full_mem h hv, ?_⟩, hI, fd ▸ hf3, fun v w => inj h⟩
  have := rest_degree h ⟨v, full_mem h hv⟩
  simp only [hv, ite_true] at this; omega

end PathsAndCycle
