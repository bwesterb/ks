import DenseStarts.Count

/-!
# A closed set, its boundary, the components of the boundary (034g §2)
-/

open Classical Finset
open SevenStarts SixStarts NoFourfold
namespace DenseStarts

variable {V : Type} [Fintype V] {G : SimpleGraph V} {U : ℕ → ℕ} {n m s0 h : ℕ}

/-- The hypotheses of the graph theorem: no ring of four, `n` vertices, every `j` of them with at most `U j`
pairs, at least `m` pairs in all, every vertex with three neighbours. -/
structure Dense (G : SimpleGraph V) (U : ℕ → ℕ) (n m : ℕ) : Prop where
  square : NoSquare G
  card : Fintype.card V = n
  bound : ∀ A : Finset V, pairs G A A ≤ 2 * U A.card
  many : 2 * m ≤ pairs G univ univ
  deg : ∀ v, 3 ≤ dg G univ v

/-- Unknown vertices without a known neighbour (`K` in the text). -/
noncomputable def far (G : SimpleGraph V) (S : Finset V) : Finset V := Sᶜ.filter fun v => dg G S v = 0
/-- Unknown vertices with a known neighbour (`R` in the text). -/
noncomputable def bd (G : SimpleGraph V) (S : Finset V) : Finset V := Sᶜ.filter fun v => dg G S v ≠ 0

theorem dg_split {A B : Finset V} (hd : Disjoint A B) (v : V) : dg G (A ∪ B) v = dg G A v + dg G B v := by
  unfold dg; rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]

theorem dg_mono {A B : Finset V} (h : A ⊆ B) (v : V) : dg G A v ≤ dg G B v :=
  card_le_card (filter_subset_filter _ h)

theorem dg_pos {A : Finset V} {v : V} : dg G A v ≠ 0 ↔ ∃ u ∈ A, G.Adj v u := by
  unfold dg; rw [Ne, card_eq_zero, filter_eq_empty_iff]; push Not; rfl

theorem dg_le_one {S : Finset V} (hS : Closed G S) {v : V} (hv : v ∉ S) : dg G S v ≤ 1 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (not_le.1 hc)
  rw [mem_filter] at ha hb
  exact hv (hS a ha.1 b hb.1 v hab ha.2 hb.2)

theorem two_mem {T : Finset V} (hT : Closed G T) {v a b : V} (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T)
    (va : G.Adj v a) (vb : G.Adj v b) : v ∈ T := hT a ha b hb v hab va vb

theorem far_bd (S : Finset V) : far G S ∪ bd G S = Sᶜ ∧ Disjoint (far G S) (bd G S) :=
  ⟨filter_union_filter_not_eq _ _, disjoint_filter_filter_not _ _ _⟩

theorem mem_far {S : Finset V} {v : V} : v ∈ far G S ↔ v ∉ S ∧ ∀ u ∈ S, ¬G.Adj v u := by
  unfold far; rw [mem_filter, mem_compl, ← not_ne_iff (b := 0), dg_pos]; push Not; rfl

theorem mem_bd {S : Finset V} {v : V} : v ∈ bd G S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj v u := by
  unfold bd; rw [mem_filter, mem_compl, dg_pos]

theorem not_both {S : Finset V} {v : V} (h1 : v ∈ far G S) (h2 : v ∈ bd G S) : False := by
  obtain ⟨-, u, hu, a⟩ := mem_bd.1 h2; exact (mem_far.1 h1).2 u hu a

/-- The edges between a closed set and the rest. -/
theorem cut {S : Finset V} (hS : Closed G S) : pairs G S Sᶜ = (bd G S).card := by
  rw [pairs_symm, pairs_dg, bd, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun v hv => ?_
  have := dg_le_one hS (mem_compl.1 hv)
  split_ifs <;> omega

theorem total (S : Finset V) : pairs G univ univ = pairs G S S + pairs G Sᶜ Sᶜ + 2 * pairs G S Sᶜ := by
  rw [← pairs_union disjoint_compl_right, union_compl]

/-- **(1)**: a closed proper set with at least `s0` vertices has at most `h`. -/
theorem closed_le (D : Dense G U n m) (R : RowOK U n m s0 h) {S : Finset V} (hS : Closed G S)
    (h0 : s0 ≤ S.card) (hp : S ≠ univ) : S.card ≤ h := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra hc; push Not at hc; exact hp (eq_univ_iff_forall.2 hc)
  have cS := card_compl S
  rw [D.card] at cS
  have le : S.card ≤ n := D.card ▸ card_le_univ S
  have h1 := dg_le_one hS hv
  have h2 := D.deg v
  have h3 : dg G univ v = dg G S v + dg G Sᶜ v := by rw [← dg_split disjoint_compl_right, union_compl]
  have h4 : dg G Sᶜ v < Sᶜ.card := card_lt_card ⟨filter_subset _ _, fun hc =>
    G.loopless.irrefl v (mem_filter.1 (hc (mem_compl.2 hv))).2⟩
  have h5 := total (G := G) S
  have h6 := D.many
  have h7 := D.bound S
  have h8 := D.bound Sᶜ
  have h9 : (bd G S).card ≤ Sᶜ.card := card_filter_le _ _
  rw [cut hS] at h5
  rw [cS] at h8
  exact R.closed S.card (by omega) h0 (by omega)

/-! ### The components of the boundary -/

/-- The graph on the boundary. -/
def bg (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := a ∈ bd G S ∧ b ∈ bd G S ∧ G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.2.2⟩

noncomputable def co (G : SimpleGraph V) (S : Finset V) (u : V) : Finset V := univ.filter ((bg G S).Reachable u)
noncomputable def comps (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) := (bd G S).image (co G S)

variable {S C : Finset V}

theorem mem_co {u w : V} : w ∈ co G S u ↔ (bg G S).Reachable u w := by simp [co]

theorem co_eq {u w : V} (h : w ∈ co G S u) : co G S w = co G S u := by
  ext z; rw [mem_co, mem_co]; rw [mem_co] at h; exact ⟨h.trans, h.symm.trans⟩

theorem comp_sub (hC : C ∈ comps G S) : C ⊆ bd G S := by
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hC
  intro w hw
  obtain ⟨p⟩ := mem_co.1 hw
  clear hw hC
  induction p with
  | nil => exact hu
  | cons h _ ih => exact ih h.2.1

theorem comp_of {u : V} (hu : u ∈ bd G S) : co G S u ∈ comps G S ∧ u ∈ co G S u :=
  ⟨mem_image_of_mem _ hu, mem_co.2 (SimpleGraph.Reachable.refl _)⟩

theorem comp_nonempty (hC : C ∈ comps G S) : C.Nonempty := by
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hC; exact ⟨u, (comp_of hu).2⟩

theorem comp_eq (hC : C ∈ comps G S) {u : V} (hu : u ∈ C) : C = co G S u := by
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hC; exact (co_eq hu).symm

theorem comp_nb (hC : C ∈ comps G S) {u w : V} (hu : u ∈ C) (hw : w ∈ bd G S) (a : G.Adj u w) : w ∈ C := by
  rw [comp_eq hC hu]; exact mem_co.2 (SimpleGraph.Adj.reachable (G := bg G S) ⟨comp_sub hC hu, hw, a⟩)

theorem comp_disj (hC : C ∈ comps G S) {C' : Finset V} (hC' : C' ∈ comps G S) (hne : C ≠ C') : Disjoint C C' :=
  disjoint_left.2 fun _ h1 h2 => hne ((comp_eq hC h1).trans (comp_eq hC' h2).symm)

/-- A sum over the boundary. -/
theorem sum_comps (g : V → ℕ) : ∑ u ∈ bd G S, g u = ∑ C ∈ comps G S, ∑ u ∈ C, g u := by
  rw [← sum_fiberwise_of_maps_to (t := comps G S) (g := co G S) fun u hu => (comp_of hu).1]
  refine sum_congr rfl fun C hC => sum_congr ?_ fun _ _ => rfl
  ext u
  rw [mem_filter]
  exact ⟨fun h => h.2 ▸ (comp_of h.1).2, fun h => ⟨comp_sub hC h, (comp_eq hC h).symm⟩⟩

/-- **One vertex of a component gives all of it.** -/
theorem comp_fill (hC : C ∈ comps G S) {T : Finset V} (hT : Closed G T) (hST : S ⊆ T) {u : V} (hu : u ∈ C)
    (huT : u ∈ T) : C ⊆ T := by
  intro w hw
  rw [comp_eq hC hu] at hw
  obtain ⟨p⟩ := mem_co.1 hw
  clear hw hu
  induction p with
  | nil => exact huT
  | @cons a b c h _ ih =>
    refine ih ?_
    obtain ⟨z, hz, bz⟩ := (mem_bd.1 h.2.1).2
    exact two_mem hT (ne_of_mem_of_not_mem hz (mem_bd.1 h.1).1) (hST hz) huT bz h.2.2.symm

theorem sub_cl (v : V) : S ⊆ cl G (insert v S : Set V) := fun _ hu => mem_cl.2 (.known (Or.inr hu))
theorem self_cl (v : V) : v ∈ cl G (insert v S : Set V) := mem_cl.2 (.known (Or.inl rfl))

theorem cl_sub {T : Finset V} (hT : Closed G T) {v : V} (h1 : v ∈ T) (h2 : S ⊆ T) : cl G (insert v S : Set V) ⊆ T :=
  fun u hu => hT.built (Built.mono (fun w hw => .known (by
    rcases hw with rfl | hw
    · exact h1
    · exact h2 hw)) (mem_cl.1 hu))

theorem touch_fill (hC : C ∈ comps G S) {v : V} (hv : v ∈ far G S) (ht : v ∈ touch G C (far G S)) :
    C ⊆ cl G (insert v S : Set V) := by
  obtain ⟨-, u, hu, a⟩ := mem_touch.1 ht
  obtain ⟨z, hz, uz⟩ := (mem_bd.1 (comp_sub hC hu)).2
  refine comp_fill hC (closed_cl _) (sub_cl v) hu ?_
  exact two_mem (closed_cl _) (ne_of_mem_of_not_mem hz (mem_far.1 hv).1) (sub_cl v hz) (self_cl v) uz a.symm

/-- **If there are no far vertices, every start gives everything.** -/
theorem no_far (D : Dense G U n m) (R : RowOK U n m s0 h) (hS : Closed G S) (h0 : s0 ≤ S.card)
    (hK : far G S = ∅) {v : V} (hv : v ∉ S) : cl G (insert v S : Set V) = univ := by
  by_contra hp
  set T := cl G (insert v S : Set V) with hT
  have bdall : ∀ u, u ∉ S → u ∈ bd G S := fun u hu => by
    have := (far_bd (G := G) S).1
    rw [hK, empty_union] at this; rw [this]; exact mem_compl.2 hu
  have sT : S ⊆ T := sub_cl v
  have h1 := closed_le D R (closed_cl _) (h0.trans (card_le_card sT)) hp
  rw [← hT] at h1
  have sep : ∀ y ∈ T \ S, ∀ w, G.Adj y w → w ∈ T := by
    intro y hy w a
    rw [mem_sdiff] at hy
    by_contra hw
    obtain ⟨z, hz, wz⟩ := (mem_bd.1 (bdall w fun h => hw (sT h))).2
    exact hw (two_mem (closed_cl _) (ne_of_mem_of_not_mem hz hy.2) (sT hz) hy.1 wz a.symm)
  have cD : Closed G (T \ S)ᶜ := by
    intro a ha b hb w hab wa wb
    rw [mem_compl] at ha hb ⊢
    intro hw
    have aS : a ∈ S := by by_contra h; exact ha (mem_sdiff.2 ⟨sep w hw a wa, h⟩)
    have bS : b ∈ S := by by_contra h; exact hb (mem_sdiff.2 ⟨sep w hw b wb, h⟩)
    exact (mem_sdiff.1 hw).2 (two_mem hS hab aS bS wa wb)
  have c1 := card_sdiff_add_card_eq_card sT
  have c2 := card_compl (T \ S)
  rw [D.card] at c2
  have c3 : (T \ S).card ≤ n := D.card ▸ card_le_univ _
  have c4 : T.card ≤ n := D.card ▸ card_le_univ _
  have h2 := closed_le D R cD (by omega) fun e => by
    have : v ∈ (T \ S)ᶜ := e ▸ mem_univ v
    exact mem_compl.1 this (mem_sdiff.2 ⟨self_cl v, hv⟩)
  have := R.two; omega

/-- **Every component has a neighbour among the far vertices**, if there are any. -/
theorem touched (D : Dense G U n m) (R : RowOK U n m s0 h) (hS : Closed G S) (h0 : s0 ≤ S.card)
    (hK : (far G S).Nonempty) (hC : C ∈ comps G S) : (touch G C (far G S)).Nonempty := by
  by_contra hno
  rw [not_nonempty_iff_eq_empty] at hno
  have no : ∀ u ∈ C, ∀ w ∈ far G S, ¬G.Adj u w := fun u hu w hw a => by
    have : w ∈ touch G C (far G S) := mem_touch.2 ⟨hw, u, hu, a.symm⟩
    rw [hno] at this; exact notMem_empty _ this
  have nb : ∀ u ∈ C, ∀ w, G.Adj u w → w ∈ S ∨ w ∈ C := fun u hu w a => by
    by_cases hw : w ∈ S
    · exact Or.inl hw
    · have : w ∈ far G S ∪ bd G S := by rw [(far_bd S).1]; exact mem_compl.2 hw
      rcases mem_union.1 this with h | h
      · exact absurd a (no u hu w h)
      · exact Or.inr (comp_nb hC hu h a)
  have dS : Disjoint S C := disjoint_right.2 fun u hu h => (mem_bd.1 (comp_sub hC hu)).1 h
  have c1 : Closed G Cᶜ := by
    intro a ha b hb w hab wa wb
    rw [mem_compl] at ha hb ⊢
    intro hw
    exact disjoint_left.1 dS (two_mem hS hab ((nb w hw a wa).resolve_right ha) ((nb w hw b wb).resolve_right hb) wa wb) hw
  have c2 : Closed G (S ∪ C) := by
    intro a ha b hb w hab wa wb
    rw [mem_union] at ha hb ⊢
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact Or.inl (two_mem hS hab ha hb wa wb)
      · exact nb b hb w wb.symm
    · exact nb a ha w wa.symm
  have n1 := card_compl C
  have n2 := card_union_of_disjoint dS
  rw [D.card] at n1
  have le : (S ∪ C).card ≤ n := D.card ▸ card_le_univ _
  have pos := (comp_nonempty hC).card_pos
  have h1 := closed_le D R c1 (by omega) fun e => by
    obtain ⟨u, hu⟩ := comp_nonempty hC
    have : u ∈ Cᶜ := e ▸ mem_univ u
    exact mem_compl.1 this hu
  have h2 := closed_le D R c2 (by omega) fun e => by
    obtain ⟨u, hu⟩ := hK
    have : u ∈ S ∪ C := e ▸ mem_univ u
    rcases mem_union.1 this with h | h
    · exact (mem_far.1 hu).1 h
    · exact not_both hu (comp_sub hC h)
  have := R.two; omega

end DenseStarts
