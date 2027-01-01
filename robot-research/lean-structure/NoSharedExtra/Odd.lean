import NoSharedExtra.Main
import PathsAndCycle.Main

/-! # Section 3: three odd components -/

open Classical TriangleRules
open TwoThreefold (bases mul)
open LooseFull (Bas bg Flat)
open InternalRays (NoFull)
open PathsAndCycle

namespace NoSharedExtra

section graph
variable {W : Type} [Fintype W] {Γ : SimpleGraph W}

/-- Pairwise disjoint edges. -/
def Disj (P : Finset (W × W)) : Prop := ∀ e ∈ P, ∀ f ∈ P, ∀ w, (w = e.1 ∨ w = e.2) → (w = f.1 ∨ w = f.2) → e = f

/-- **"Each component can miss just one vertex if odd or none if even."** -/
theorem one_part (d2 : ∀ v, Γ.degree v ≤ 2) (c : Γ.ConnectedComponent) : ∃ P : Finset (W × W), (∀ e ∈ P, Γ.Adj e.1 e.2 ∧ Γ.connectedComponentMk e.1 = c ∧ Γ.connectedComponentMk e.2 = c) ∧
    Disj P ∧ P.card = Nat.card c.supp / 2 := by
  obtain ⟨n, f, -, hf, all⟩ := exists_chain c.connected_toSimpleGraph fun v => by rw [part_degree]; exact d2 v.1
  have hn : Nat.card c.supp = n := by
    rw [← Nat.card_fin n]
    symm
    exact Nat.card_congr (Equiv.ofBijective (fun i : Fin n => f i) ⟨fun i j e => Fin.ext (hf.1 i i.2 j j.2 e), fun v => by obtain ⟨i, hi, e⟩ := all v; exact ⟨⟨i, hi⟩, e⟩⟩)
  have inj : ∀ i < n, ∀ j < n, (f i).1 = (f j).1 → i = j := fun i hi j hj e => hf.1 i hi j hj (Subtype.ext e)
  have inC : ∀ i, Γ.connectedComponentMk (f i).1 = c := fun i => (f i).2
  refine ⟨(Finset.range (n / 2)).image fun i => ((f (2 * i)).1, (f (2 * i + 1)).1), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    have := Finset.mem_range.1 hi
    exact ⟨hf.2 (2 * i) (by omega), inC _, inC _⟩
  · intro e he e' he' w h h'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he'
    have hi := Finset.mem_range.1 hi; have hj := Finset.mem_range.1 hj
    have : i = j := by
      rcases h with h | h <;> rcases h' with h' | h' <;> have := inj _ (by omega) _ (by omega) (h.symm.trans h') <;> omega
    rw [this]
  · rw [Finset.card_image_of_injOn, Finset.card_range, hn]
    intro i hi j hj e
    have hi := Finset.mem_range.1 hi; have hj := Finset.mem_range.1 hj
    have := inj _ (by omega) _ (by omega) (congrArg Prod.fst e)
    omega

/-- A graph with degrees at most two has disjoint edges that miss one vertex in each component of odd order and no others. -/
theorem many_edges (d2 : ∀ v, Γ.degree v ≤ 2) : ∃ P : Finset (W × W), (∀ e ∈ P, Γ.Adj e.1 e.2) ∧ Disj P ∧
    2 * P.card + Nat.card {c : Γ.ConnectedComponent // Nat.card c.supp % 2 = 1} = Fintype.card W := by
  choose P hP hd hc using one_part d2
  refine ⟨Finset.univ.biUnion P, fun e he => ?_, fun e he f hf w h h' => ?_, ?_⟩
  · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 he
    exact (hP c e hc).1
  · obtain ⟨c, -, h1⟩ := Finset.mem_biUnion.1 he
    obtain ⟨c', -, h2⟩ := Finset.mem_biUnion.1 hf
    have e1 : Γ.connectedComponentMk w = c := by rcases h with rfl | rfl; exacts [(hP c e h1).2.1, (hP c e h1).2.2]
    have e2 : Γ.connectedComponentMk w = c' := by rcases h' with rfl | rfl; exacts [(hP c' f h2).2.1, (hP c' f h2).2.2]
    rw [← e1.symm.trans e2] at h2
    exact hd c e h1 f h2 w h h'
  · have tot : Fintype.card W = ∑ c : Γ.ConnectedComponent, Nat.card c.supp := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.sigmaFiberEquiv Γ.connectedComponentMk), Nat.card_sigma]; rfl
    rw [Finset.card_biUnion, tot, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [hc]; split_ifs <;> omega
    · intro c _ c' _ n
      refine Finset.disjoint_left.2 fun e h1 h2 => ?_
      exact n ((hP c e h1).2.1.symm.trans (hP c' e h2).2.1)

end graph

variable {V : Type} [Fintype V] {x : V → E}

/-- Disjoint edges of the graph of the bases are a matching of rays. -/
theorem matching_of (h : Flat x) {P : Finset (Bas (orthGraph x) × Bas (orthGraph x))} (hP : ∀ e ∈ P, (bg (orthGraph x)).Adj e.1 e.2) (d : Disj P) : ∃ M : Finset V, IsMatching x M ∧ M.card = P.card := by
  haveI : Nonempty V := ⟨(Finset.card_pos.1 (by rw [Finset.card_univ, h.order]; norm_num : 0 < (Finset.univ : Finset V).card)).choose⟩
  choose! r hr using fun e he => (hP e he).2
  have ne : ∀ e ∈ P, e.1.1 ≠ e.2.1 := fun e he k => (hP e he).1 (Subtype.ext k)
  have two : ∀ e ∈ P, mul (orthGraph x) (r e) = 2 := fun e he => by
    refine le_antisymm (OrdinaryExtra.le_two h _) ?_
    rw [LooseFull.mul_eq]
    exact Finset.one_lt_card.2 ⟨e.1.1, Finset.mem_filter.2 ⟨e.1.2, (hr e he).1⟩, e.2.1, Finset.mem_filter.2 ⟨e.2.2, (hr e he).2⟩, ne e he⟩
  have only : ∀ e ∈ P, ∀ t : Bas (orthGraph x), r e ∈ t.1 → t = e.1 ∨ t = e.2 := fun e he t ht => by
    obtain ⟨s, -, -, -, k⟩ := LooseFull.other (two e he) e.1.2 (hr e he).1
    have k2 := (k _ e.2.2 (hr e he).2).resolve_left (ne e he).symm
    rcases k _ t.2 ht with q | q
    exacts [Or.inl (Subtype.ext q), Or.inr (Subtype.ext (q.trans k2.symm))]
  have same : ∀ e ∈ P, ∀ f ∈ P, ∀ t : Bas (orthGraph x), r e ∈ t.1 → r f ∈ t.1 → e = f := fun e he f hf t h1 h2 => d e he f hf t (only e he t h1) (only f hf t h2)
  refine ⟨P.image r, ⟨fun v hv => ?_, fun t ht u hu v hv ut vt => ?_⟩, Finset.card_image_of_injOn fun e he f hf k => same e he f hf e.1 (hr e he).1 (k ▸ (hr e he).1)⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv; exact two e he
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hv
    rw [same e he f hf ⟨t, ht⟩ ut vt]

/-- **Section 3**, from the theorem (`N`), 097h (`S`) and the first part of 094c (`T`). -/
theorem threeOdd (N : NoExtra) (S : FiveIndependent.SixHavePair) (T : ThreePathsOneCycle) : ThreeOdd := by
  intro V _ x fl nf
  set Γ := bg (orthGraph x) with hΓ
  have d3 : ∀ v, Γ.degree v ≠ 3 := fun v k => nf v.1 v.2 ((fl.full_iff v).1 k)
  have d2 : ∀ v, Γ.degree v ≤ 2 := fun v => by
    have h := lt_of_le_of_ne (fl.le_three v) (by convert d3 v)
    convert Nat.lt_succ_iff.1 h
  have up : ∀ M : Finset V, IsMatching x M → M.card ≤ 5 := fun M hM => by
    by_contra k
    obtain ⟨I, sub, six⟩ := Finset.exists_subset_card_eq (show 6 ≤ M.card by omega)
    obtain ⟨v, hv, w, hw, a⟩ := S V x fl I six fun v hv => hM.1 v (sub hv)
    exact matchingFree N V x fl nf M hM v (sub hv) w (sub hw) a
  obtain ⟨P, hP, d, c⟩ := many_edges d2
  obtain ⟨M, hM, cM⟩ := matching_of fl hP d
  have h5 := up M hM
  have c13 : Fintype.card (Bas (orthGraph x)) = 13 := fl.card_bas
  rw [c13] at c
  have four : Nat.card {c : Γ.ConnectedComponent // Nat.card c.supp % 2 = 1} ≤ 4 := by
    obtain ⟨⟨g, hg⟩, sh⟩ := T V x fl
    have sh := sh g hg
    have full : Rest Γ g = Set.univ := Set.eq_univ_of_forall fun w => fun ⟨v, hv, _⟩ => d3 v hv
    have iso : rest Γ g ≃g Γ := by
      unfold rest; rw [full]; exact SimpleGraph.induceUnivIso Γ
    have e := Nat.card_congr iso.connectedComponentEquiv
    have all : Nat.card (rest Γ g).ConnectedComponent ≤ 4 := by
      have h1 : (Finset.univ.filter fun c : (rest Γ g).ConnectedComponent => IsPathPart c).card = 3 := by
        rw [← sh.three_paths, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have h2 : (Finset.univ.filter fun c : (rest Γ g).ConnectedComponent => ¬IsPathPart c).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb => sh.one_cycle a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (rest Γ g).ConnectedComponent)) (fun c => IsPathPart c)
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← h3, h1]; omega
    have : Nat.card {c : Γ.ConnectedComponent // Nat.card c.supp % 2 = 1} ≤ Nat.card Γ.ConnectedComponent := Nat.card_le_card_of_injective _ Subtype.val_injective
    omega
  have h3 : Nat.card {c : Γ.ConnectedComponent // Nat.card c.supp % 2 = 1} = 3 := by omega
  exact ⟨h3, up, M, hM, by omega⟩

end NoSharedExtra
