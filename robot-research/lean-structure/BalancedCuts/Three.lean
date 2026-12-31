import BalancedCuts.Cut

/-! # Three crossing bases (084d, section 5) -/

open TriangleRules BowTies
open scoped Classical

namespace BalancedCuts

variable {V : Type} {x : V → E}

/-- The small prescriptions, from the searches. -/
theorem zero20 (h : ThreeOnAPlane.Searches) : ThreeLoose.ZeroNeeds 20 := SeventeenActive.zeroNeeds_twenty h.1 h.2.1
theorem zeros20 (h : ThreeOnAPlane.Searches) : OneCut.ZeroZeroNeeds 20 := TwoZeros.zeroZeroNeeds_twenty h.1 h.2.1 h.2.2

/-- Exactly one of `p`, `q`, `r` is in `c`. -/
def Single (p q r : V) (c : Set V) : Prop := p ∈ c ∧ q ∉ c ∧ r ∉ c ∨ p ∉ c ∧ q ∈ c ∧ r ∉ c ∨ p ∉ c ∧ q ∉ c ∧ r ∈ c

/-- No KS colouring of `S` agrees with one of `S'` on `p`, `q`, `r`: their types are disjoint. -/
def Apart3 (x : V → E) (S S' : Finset V) (p q r : V) : Prop := ∀ c d, IsColouring x S c → IsColouring x S' d → ¬((p ∈ c ↔ p ∈ d) ∧ (q ∈ c ↔ q ∈ d) ∧ (r ∈ c ↔ r ∈ d))

/-- A set that forbids 000 allows every singleton. -/
theorem singles (h20 : ThreeLoose.ZeroNeeds 20) (h00 : OneCut.ZeroZeroNeeds 20) (hx : IsRays x) {S : Finset V} (hS : S.card ≤ 19) {p q r : V} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (h : ¬∃ c, IsColouring x S c ∧ p ∉ c ∧ q ∉ c ∧ r ∉ c) :
    (∃ c, IsColouring x S c ∧ p ∈ c ∧ q ∉ c ∧ r ∉ c) ∧ (∃ c, IsColouring x S c ∧ p ∉ c ∧ q ∈ c ∧ r ∉ c) ∧ ∃ c, IsColouring x S c ∧ p ∉ c ∧ q ∉ c ∧ r ∈ c := by
  push Not at h
  obtain ⟨c, h1, h2, h3⟩ := two_zero h20 h00 hx hS hq hr
  obtain ⟨d, k1, k2, k3⟩ := two_zero h20 h00 hx hS hp hr
  obtain ⟨e, l1, l2, l3⟩ := two_zero h20 h00 hx hS hp hq
  exact ⟨⟨c, h1, by_contra fun k => h3 (h c h1 k h2), h2, h3⟩, ⟨d, k1, k2, by_contra fun k => k3 (h d k1 k2 k), k3⟩, ⟨e, l1, l2, l3, h e l1 l2 l3⟩⟩

theorem Apart3.no_single {S S' : Finset V} {p q r : V} (h20 : ThreeLoose.ZeroNeeds 20) (h00 : OneCut.ZeroZeroNeeds 20) (hx : IsRays x) (hS' : S'.card ≤ 19) (hp : p ∈ S') (hq : q ∈ S') (hr : r ∈ S')
    (hd : Apart3 x S S' p q r) (h : ¬∃ c, IsColouring x S' c ∧ p ∉ c ∧ q ∉ c ∧ r ∉ c) {c : Set V} (hc : IsColouring x S c) : ¬Single p q r c := by
  obtain ⟨⟨d1, a1, a2⟩, ⟨d2, b1, b2⟩, ⟨d3, c1, c2⟩⟩ := singles h20 h00 hx hS' hp hq hr h
  rintro (k | k | k)
  · exact hd c d1 hc a1 (by tauto)
  · exact hd c d2 hc b1 (by tauto)
  · exact hd c d3 hc c1 (by tauto)

theorem Apart3.symm {S S' : Finset V} {p q r : V} (h : Apart3 x S S' p q r) : Apart3 x S' S p q r := fun c d hc hd k => h d c hd hc ⟨k.1.symm, k.2.1.symm, k.2.2.symm⟩

theorem Apart3.zero {S S' : Finset V} {p q r : V} (hd : Apart3 x S S' p q r) : (¬∃ c, IsColouring x S c ∧ p ∉ c ∧ q ∉ c ∧ r ∉ c) ∨ ¬∃ c, IsColouring x S' c ∧ p ∉ c ∧ q ∉ c ∧ r ∉ c := by
  by_contra k
  push Not at k
  obtain ⟨⟨c, h1, h2⟩, d, k1, k2⟩ := k
  exact hd c d h1 k1 (by tauto)

theorem logic1 {p q r : Prop} (e1 : ¬(p ∧ q)) (e2 : ¬(p ∧ ¬q ∧ r)) (e3 : ¬(¬p ∧ q ∧ r)) (e4 : ¬(¬p ∧ ¬q ∧ ¬r)) : r ↔ ¬p ∧ ¬q := by tauto

theorem logic2 {p q r : Prop} (n : ¬(p ∧ ¬q ∧ ¬r ∨ ¬p ∧ q ∧ ¬r ∨ ¬p ∧ ¬q ∧ r)) (k1 : ¬(p ∧ q ∧ ¬r)) (k2 : ¬(p ∧ ¬q ∧ r)) (k3 : ¬(¬p ∧ q ∧ r)) : (p ↔ q) ∧ (q ↔ r) := by tauto

theorem logic3 {p q r : Prop} (h : p ∨ q) (n : ¬(p ∧ q)) (hr : ¬r) : p ∧ ¬q ∧ ¬r ∨ ¬p ∧ q ∧ ¬r ∨ ¬p ∧ ¬q ∧ r := by tauto

theorem logic4 {q r : Prop} (h : ¬(q ∧ ¬r ∨ ¬q ∧ r)) : q ↔ r := by tauto

/-- **Two of the three terminals at a right angle**: impossible. -/
theorem three_orth (h20 : ThreeLoose.ZeroNeeds 20) (h00 : OneCut.ZeroZeroNeeds 20) (hE : EqualBits) (hx : IsRays x) {S S' : Finset V} (hS : S.card ≤ 15) (hS' : S'.card ≤ 19) {p q r : V}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hp' : p ∈ S') (hq' : q ∈ S') (hr' : r ∈ S') (hd : Apart3 x S S' p q r) (o : Orth x p q) : False := by
  by_cases k : Orth x r p ∧ Orth x r q
  · -- the marks are a base
    have T : Base x p q r := ⟨o, orth_symm k.1, orth_symm k.2⟩
    have only1 : ∀ {S : Finset V} {c : Set V}, IsColouring x S c → (p ∈ c → q ∉ c ∧ r ∉ c) ∧ (q ∈ c → p ∉ c ∧ r ∉ c) ∧ (r ∈ c → p ∉ c ∧ q ∉ c) := fun hc =>
      ⟨fun h => ⟨fun h' => apart hx hc h h' o, fun h' => apart hx hc h h' T.2.1⟩, fun h => ⟨fun h' => apart hx hc h' h o, fun h' => apart hx hc h h' T.2.2⟩,
        fun h => ⟨fun h' => apart hx hc h' h T.2.1, fun h' => apart hx hc h' h T.2.2⟩⟩
    obtain ⟨c, hc⟩ := some_col h20 hx (S := S) (by omega)
    have c1 := only1 hc
    rcases meet hc hp hq hr T with h | h | h
    · obtain ⟨d, hd', h'⟩ := one h20 hx hS' hp'
      exact hd c d hc hd' ⟨iff_of_true h h', iff_of_false (c1.1 h).1 ((only1 hd').1 h').1, iff_of_false (c1.1 h).2 ((only1 hd').1 h').2⟩
    · obtain ⟨d, hd', h'⟩ := one h20 hx hS' hq'
      exact hd c d hc hd' ⟨iff_of_false (c1.2.1 h).1 ((only1 hd').2.1 h').1, iff_of_true h h', iff_of_false (c1.2.1 h).2 ((only1 hd').2.1 h').2⟩
    · obtain ⟨d, hd', h'⟩ := one h20 hx hS' hr'
      exact hd c d hc hd' ⟨iff_of_false (c1.2.2 h).1 ((only1 hd').2.2 h').1, iff_of_false (c1.2.2 h).2 ((only1 hd').2.2 h').2, iff_of_true h h'⟩
  · obtain ⟨c, hc, c1, c2⟩ := one_of_two h20 h00 hx (by omega) hp hq hr o
    have c3 : ¬(p ∈ c ∧ q ∈ c) := fun h => apart hx hc h.1 h.2 o
    have sc : Single p q r c := logic3 c2 c3 c1
    have zS : ¬∃ c, IsColouring x S c ∧ p ∉ c ∧ q ∉ c ∧ r ∉ c := hd.zero.resolve_right fun h => hd.no_single h20 h00 hx hS' hp' hq' hr' h hc sc
    have ns : ∀ {d}, IsColouring x S' d → ¬Single p q r d := fun hd' => hd.symm.no_single h20 h00 hx (by omega) hp hq hr zS hd'
    obtain ⟨d1, a1, a2⟩ := one h20 hx hS' hp'
    obtain ⟨d2, b1, b2⟩ := one h20 hx hS' hq'
    have a3 : q ∉ d1 := fun h => apart hx a1 a2 h o
    have b3 : p ∉ d2 := fun h => apart hx b1 h b2 o
    have a4 : r ∈ d1 := by by_contra h; exact ns a1 (Or.inl ⟨a2, a3, h⟩)
    have b4 : r ∈ d2 := by by_contra h; exact ns b1 (Or.inr (Or.inl ⟨b3, b2, h⟩))
    refine k (normal_of_equal hE hx hS hp hq hr o fun e he => ?_)
    have e1 : ¬(p ∈ e ∧ q ∈ e) := fun h => apart hx he h.1 h.2 o
    exact logic1 e1 (fun h => hd e d1 he a1 ⟨iff_of_true h.1 a2, iff_of_false h.2.1 a3, iff_of_true h.2.2 a4⟩) (fun h => hd e d2 he b1 ⟨iff_of_false h.1 b3, iff_of_true h.2.1 b2, iff_of_true h.2.2 b4⟩)
      fun h => zS ⟨e, he, h⟩

/-- **Three terminals pairwise not at a right angle**: all three are always equal on the large side. -/
theorem three_apart (h20 : ThreeLoose.ZeroNeeds 20) (h00 : OneCut.ZeroZeroNeeds 20) (hE : EqualBits) (hM : MarksThree) (hx : IsRays x) {S S' : Finset V} (hS : S.card ≤ 15) (hS' : S'.card ≤ 19) {p q r : V}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hp' : p ∈ S') (hq' : q ∈ S') (hr' : r ∈ S') (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (opq : ¬Orth x p q) (opr : ¬Orth x p r) (oqr : ¬Orth x q r)
    (hc : ∀ w ∈ S, w ≠ p → w ≠ q → w ≠ r → Covered x S w ∧ ¬LowDegree x S w) (hd : Apart3 x S S' p q r) {d : Set V} (hd' : IsColouring x S' d) : (p ∈ d ↔ q ∈ d) ∧ (q ∈ d ↔ r ∈ d) := by
  have cov1 : (∀ c, IsColouring x S c → ¬Single p q r c) → Covered x S p ∧ Covered x S q ∧ Covered x S r := by
    intro hs
    refine ⟨?_, ?_, ?_⟩
    all_goals by_contra k
    · have := (hE x S q r hx hq hr qr (fun c hc => by
        have := hs _ (switch_off hx k hc)
        simp only [Single, Set.mem_sdiff, Set.mem_singleton_iff, pq.symm, pr.symm, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and, false_or, or_false] at this
        exact logic4 this) (by omega)).1
      omega
    · have := (hE x S p r hx hp hr pr (fun c hc => by
        have := hs _ (switch_off hx k hc)
        simp only [Single, Set.mem_sdiff, Set.mem_singleton_iff, pq, qr.symm, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and, false_or, or_false] at this
        exact logic4 this) (by omega)).1
      omega
    · have := (hE x S p q hx hp hq pq (fun c hc => by
        have := hs _ (switch_off hx k hc)
        simp only [Single, Set.mem_sdiff, Set.mem_singleton_iff, pr, qr, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and, false_or, or_false] at this
        exact logic4 this) (by omega)).1
      omega
  have cov2 : (¬∃ c, IsColouring x S c ∧ p ∉ c ∧ q ∉ c ∧ r ∉ c) → Covered x S p ∧ Covered x S q ∧ Covered x S r := by
    intro hs
    refine ⟨?_, ?_, ?_⟩
    all_goals by_contra k
    · obtain ⟨c, h1, h2, h3⟩ := two_zero h20 h00 hx (S := S) (by omega) hq hr
      exact hs ⟨_, switch_off hx k h1, fun h => h.2 rfl, fun h => h2 h.1, fun h => h3 h.1⟩
    · obtain ⟨c, h1, h2, h3⟩ := two_zero h20 h00 hx (S := S) (by omega) hp hr
      exact hs ⟨_, switch_off hx k h1, fun h => h2 h.1, fun h => h.2 rfl, fun h => h3 h.1⟩
    · obtain ⟨c, h1, h2, h3⟩ := two_zero h20 h00 hx (S := S) (by omega) hp hq
      exact hs ⟨_, switch_off hx k h1, fun h => h2 h.1, fun h => h3 h.1, fun h => h.2 rfl⟩
  have cov : Covered x S p ∧ Covered x S q ∧ Covered x S r := hd.zero.elim cov2 fun h => cov1 fun c hc => hd.no_single h20 h00 hx hS' hp' hq' hr' h hc
  obtain ⟨⟨c, c1, c2⟩, h2⟩ := hM x S p q r hx (fun w hw => by
    by_cases e1 : w = p
    · exact e1 ▸ cov.1
    by_cases e2 : w = q
    · exact e2 ▸ cov.2.1
    by_cases e3 : w = r
    · exact e3 ▸ cov.2.2
    exact (hc w hw e1 e2 e3).1) hS hp hq hr pq pr qr opq opr oqr (fun w hw hl => by
      by_contra k
      push Not at k
      exact (hc w hw k.1 k.2.1 k.2.2).2 hl)
  have zS : ¬∃ c, IsColouring x S c ∧ p ∉ c ∧ q ∉ c ∧ r ∉ c := hd.zero.resolve_right fun h => hd.no_single h20 h00 hx hS' hp' hq' hr' h c1 c2
  have ns := hd.symm.no_single h20 h00 hx (by omega) hp hq hr zS hd'
  obtain ⟨⟨e1, a1, a2⟩, ⟨e2, b1, b2⟩, e3, d1, d2⟩ := h2.resolve_left zS
  exact logic2 ns (fun h => hd e1 d a1 hd' ⟨iff_of_true a2.1 h.1, iff_of_true a2.2.1 h.2.1, iff_of_false a2.2.2 h.2.2⟩) (fun h => hd e2 d b1 hd' ⟨iff_of_true b2.1 h.1, iff_of_false b2.2.1 h.2.1, iff_of_true b2.2.2 h.2.2⟩)
    fun h => hd e3 d d1 hd' ⟨iff_of_false d2.1 h.1, iff_of_true d2.2.1 h.2.1, iff_of_true d2.2.2 h.2.2⟩

variable {A B : Finset V} {p y z : Fin 3 → V}

attribute [-instance] Subtype.instDecidableEq in
/-- **054d**: three terminals and two enlarged sides of at most 18 rays. -/
theorem small_sides (h20 : ThreeLoose.ZeroNeeds 20) (hC : SelectionCode.FourCommon) (h : Setup x A B) (F : Fan x A B 3 p y z) (hX : ∀ a ∈ A, ∀ b ∈ B, ¬Extra x A B a b)
    (cA : (A ∪ ends p).card ≤ 18) (cB : (B ∪ ends p).card ≤ 18) : False := by
  have hE : ends p ⊆ A ∪ B := fun v hv => by
    obtain ⟨i, rfl⟩ := of_ends hv
    exact (F.side i).elim (fun s => Finset.mem_union_left _ s.1) fun s => Finset.mem_union_right _ s.1
  have sA : A ∪ ends p ⊆ A ∪ B := Finset.union_subset Finset.subset_union_left hE
  have sB : B ∪ ends p ⊆ A ∪ B := Finset.union_subset Finset.subset_union_right hE
  have hs : ∀ S : Finset V, S ⊆ A ∪ B → S.card ≤ 18 → ∃ v : (A ∪ B : Finset V), v.1 ∉ S := fun S hS hc => by
    by_contra k
    push Not at k
    have e : S = A ∪ B := hS.antisymm fun v hv => k ⟨v, hv⟩
    obtain ⟨c, hc⟩ := some_col h20 h.rays (S := S) (by omega)
    exact h.uncol c (e ▸ hc)
  have hr := isRays_only h.rays (A ∪ B)
  have crit : OneCut.RayCritical (only x (A ∪ B)) := by
    refine ⟨⟨hr.ne_zero, hr.not_parallel, fun c hc => ?_⟩, fun q => ?_⟩
    · by_contra k
      push Not at k
      refine h.uncol _ (col_image (OneCut.isColouring_of_graph hr (fun a ha b hb o => hc a ha b hb o.1 o.2) fun t ht => ?_))
      obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      by_contra k'
      push Not at k'
      exact k' d (by simp) (k a b d ab.1 ad.1 bd.1 ab.2 ad.2 bd.2 (k' a (by simp)) (k' b (by simp)))
    · obtain ⟨c, hc⟩ := h.crit q q.2
      refine ⟨{v | v.1 ∈ c}, fun k => Finset.notMem_erase _ _ (hc.subset k), fun v hv w hw o => apart h.rays hc hv hw o.2, fun t ht hq => ?_⟩
      obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      have m : ∀ v : (A ∪ B : Finset V), q ≠ v → v.1 ∈ (A ∪ B).erase q.1 := fun v hv => Finset.mem_erase.2 ⟨fun e => hv (Subtype.ext e.symm), v.2⟩
      rcases meet hc (m a hq.1) (m b hq.2.1) (m d hq.2.2) ⟨ab.2, ad.2, bd.2⟩ with k | k | k
      exacts [⟨a, by simp, k⟩, ⟨b, by simp, k⟩, ⟨d, by simp, k⟩]
  have cd : ∀ S : Finset V, (S.subtype (· ∈ A ∪ B)).card ≤ S.card := fun S => by rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
  refine absurd (hC (only x (A ∪ B)) ((A ∪ ends p).subtype (· ∈ A ∪ B)) ((B ∪ ends p).subtype (· ∈ A ∪ B)) crit
    (by rw [Fintype.card_coe]; exact (Finset.card_union_le _ _).trans h.sum)
    ⟨fun v => (Finset.mem_union.1 v.2).imp (fun k => Finset.mem_subtype.2 (Finset.mem_union_left _ k)) fun k => Finset.mem_subtype.2 (Finset.mem_union_left _ k),
      by obtain ⟨v, hv⟩ := hs _ sA cA; exact ⟨v, fun k => hv (Finset.mem_subtype.1 k)⟩, by obtain ⟨v, hv⟩ := hs _ sB cB; exact ⟨v, fun k => hv (Finset.mem_subtype.1 k)⟩, fun a b o => by
        simp only [Finset.mem_subtype]
        have o : Orth x a.1 b.1 := o.2
        have key : ∀ {a b}, a ∈ A → b ∈ B → Orth x a b → a ∈ A ∪ ends p ∧ b ∈ A ∪ ends p ∨ a ∈ B ∪ ends p ∧ b ∈ B ∪ ends p := fun ha hb o => by
          rcases crossing F ha hb o (hX _ ha _ hb) with ⟨i, e, -⟩ | ⟨i, e, -⟩
          · exact Or.inr ⟨e ▸ Finset.mem_union_right _ (mem_ends i), Finset.mem_union_left _ hb⟩
          · exact Or.inl ⟨Finset.mem_union_left _ ha, e ▸ Finset.mem_union_right _ (mem_ends i)⟩
        rcases Finset.mem_union.1 a.2 with ha | ha <;> rcases Finset.mem_union.1 b.2 with hb | hb
        · exact Or.inl ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb⟩
        · exact key ha hb o
        · exact (key hb ha (orth_symm o)).imp And.symm And.symm
        · exact Or.inr ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb⟩⟩ ((cd _).trans cA) ((cd _).trans cB)) (not_le.2 (lt_of_le_of_lt ?_ (Nat.lt_succ_of_le (ends_card (p := p)))))
  refine (Finset.card_le_card (t := (ends p).subtype (· ∈ A ∪ B)) fun v hv => ?_).trans (cd _)
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hv
  refine Finset.mem_subtype.2 ?_
  rcases Finset.mem_union.1 (Finset.mem_subtype.1 h1) with k | k
  · rcases Finset.mem_union.1 (Finset.mem_subtype.1 h2) with k' | k'
    exacts [(not_both h k k').elim, k']
  · exact k

/-- All three terminals on the side `A` of at most 15 rays: impossible. -/
theorem one_sided (h20 : ThreeLoose.ZeroNeeds 20) (h00 : OneCut.ZeroZeroNeeds 20) (hE : EqualBits) (hM2 : MarksTwo) (hM3 : MarksThree) (h : Setup x A B) (F : Fan x A B 3 p y z)
    (hX : ∀ a ∈ A, ∀ b ∈ B, ¬Extra x A B a b) (hp : ∀ i, p i ∈ A) (inj : Function.Injective p) (cA : A.card ≤ 15) : False := by
  have hx := h.rays
  have eA : A ∪ ends p = A := Finset.union_eq_left.2 fun v hv => by obtain ⟨i, rfl⟩ := of_ends hv; exact hp i
  have pB : ∀ i, p i ∉ B := fun i k => not_both h (hp i) k
  have yz : ∀ i, y i ∈ B ∧ z i ∈ B := fun i => (F.side i).elim (fun s => s.2) fun s => (pB i s.1).elim
  have cB : (B ∪ ends p).card ≤ 19 := (Finset.card_union_le _ _).trans (by have := ends_card (p := p); have := h.cB; omega)
  have m : ∀ i, p i ∈ B ∪ ends p := fun i => Finset.mem_union_right _ (mem_ends i)
  have p01 : p 0 ≠ p 1 := inj.ne (by decide)
  have p02 : p 0 ≠ p 2 := inj.ne (by decide)
  have p12 : p 1 ≠ p 2 := inj.ne (by decide)
  have hd : Apart3 x A (B ∪ ends p) (p 0) (p 1) (p 2) := fun c d hc hd k => by
    obtain ⟨a, ha, b, hb, e, -⟩ := glue h F (c := c) (d := d) (by rwa [eA]) hd (by intro i; fin_cases i; exacts [k.1, k.2.1, k.2.2])
    exact hX a ha b hb e
  have o01 : ¬Orth x (p 0) (p 1) := three_orth h20 h00 hE hx cA cB (hp 0) (hp 1) (hp 2) (m 0) (m 1) (m 2) hd
  have o02 : ¬Orth x (p 0) (p 2) := three_orth h20 h00 hE hx cA cB (hp 0) (hp 2) (hp 1) (m 0) (m 2) (m 1) (fun c d hc hd' k => hd c d hc hd' ⟨k.1, k.2.2, k.2.1⟩)
  have o12 : ¬Orth x (p 1) (p 2) := three_orth h20 h00 hE hx cA cB (hp 1) (hp 2) (hp 0) (m 1) (m 2) (m 0) (fun c d hc hd' k => hd c d hc hd' ⟨k.2.2, k.1, k.2.1⟩)
  have eq : ∀ d, IsColouring x (B ∪ ends p : Finset V) d → (p 0 ∈ d ↔ p 1 ∈ d) ∧ (p 1 ∈ d ↔ p 2 ∈ d) := fun d => three_apart h20 h00 hE hM3 hx cA cB (hp 0) (hp 1) (hp 2) (m 0) (m 1) (m 2) p01 p02 p12 o01 o02 o12
    (fun w hw e0 e1 e2 => by
      have hn : w ∉ ends p := fun k => by obtain ⟨i, rfl⟩ := of_ends k; fin_cases i; exacts [e0 rfl, e1 rfl, e2 rfl]
      have h1 := covered_side h F hw hn
      have h2 := degree_side h F hw hn (hX w hw)
      rw [eA] at h1 h2
      exact ⟨h1, h2⟩) hd
  have nb : ∀ i, ∀ w ∈ B, Orth x (p i) w → w = y i ∨ w = z i := fun i w hw o => by
    rcases crossing F (hp i) hw o (hX _ (hp i) w hw) with ⟨j, e, k⟩ | ⟨j, e, -⟩
    · rwa [← inj e] at k
    · exact (pB j (e ▸ hw)).elim
  refine two_copies hE hM2 h20 hx h.cB (pB 0) (pB 1) p01 o01 (yz 0).1 (yz 0).2 (yz 1).1 (yz 1).2 (F.base 0) (F.base 1) (nb 0) (nb 1) fun c hc => ?_
  have e : insert (p 2) (insert (p 0) (insert (p 1) B)) = B ∪ ends p := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro (rfl | rfl | rfl | k)
      exacts [Or.inr (mem_ends 2), Or.inr (mem_ends 0), Or.inr (mem_ends 1), Or.inl k]
    · rintro (k | k)
      · tauto
      · obtain ⟨i, rfl⟩ := of_ends k
        fin_cases i <;> tauto
  obtain ⟨d, h1, h2, -⟩ := restore hx (v := p 2) (by simp [p02.symm, p12.symm, pB 2]) (F.base 2) (by simp [(yz 2).1]) (by simp [(yz 2).2]) (fun w hw o => by
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | rfl | hw
    exacts [(o02 (orth_symm o)).elim, (o12 (orth_symm o)).elim, nb 2 w hw o]) hc
  rw [e] at h1
  rw [← h2 (p 0) (by simp), ← h2 (p 1) (by simp)]
  exact (eq d h1).1

/-- **Three crossing bases need an extra** (section 5). -/
theorem three_bases (I : CutInputs) (h : Setup x A B) (F : Fan x A B 3 p y z) : ∃ a ∈ A, ∃ b ∈ B, Extra x A B a b := by
  by_contra hX
  push Not at hX
  have h20 := zero20 I.searches
  have h00 := zeros20 I.searches
  have hx := h.rays
  have c1 := card_side h F
  have c2 := card_side h.swap F.swap
  have c3 := ends_split h F
  have c4 := ends_card (p := p)
  have hA := h.cA
  have hB := h.cB
  have hAB := h.sum
  have m : ∀ (S : Finset V) i, p i ∈ S ∪ ends p := fun S i => Finset.mem_union_right _ (mem_ends i)
  by_cases inj : Function.Injective p
  · have e3 : (ends p).card = 3 := by rw [ends, Finset.card_image_of_injective _ inj]; simp
    by_cases k1 : (A ∪ ends p).card ≤ 18
    · by_cases k2 : (B ∪ ends p).card ≤ 18
      · exact small_sides h20 I.common h F hX k1 k2
      · have : (ends p).filter (· ∈ A) = ends p := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        exact one_sided h20 h00 I.equal I.two I.marks h F hX (fun i => (Finset.mem_filter.1 (this.symm ▸ mem_ends i)).2) inj (by omega)
    · have : (ends p).filter (· ∈ B) = ends p := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      refine one_sided h20 h00 I.equal I.two I.marks h.swap F.swap (fun b hb a ha k => hX a ha b hb ⟨orth_symm k.1, fun ⟨w, hw, k1, k2⟩ => k.2 ⟨w, by rwa [Finset.union_comm], k2, k1⟩⟩)
        (fun i => (Finset.mem_filter.1 (this.symm ▸ mem_ends i)).2) inj (by omega)
  · have : ∃ i j, ∀ l, p l = p i ∨ p l = p j := by
      simp only [Function.Injective, not_forall] at inj
      obtain ⟨i, j, e, ij⟩ := inj
      have : ∃ k, ∀ l, l = i ∨ l = j ∨ l = k := by clear e; revert i j; decide
      obtain ⟨k, hk⟩ := this
      refine ⟨i, k, fun l => ?_⟩
      rcases hk l with rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inl e.symm, Or.inr rfl]
    obtain ⟨i, j, hij⟩ := this
    have hE : (ends p).card ≤ 2 := (Finset.card_le_card (t := {p i, p j}) fun v hv => by
      obtain ⟨l, rfl⟩ := of_ends hv
      simpa using hij l).trans Finset.card_le_two
    obtain ⟨c, hc, c5, c6⟩ := two_zero h20 h00 hx (S := A ∪ ends p) (by omega) (m A i) (m A j)
    obtain ⟨d, hd, d5, d6⟩ := two_zero h20 h00 hx (S := B ∪ ends p) (by omega) (m B i) (m B j)
    obtain ⟨a, ha, b, hb, k, -⟩ := glue h F hc hd fun l => by rcases hij l with e | e <;> rw [e] <;> tauto
    exact hX a ha b hb k

end BalancedCuts
