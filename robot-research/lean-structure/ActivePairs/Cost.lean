import ActivePairs.Main
import CommonMate.Private

/-!
# The cost of two low pairs in a whole system (math-model 056aa, section 4)

General theorems first: any Kochen-Specker system, any ray `o`, any multiplicities.  Then twelve bases with `o` in three of them.
Inequality (4) of the text is `CommonMate.low_contact`.
-/

open scoped InnerProductSpace
open Classical BowTies TwoThreefold CommonMate
open TriangleRules hiding sg sg_sq sg_ne
open QuadrantSwitches (ks_cannotBeZero)

namespace ActivePairs

variable {V : Type} [Fintype V] {x : V → E} {o u v s y : V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

lemma cut (hx : IsRays x) : Cutting.IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
lemma rays_of (h : IsKS x) : IsRays x := ⟨h.ne_zero, h.not_parallel⟩

lemma mem_off {t : Finset V} : t ∈ off x o ↔ t ∈ bases G ∧ o ∉ t := by simp [off]

lemma off_base : ∀ t ∈ off x o, Exchange.IsBase x t ∧ o ∉ t := fun t ht =>
  ⟨SimpleGraph.mem_cliqueFinset_iff.1 (mem_off.1 ht).1, (mem_off.1 ht).2⟩

/-- The bases that miss `o` forbid `o` at one. -/
lemma off_forces (h : IsKS x) (o : V) : Cutting.Forces x (off x o) o := by
  intro c hc ho
  obtain ⟨t, ht, h1⟩ := unc h c (fun v hv w hw a => hc v hv w hw a.ne a.2)
  exact ⟨t, mem_off.2 ⟨ht, fun h => h1 o h ho⟩, h1⟩

lemma off_card (o : V) : (off x o).card + mul G o = (bases G).card := by
  have := Finset.card_filter_add_card_filter_not (s := bases G) (fun s => o ∈ s)
  have e : mul G o = ((bases G).filter fun s => o ∈ s).card := rfl
  have e' : (off x o).card = ((bases G).filter fun s => ¬o ∈ s).card := by unfold off; congr 1
  omega

lemma act_inner (hx : IsRays x) (n : u ≠ o) : ⟪x o, x u⟫_ℝ ≠ 0 ↔ Act G o u := by
  rw [act_iff hx]; exact ⟨fun h => ⟨n, h⟩, fun h => h.2⟩

lemma ne_of_off {t : Finset V} (ht : t ∈ off x o) (hu : u ∈ t) : u ≠ o := fun e => (mem_off.1 ht).2 (e ▸ hu)

/-- The contacts here are those of `CommonMate`. -/
lemma linked_iff (hx : IsRays x) : Linked x o (off x o) u s ↔ Contact G o u s := by
  constructor
  · rintro ⟨A, hA, B, hB, h⟩
    exact ⟨(adj_iff hx).2 h.orth, (act_inner hx (ne_of_off hA h.memA)).1 h.actA, (act_inner hx (ne_of_off hB h.memB)).1 h.actB,
      A, (mem_off.1 hA).1, B, (mem_off.1 hB).1, (mem_off.1 hA).2, (mem_off.1 hB).2, h.memA, h.memB, h.disj⟩
  · rintro ⟨a, au, as, A, hA, B, hB, oA, oB, uA, sB, d⟩
    exact ⟨A, mem_off.2 ⟨hA, oA⟩, B, mem_off.2 ⟨hB, oB⟩, d, uA, sB, (act_inner hx au.1).2 au, (act_inner hx as.1).2 as, a.2⟩

lemma deg_contactDeg (hx : IsRays x) : deg x o (off x o) u = contactDeg G o u := by
  unfold deg contactDeg
  congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, linked_iff hx]
  exact ⟨fun h => h.2, fun h => ⟨linked_rays (linked_symm ((linked_iff hx).2 h)), h⟩⟩

/-- Bases through `a` that miss `b` against bases through `b` that miss `a`: each such pair of bases supplies the contact. -/
lemma supply (hx : IsRays x) (h : Linked x o (off x o) u s) {A B : Finset V} (hA : A ∈ bases G) (uA : u ∈ A) (sA : s ∉ A) (hB : B ∈ bases G)
    (sB : s ∈ B) (uB : u ∉ B) : A ∈ off x o ∧ B ∈ off x o ∧ NineRequired.Contact x o A B u s := by
  obtain ⟨a, au, as, -⟩ := (linked_iff hx).1 h
  have miss : ∀ {w} {t : Finset V}, Act G o w → t ∈ bases G → w ∈ t → o ∉ t := fun aw ht hw ho =>
    aw.2 ((mem_bases.1 ht).1 o ho _ hw aw.1.symm)
  exact ⟨mem_off.2 ⟨hA, miss au hA uA⟩, mem_off.2 ⟨hB, miss as hB sB⟩,
    NineRequired.disj_of_orth (cut hx) (SimpleGraph.mem_cliqueFinset_iff.1 hA) (SimpleGraph.mem_cliqueFinset_iff.1 hB) uA sB uB sA a.2,
    uA, sB, (act_inner hx au.1).2 au, (act_inner hx as.1).2 as, a.2⟩

lemma cost_pos (hx : IsRays x) (h : Linked x o (off x o) u s) : 1 ≤ cost G u s := by
  obtain ⟨a, -, -, A, hA, B, hB, -, -, uA, sB, d⟩ := (linked_iff hx).1 h
  rw [cost_eq (sq hx) a]
  exact Finset.card_pos.2 ⟨B, Finset.mem_filter.2 ⟨hB, sB, Finset.disjoint_left.1 d uA⟩⟩

/-- The pairs of bases that supply the contact `e`. -/
noncomputable def suppliers (x : V → E) (o : V) (e : Sym2 V) : Finset (Finset (Finset V)) :=
  ((off x o).powersetCard 2).filter fun P => ∃ A B a b, P = {A, B} ∧ e = s(a, b) ∧ NineRequired.Contact x o A B a b

/-- **How often a contact is supplied**: at least `c(u, s) c(s, u)` times (exactly, in fact). -/
lemma suppliers_card (hx : IsRays x) (h : Linked x o (off x o) u s) : cost G u s * cost G s u ≤ (suppliers x o s(u, s)).card := by
  obtain ⟨a, -⟩ := (linked_iff hx).1 h
  rw [cost_eq (sq hx) a, cost_eq (sq hx) a.symm, mul_comm, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => {p.1, p.2}) (fun p hp => ?_) fun p hp q hq e => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 h1
    obtain ⟨b1, b2, b3⟩ := Finset.mem_filter.1 h2
    obtain ⟨c1, c2, c3⟩ := supply hx h a1 a2 a3 b1 b2 b3
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨by simp [Finset.insert_subset_iff, c1, c2], Finset.card_pair ?_⟩, _, _, _, _, rfl, rfl, c3⟩
    rintro e; exact b3 (e ▸ a2)
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    obtain ⟨k1, k2⟩ := Finset.mem_product.1 hq
    obtain ⟨-, a2, a3⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, b2, b3⟩ := Finset.mem_filter.1 h2
    obtain ⟨-, c2, c3⟩ := Finset.mem_filter.1 k1
    obtain ⟨-, d2, d3⟩ := Finset.mem_filter.1 k2
    simp only at e
    have m1 : p.1 ∈ ({q.1, q.2} : Finset (Finset V)) := e ▸ by simp
    have m2 : p.2 ∈ ({q.1, q.2} : Finset (Finset V)) := e ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    exact Prod.ext (m1.resolve_right fun e => d3 (e ▸ a2)) (m2.resolve_left fun e => c3 (e ▸ b2))

/-- **Inequality (3), general form**: contacts, missing contacts, repeated contacts and crossing pairs fit into the pairs of bases. -/
theorem count (hx : IsRays x) (o : V) :
    (contacts x o (off x o)).card + (gaps x o).card + surplus x o + (crossing x o).card ≤ (off x o).card.choose 2 := by
  have one : ∀ e ∈ contacts x o (off x o), 1 + ∑ p ∈ (Finset.univ.filter fun p : V × V => Linked x o (off x o) p.1 p.2) with s(p.1, p.2) = e,
      (cost G p.1 p.2 - 1) ≤ (suppliers x o e).card := by
    intro e he
    obtain ⟨u, s, rfl, h⟩ := exists_ends he
    have ne := linked_ne h
    have sub : ((Finset.univ.filter fun p : V × V => Linked x o (off x o) p.1 p.2).filter fun p => s(p.1, p.2) = s(u, s)) ⊆ {(u, s), (s, u)} := by
      intro p hp
      rcases Sym2.eq_iff.1 (Finset.mem_filter.1 hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_insert.2 (Or.inl (Prod.ext h1 h2))
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Prod.ext h1 h2)))
    have a := Finset.sum_le_sum_of_subset (f := fun p : V × V => cost G p.1 p.2 - 1) sub
    rw [Finset.sum_pair (fun h => ne (Prod.ext_iff.1 h).1)] at a
    have b := suppliers_card hx h
    have c := cost_pos hx h
    have d := cost_pos hx (linked_symm h)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le c
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le d
    have : 1 + i + j ≤ cost G u s * cost G s u := by rw [hi, hj]; nlinarith [Nat.zero_le (i * j)]
    simp only at a
    omega
  have dis : Set.PairwiseDisjoint (contacts x o (off x o) : Set (Sym2 V)) (suppliers x o) := by
    intro e _ e' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨hP, A, B, a, b, rfl, rfl, c⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, A', B', a', b', e2, rfl, c'⟩ := Finset.mem_filter.1 h2
    have hA := (off_base A ((Finset.mem_powersetCard.1 hP).1 (by simp))).1
    have hB := (off_base B ((Finset.mem_powersetCard.1 hP).1 (by simp))).1
    have m1 : A' ∈ ({A, B} : Finset (Finset V)) := e2 ▸ by simp
    have m2 : B' ∈ ({A, B} : Finset (Finset V)) := e2 ▸ by simp
    have ne : A' ≠ B' := by rintro rfl; exact Finset.disjoint_left.1 c'.disj c'.memA c'.memA
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
    · exact ne rfl
    · obtain ⟨rfl, rfl⟩ := NineRequired.contact_unique (cut hx) hA hB c c'
      exact hne rfl
    · obtain ⟨rfl, rfl⟩ := NineRequired.contact_unique (cut hx) hA hB c
        ⟨c'.disj.symm, c'.memB, c'.memA, c'.actB, c'.actA, by rw [real_inner_comm]; exact c'.orth⟩
      exact hne Sym2.eq_swap
    · exact ne rfl
  have total := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise_of_maps_to (fun p hp => mem_contacts.2 (Finset.mem_filter.1 hp).2), ← Finset.card_biUnion dis,
    Finset.sum_const, smul_eq_mul, mul_one] at total
  have d1 : Disjoint ((contacts x o (off x o)).biUnion (suppliers x o)) (gaps x o) := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨e, -, h1⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨-, A, B, a, b, rfl, -, c⟩ := Finset.mem_filter.1 h1
    exact (Finset.mem_filter.1 h2).2.2 ⟨A, by simp, B, by simp, a, b, c⟩
  have d2 : Disjoint ((contacts x o (off x o)).biUnion (suppliers x o) ∪ gaps x o) (crossing x o) := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    refine (Finset.mem_filter.1 h2).2 ?_
    rcases Finset.mem_union.1 h1 with h1 | h1
    · obtain ⟨e, -, h1⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨-, A, B, a, b, rfl, -, c⟩ := Finset.mem_filter.1 h1
      intro A' hA' B' hB' ne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA' hB'
      rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl
      exacts [absurd rfl ne, c.disj, c.disj.symm, absurd rfl ne]
    · exact (Finset.mem_filter.1 h1).2.1
  have sub : (contacts x o (off x o)).biUnion (suppliers x o) ∪ gaps x o ∪ crossing x o ⊆ (off x o).powersetCard 2 := by
    refine Finset.union_subset (Finset.union_subset (Finset.biUnion_subset.2 fun e _ => ?_) ?_) ?_ <;> exact Finset.filter_subset _ _
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, Finset.card_powersetCard] at this
  unfold surplus
  omega

/-- The missing contacts of the base `F`. -/
noncomputable def missing (x : V → E) (o : V) (F : Finset V) : Finset (Finset (Finset V)) := (gaps x o).filter fun P => F ∈ P

/-- **One low pair**: an endpoint `u` of contact degree one, its partner `s`; the base has at least `3 - (c(u, s) - 1)` missing contacts. -/
theorem missing_ge (h : IsKS x) {F : Finset V} (hF : F ∈ lowPairs x o (off x o)) :
    ∃ u ∈ F, ⟪x o, x u⟫_ℝ ≠ 0 ∧ ∃ s, Linked x o (off x o) u s ∧ 4 ≤ (missing x o F).card + cost G u s := by
  have hx := rays_of h
  obtain ⟨h1, u, uF, iu, du⟩ := Finset.mem_filter.1 hF
  obtain ⟨Fo, y, yF, oy⟩ := Finset.mem_filter.1 h1
  obtain ⟨Fb, oF⟩ := mem_off.1 Fo
  have au := (act_inner hx (ne_of_off Fo uF)).1 iu
  have oy : (G).Adj o y := (adj_iff hx).2 oy
  have uy : u ≠ y := by rintro rfl; exact au.2 oy
  obtain ⟨v, rfl, ay, av', yv⟩ := mem_pair Fb uF yF uy
  have av : Act G o v := ⟨ne_of_off Fo (by simp), fun a => oF (close (sq hx) Fb (y := y) (z := v) (by simp) (by simp) yv.ne oy a)⟩
  have hB : ({v, y, u} : Finset V) ∈ bases G := by
    have : ({v, y, u} : Finset V) = {u, y, v} := by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]; exact Fb
  have low := low_contact h hB oy au av (by rw [← deg_contactDeg hx]; exact du.le)
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 du
  have ls : ∀ q, Linked x o (off x o) u q → q = s := fun q hq => Finset.mem_singleton.1 (hs ▸ Finset.mem_filter.2 ⟨linked_rays (linked_symm hq), hq⟩)
  have l : Linked x o (off x o) u s := (Finset.mem_filter.1 (hs.symm ▸ Finset.mem_singleton_self s : s ∈ (rays (off x o)).filter _)).2
  refine ⟨u, uF, iu, s, l, ?_⟩
  set F : Finset V := {u, y, v} with hFd
  -- the other bases that miss `o`
  let X1 := (bases G).filter (fun t => v ∈ t) |>.erase F
  let X2 := (touched G v).filter fun t => v ∉ t ∧ o ∉ t
  let X3 := (bases G).filter fun t => s ∈ t ∧ u ∉ t
  let Z := ((off x o).erase F).filter fun t => ({F, t} : Finset (Finset V)) ∈ gaps x o
  have cover : (off x o).erase F ⊆ X1 ∪ X2 ∪ X3 ∪ Z := by
    intro t ht
    obtain ⟨tF, tO⟩ := Finset.mem_erase.1 ht
    obtain ⟨tb, ot⟩ := mem_off.1 tO
    simp only [Finset.mem_union, or_assoc]
    by_cases k1 : v ∈ t
    · exact Or.inl (Finset.mem_erase.2 ⟨tF, Finset.mem_filter.2 ⟨tb, k1⟩⟩)
    by_cases k2 : ∃ q ∈ t, (G).Adj v q
    · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨mem_touched.2 ⟨tb, k2⟩, k1, ot⟩))
    by_cases k3 : s ∈ t ∧ u ∉ t
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.2 ⟨tb, k3⟩)))
    refine Or.inr (Or.inr (Or.inr (Finset.mem_filter.2 ⟨ht, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
      ⟨by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨Fo, tO⟩, Finset.card_pair (Ne.symm tF)⟩, ?_, ?_⟩⟩)))
    · have ut : u ∉ t := fun q => k2 ⟨u, q, av'.symm⟩
      have yt : y ∉ t := fun q => k2 ⟨y, q, yv.symm⟩
      have dF : Disjoint F t := by
        rw [Finset.disjoint_left]; intro z z1 z2
        simp only [hFd, Finset.mem_insert, Finset.mem_singleton] at z1
        rcases z1 with rfl | rfl | rfl
        exacts [ut z2, yt z2, k1 z2]
      intro A hA B hB ne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      exacts [absurd rfl ne, dF, dF.symm, absurd rfl ne]
    · have key : ∀ a b, ¬NineRequired.Contact x o F t a b := by
        intro a b c
        have ma := c.memA
        simp only [hFd, Finset.mem_insert, Finset.mem_singleton] at ma
        rcases ma with rfl | rfl | rfl
        · have := ls b ⟨F, Fo, t, tO, c⟩
          subst this
          exact k3 ⟨c.memB, Finset.disjoint_left.1 c.disj uF⟩
        · exact c.actA oy.2
        · exact k2 ⟨b, c.memB, (adj_iff hx).2 c.orth⟩
      rintro ⟨A, hA, B, hB, a, b, c⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact Finset.disjoint_left.1 c.disj c.memA c.memA
      · exact key a b c
      · exact key b a ⟨c.disj.symm, c.memB, c.memA, c.actB, c.actA, by rw [real_inner_comm]; exact c.orth⟩
      · exact Finset.disjoint_left.1 c.disj c.memA c.memA
  have c0 := Finset.card_le_card cover
  have c1 := (Finset.card_union_le (X1 ∪ X2 ∪ X3) Z).trans (Nat.add_le_add_right (Finset.card_union_le (X1 ∪ X2) X3) _)
  have c2 := Finset.card_union_le X1 X2
  rw [Finset.card_erase_of_mem Fo] at c0
  have e1 : X1.card + 1 = mul G v := Finset.card_erase_add_one (Finset.mem_filter.2 ⟨Fb, by simp [hFd]⟩)
  have e2 : X2.card + (if Together G o y then 1 else 0) ≤ load G v := by
    rw [load_eq (sq hx) v]
    split_ifs with t
    · obtain ⟨t, ht, ot, yt⟩ := t
      have vt : v ∉ t := fun q => av.2 ((mem_bases.1 ht).1 o ot v q av.1.symm)
      have : t ∉ X2 := fun q => (Finset.mem_filter.1 q).2.2 ot
      rw [← Finset.card_insert_of_notMem this]
      refine Finset.card_le_card fun q hq => ?_
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Finset.mem_filter.2 ⟨mem_touched.2 ⟨ht, y, yt, yv.symm⟩, vt⟩
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.1⟩
    · exact Finset.card_le_card fun q hq => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.1⟩
  have e3 : X3.card = cost G u s := (cost_eq (sq hx) ((linked_iff hx).1 l).1).symm
  have e4 : Z.card ≤ (missing x o F).card := by
    refine Finset.card_le_card_of_injOn (fun t => {F, t}) (fun t ht => ?_) fun t ht t' ht' e => ?_
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).2, by simp⟩
    · have m : t ∈ ({F, t'} : Finset (Finset V)) := by rw [← show ({F, t} : Finset (Finset V)) = {F, t'} from e]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at m
      exact m.resolve_left (Finset.mem_erase.1 (Finset.mem_filter.1 ht).1).1
  have e5 := off_card (x := x) o
  have e6 := Finset.card_pos.2 ⟨F, Fo⟩
  omega

/-- **Two low pairs cost five** (first part of (5)), for every Kochen-Specker system, every ray `o` and any multiplicities. -/
theorem two_cost (h : IsKS x) (h2 : 2 ≤ (lowPairs x o (off x o)).card) : 5 ≤ (gaps x o).card + surplus x o := by
  have hx := rays_of h
  obtain ⟨F₁, h1, F₂, h2, ne⟩ := Finset.one_lt_card.1 h2
  obtain ⟨u₁, a1, a2, s₁, l1, m1⟩ := missing_ge h h1
  obtain ⟨u₂, b1, b2, s₂, l2, m2⟩ := missing_ge h h2
  obtain ⟨f1, t1⟩ := Finset.mem_filter.1 (lowPairs_sub h1)
  obtain ⟨f2, t2⟩ := Finset.mem_filter.1 (lowPairs_sub h2)
  have un : u₁ ≠ u₂ := by
    rintro rfl
    exact a2 (NineRequired.touched_share (cut hx) (off_base _ f1).1 (off_base _ f2).1 (off_base _ f1).2 (off_base _ f2).2 t1 t2 ne a1 b1)
  have k1 : cost G u₁ s₁ - 1 + (cost G u₂ s₂ - 1) ≤ surplus x o := by
    have : ({(u₁, s₁), (u₂, s₂)} : Finset (V × V)) ⊆ Finset.univ.filter (fun p : V × V => Linked x o (off x o) p.1 p.2) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, l1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, l2⟩]
    have := Finset.sum_le_sum_of_subset (f := fun p : V × V => cost G p.1 p.2 - 1) this
    rwa [Finset.sum_pair (fun h => un (Prod.ext_iff.1 h).1)] at this
  have k2 := Finset.card_union_add_card_inter (missing x o F₁) (missing x o F₂)
  have k3 : (missing x o F₁ ∩ missing x o F₂).card ≤ 1 := by
    refine Finset.card_le_one.2 ?_
    have : ∀ P ∈ missing x o F₁ ∩ missing x o F₂, P = {F₁, F₂} := fun P hP => by
      obtain ⟨p1, p2⟩ := Finset.mem_inter.1 hP
      obtain ⟨p3, p4⟩ := Finset.mem_filter.1 p1
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨p4, (Finset.mem_filter.1 p2).2⟩
      · rw [(Finset.mem_powersetCard.1 (Finset.mem_filter.1 p3).1).2, Finset.card_pair ne]
    exact fun P hP Q hQ => (this P hP).trans (this Q hQ).symm
  have k4 : (missing x o F₁ ∪ missing x o F₂).card ≤ (gaps x o).card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have := cost_pos hx l1; have := cost_pos hx l2
  omega

/-- **The number `b` of pair contexts is `k(o)`.** -/
theorem pairs_card (hx : IsRays x) (o : V) : (pairs x o (off x o)).card = load G o := by
  rw [load_eq (sq hx) o]
  congr 1; ext t
  simp only [pairs, Finset.mem_filter, mem_off, mem_touched, NineRequired.Touched]
  constructor
  · rintro ⟨⟨h1, h2⟩, a, h3, h4⟩; exact ⟨⟨h1, a, h3, (adj_iff hx).2 h4⟩, h2⟩
  · rintro ⟨⟨h1, a, h3, h4⟩, h2⟩; exact ⟨⟨h1, h2⟩, a, h3, h4.2⟩

end ActivePairs
