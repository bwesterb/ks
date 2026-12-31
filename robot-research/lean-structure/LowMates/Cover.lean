import LowMates.Extend

/-! # A least list of right angles that forbids `u = 0` (math-model 051k, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide ClosedNeighbourhood

namespace LowMates

variable {V : Type} {x : V → E} {u a b w : V} {S W c : Set V} {G : SimpleGraph V}

/-! ### Listed bases as triples -/

theorem listed_mk {a b d : V} (ab : Orth x a b) (ad : Orth x a d) (bd : Orth x b d)
    (h : (a = u ∨ b = u ∨ d = u) ∨ (a ∈ rest x u ∧ b ∈ rest x u ∧ d ∈ rest x u) ∨ Doubly x u a ∨ Doubly x u b ∨ Doubly x u d) :
    Listed x u ![a, b, d] := by
  refine ⟨isBase_of ab ad bd, ?_⟩
  rcases h with (h | h | h) | h | h | h | h
  · exact Or.inl ⟨0, h⟩
  · exact Or.inl ⟨1, h⟩
  · exact Or.inl ⟨2, h⟩
  · exact Or.inr (Or.inl fun i => by fin_cases i; exacts [h.1, h.2.1, h.2.2])
  · exact Or.inr (Or.inr ⟨0, h⟩)
  · exact Or.inr (Or.inr ⟨1, h⟩)
  · exact Or.inr (Or.inr ⟨2, h⟩)

theorem Solves.hit (h : Solves x u G ∅ c) {a b d : V} (ab : Orth x a b) (ad : Orth x a d) (bd : Orth x b d)
    (hl : (a = u ∨ b = u ∨ d = u) ∨ (a ∈ rest x u ∧ b ∈ rest x u ∧ d ∈ rest x u) ∨ Doubly x u a ∨ Doubly x u b ∨ Doubly x u d) :
    a ∈ c ∨ b ∈ c ∨ d ∈ c := by
  obtain ⟨i, hi⟩ := h.meets _ (listed_mk ab ad bd hl) fun _ => id
  fin_cases i
  exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]

theorem Listed.required {T : Fin 3 → V} (h : Listed x u T) {i j : Fin 3} (hij : i ≠ j) : Required x u (T i) (T j) :=
  Or.inl ⟨T, h, i, j, hij, rfl, rfl⟩

theorem Required.orth (h : Required x u a b) : Orth x a b := by
  rcases h with ⟨T, hT, i, j, hij, rfl, rfl⟩ | h
  exacts [hT.1 i j hij, h.2.2.2]

theorem Required.symm (h : Required x u a b) : Required x u b a := by
  rcases h with ⟨T, hT, i, j, hij, rfl, rfl⟩ | h
  exacts [Or.inl ⟨T, hT, j, i, hij.symm, rfl, rfl⟩, Or.inr ⟨h.1, h.2.2.1, h.2.1, orth_symm h.2.2.2⟩]

/-! ### Section 1: the listed bases are enough -/

/-- **With mates of degree at most four, all right angles and the listed bases already describe `u = 0`** ("this handles every
basis").  The second bases at a mate whose partner is not shared are not needed. -/
theorem zero_of_solves [Finite V] (hx : IsRays x) (hd : MatesAtMost x u 4) (h : Solves x u G ∅ c) (hG : ∀ a b, Orth x a b → G.Adj a b) :
    ∃ c', IsColouring x Set.univ c' ∧ u ∉ c' ∧ c' ∩ rest x u = c ∩ rest x u := by
  classical
  have ind : ∀ {a b}, a ∈ c → b ∈ c → ¬Orth x a b := fun ha hb o => h.indep _ ha _ hb (hG _ _ o)
  refine (extends_iff hx (S := c ∩ rest x u) (col_mk (fun _ h => h.2) (fun a ha b hb => ind ha.1 hb.1)
    fun a b d ha hb hd ab ad bd => ?_)).2 fun a b m => ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · exact (h.hit ab ad bd (Or.inr (Or.inl ⟨ha, hb, hd⟩))).imp (fun k => ⟨k, ha⟩) (Or.imp (fun k => ⟨k, hb⟩) fun k => ⟨k, hd⟩)
  · obtain ⟨⟨w, hw, o⟩, ⟨w', hw', o'⟩⟩ := k
    rcases h.hit m.left m.right m.orth (Or.inl (Or.inl rfl)) with k | k | k
    exacts [h.zero k, ind k hw.1 o, ind k hw'.1 o']
  · have key : ∀ {a b}, Mates x u a b → Needed x u (c ∩ rest x u) a → Needed x u (c ∩ rest x u) b → a ∈ c := by
      rintro a b m ⟨p, q, pu, qu, ap, aq, pq, hp, hq⟩ ⟨p', q', pu', qu', ap', aq', pq', -, -⟩
      obtain ⟨p1, q1⟩ := second_base hx m pu qu ap aq pq
      rcases h.hit ap aq pq (Or.inr (Or.inr (Or.inl ⟨b, m, ⟨p, q, pu, qu, ap, aq, pq⟩, ⟨p', q', pu', qu', ap', aq', pq'⟩⟩))) with k | k | k
      exacts [k, absurd ⟨k, p1.1⟩ hp, absurd ⟨k, q1.1⟩ hq]
    exact ind (key m k.1 k.2) (key m.symm k.2 k.1) m.orth
  · obtain ⟨⟨w, hw, o⟩, p, q, pu, qu, ap, aq, pq, hp, hq⟩ := k
    obtain ⟨p1, q1⟩ := second_base hx m pu qu ap aq pq
    have nb : ∀ {w}, w ∈ contacts x u a → w ≠ b := by rintro w hw rfl; exact m.symm.not_rest hw.1
    have hs : (({u, b, w, p, q} : Finset V) : Set V) ⊆ horizontal x a := by
      intro t ht
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      exacts [orth_symm m.left, m.orth, o, ap, aq]
    have wp : w ≠ p := by rintro rfl; exact hp hw
    have wq : w ≠ q := by rintro rfl; exact hq hw
    have h5 : ({u, b, w, p, q} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_eq_three.2 ⟨w, p, q, wp, wq, hx.ne_of_orth pq, rfl⟩]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(nb ⟨hw.2, o⟩).symm, (nb p1).symm, (nb q1).symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(m.symm.ne_left hx).symm, Ne.symm hw.2.1, pu.symm, qu.symm⟩
    have := Set.ncard_le_ncard hs (Set.toFinite _)
    rw [Set.ncard_coe_finset, h5] at this
    have := hd a b m
    omega

/-- Conversely, a colouring with `u = 0` solves every set of right angles, also after deleting rays. -/
theorem solves_of_zero (hx : IsRays x) (hG : ∀ a b, G.Adj a b → Orth x a b) (hc : IsColouring x Wᶜ c) (hu : u ∉ c) :
    Solves x u G W c :=
  ⟨hu, fun _ hw h => hc.subset h hw, fun _ ha _ hb k => col_indep hx hc ha hb (hG _ _ k), fun T hT hW => hc.meets T hT.1 hW⟩

/-! ### Section 2 -/

/-- **A least list exists** for every system with the two assumptions (any number of rays). -/
theorem exists_cover [Finite V] (hx : IsRays x) (hd : MatesAtMost x u 4) (hu : LeastOne x u) : ∃ G, IsCover x u G := by
  classical
  let P : SimpleGraph V → Prop := fun G => (∀ a b, G.Adj a b → Orth x a b) ∧ (∀ a b, Required x u a b → G.Adj a b) ∧
    ∀ c, ¬Solves x u G ∅ c
  have h0 : P (orthGraph x) := by
    refine ⟨fun a b h => (orthGraph_adj.1 h).2, fun a b h => orthGraph_adj.2 ⟨hx.ne_of_orth h.orth, h.orth⟩, fun c hc => ?_⟩
    obtain ⟨c', h1, h2, -⟩ := zero_of_solves hx hd hc fun a b o => orthGraph_adj.2 ⟨hx.ne_of_orth o, o⟩
    exact h2 (hu.one c' h1)
  obtain ⟨G, hG⟩ := (Set.toFinite {G | P G}).exists_minimal ⟨_, h0⟩
  obtain ⟨g1, g2, g3⟩ := hG.prop
  refine ⟨G, g1, g2, g3, fun a b hab hr => ?_, fun w hw => ?_⟩
  · by_contra hn
    push Not at hn
    have hP : P (G.deleteEdges {s(a, b)}) := ⟨fun a b h => g1 a b (SimpleGraph.deleteEdges_adj.1 h).1, fun p q h =>
      SimpleGraph.deleteEdges_adj.2 ⟨g2 p q h, fun e => by
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hr h, hr h.symm]⟩, hn⟩
    have := hG.le_of_le hP (SimpleGraph.deleteEdges_le _) hab
    exact (SimpleGraph.deleteEdges_adj.1 this).2 rfl
  · exact hu.drop w hw

/-- A cover shows that `u` is forced to 1. -/
theorem IsCover.alwaysOne (hx : IsRays x) (h : IsCover x u G) : ForcedOne.AlwaysOne x u := fun c hc => by
  by_contra hu
  exact h.forces c (solves_of_zero hx h.sub (by rwa [Set.compl_empty]) hu)

theorem IsCover.solves_drop (hx : IsRays x) (h : IsCover x u G) (hw : w ≠ u) : ∃ c, Solves x u G {w} c := by
  obtain ⟨c, hc, hu⟩ := h.drop w hw
  exact ⟨c, solves_of_zero hx h.sub hc hu⟩

/-- **Every ray except `u` is in a listed base** ("every vertex of `R` is covered"). -/
theorem IsCover.covered (hx : IsRays x) (h : IsCover x u G) (hw : w ≠ u) : ∃ T, Listed x u T ∧ ∃ i, T i = w := by
  by_contra hn
  push Not at hn
  obtain ⟨c, hc⟩ := h.solves_drop hx hw
  exact h.forces c ⟨hc.zero, fun _ h => h.elim, hc.indep, fun T hT _ => hc.meets T hT (hn T hT)⟩

/-- **Every ray except `u` has at least three kept right angles.** -/
theorem IsCover.degree [Finite V] (hx : IsRays x) (h : IsCover x u G) (hw : w ≠ u) : 3 ≤ {v | G.Adj w v}.ncard := by
  classical
  by_contra hlt
  obtain ⟨T, hT, i, rfl⟩ := h.covered hx hw
  obtain ⟨j, k, ij, ik, jk, all⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
    clear * -; revert i; decide
  have adj : ∀ {T : Fin 3 → V}, Listed x u T → ∀ {i j}, i ≠ j → G.Adj (T i) (T j) := fun hT _ _ hij => h.required _ _ (hT.required hij)
  have hTn : T j ≠ T k := hx.ne_of_orth (hT.1 j k jk)
  have two : ∀ v, G.Adj (T i) v → v = T j ∨ v = T k := by
    intro v hv
    by_contra hv'
    push Not at hv'
    have hs : (({v, T j, T k} : Finset V) : Set V) ⊆ {v | G.Adj (T i) v} := by
      intro t ht
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      exacts [hv, adj hT ij, adj hT ik]
    have := Set.ncard_le_ncard hs (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_eq_three.2 ⟨v, T j, T k, hv'.1, hv'.2, hTn, rfl⟩] at this
    exact hlt this
  obtain ⟨c, hc⟩ := h.solves_drop hx hw
  have hci : T i ∉ c := hc.away _ rfl
  -- another listed base with `T i` consists of the same rays
  have same : ∀ T', Listed x u T' → (∃ l, T' l = T i) → (∃ l, T' l = T j) ∧ ∃ l, T' l = T k := by
    rintro T' hT' ⟨l, hl⟩
    obtain ⟨m, n, lm, ln, mn, -⟩ : ∃ j k : Fin 3, l ≠ j ∧ l ≠ k ∧ j ≠ k ∧ ∀ i, i = l ∨ i = j ∨ i = k := by clear * -; revert l; decide
    have h1 := two _ (hl ▸ adj hT' lm)
    have h2 := two _ (hl ▸ adj hT' ln)
    have h3 := hx.ne_of_orth (hT'.1 m n mn)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) h3
    · exact ⟨⟨m, h1⟩, n, h2⟩
    · exact ⟨⟨n, h2⟩, m, h1⟩
    · exact absurd (h1.trans h2.symm) h3
  by_cases hjk : T j ∈ c ∨ T k ∈ c
  · refine h.forces c ⟨hc.zero, fun _ h => h.elim, hc.indep, fun T' hT' _ => ?_⟩
    by_cases hw' : ∃ l, T' l = T i
    · obtain ⟨⟨m, hm⟩, n, hn⟩ := same T' hT' hw'
      rcases hjk with k | k
      exacts [⟨m, hm ▸ k⟩, ⟨n, hn ▸ k⟩]
    · push Not at hw'; exact hc.meets T' hT' hw'
  · push Not at hjk
    have iso : ∀ v ∈ c, ¬G.Adj (T i) v := by
      intro v hv k
      rcases two v k with rfl | rfl
      exacts [hjk.1 hv, hjk.2 hv]
    refine h.forces (insert (T i) c) ⟨?_, fun _ h => h.elim, ?_, fun T' hT' _ => ?_⟩
    · rintro (k | k)
      exacts [hw k.symm, hc.zero k]
    · rintro a (rfl | ha) b (rfl | hb) o
      exacts [G.loopless.irrefl _ o, iso b hb o, iso a ha o.symm, hc.indep a ha b hb o]
    · by_cases hw' : ∃ l, T' l = T i
      · obtain ⟨l, hl⟩ := hw'; exact ⟨l, Or.inl hl⟩
      · push Not at hw'
        obtain ⟨l, hl⟩ := hc.meets T' hT' hw'
        exact ⟨l, Or.inr hl⟩

/-- **A row that only one kept right angle kills.**  For a kept right angle `a, b` that is not required some set solves everything
except that `a` and `b` are both 1. -/
theorem IsCover.private_row (h : IsCover x u G) (hab : G.Adj a b) (hr : ¬Required x u a b) :
    ∃ c : Set V, u ∉ c ∧ a ∈ c ∧ b ∈ c ∧ (∀ T, Listed x u T → ∃ i, T i ∈ c) ∧
      ∀ p ∈ c, ∀ q ∈ c, G.Adj p q → p = a ∧ q = b ∨ p = b ∧ q = a := by
  obtain ⟨c, hc⟩ := h.least a b hab hr
  have only : ∀ p ∈ c, ∀ q ∈ c, G.Adj p q → p = a ∧ q = b ∨ p = b ∧ q = a := by
    intro p hp q hq o
    by_contra hn
    exact hc.indep p hp q hq (SimpleGraph.deleteEdges_adj.2 ⟨o, fun e => hn (Sym2.eq_iff.1 (Set.mem_singleton_iff.1 e))⟩)
  have two : a ∈ c ∧ b ∈ c := by
    by_contra hn
    refine h.forces c ⟨hc.zero, fun _ h => h.elim, fun p hp q hq o => hn ?_, hc.meets⟩
    rcases only p hp q hq o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hp, hq⟩, ⟨hq, hp⟩]
  exact ⟨c, hc.zero, two.1, two.2, fun T hT => hc.meets T hT fun _ => id, only⟩

/-- With degree at most four, a doubly shared mate has its two contacts in its second base, so its right angles are required. -/
theorem required_of_doubly [Finite V] (hx : IsRays x) (hd : MatesAtMost x u 4) (h : Doubly x u a) (hw : w ∈ contacts x u a) :
    Required x u a w := by
  classical
  obtain ⟨b, m, ⟨p, q, pu, qu, ap, aq, pq⟩, hb⟩ := id h
  obtain ⟨p1, q1⟩ := second_base hx m pu qu ap aq pq
  have hT := listed_mk (u := u) ap aq pq (Or.inr (Or.inr (Or.inl h)))
  by_cases wp : w = p
  · subst wp; exact Or.inl ⟨_, hT, 0, 1, by decide, rfl, rfl⟩
  by_cases wq : w = q
  · subst wq; exact Or.inl ⟨_, hT, 0, 2, by decide, rfl, rfl⟩
  exfalso
  have nb : ∀ {w}, w ∈ contacts x u a → w ≠ b := by rintro w hw rfl; exact m.symm.not_rest hw.1
  have hs : (({u, b, w, p, q} : Finset V) : Set V) ⊆ horizontal x a := by
    intro t ht
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    exacts [orth_symm m.left, m.orth, hw.2, ap, aq]
  have h5 : ({u, b, w, p, q} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_eq_three.2 ⟨w, p, q, wp, wq, hx.ne_of_orth pq, rfl⟩]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(nb hw).symm, (nb p1).symm, (nb q1).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(m.symm.ne_left hx).symm, Ne.symm hw.1.1, pu.symm, qu.symm⟩
  have := Set.ncard_le_ncard hs (Set.toFinite _)
  rw [Set.ncard_coe_finset, h5] at this
  have := hd a b m
  omega

/-- **The row of a contact.**  A kept right angle between a mate `a` and a ray `w` of `R` that is not required has a set `c` (a row of
`R` together with mates) that contains `a` and `w` and no other two rays with a kept right angle, no other kept contact of `a`, and
a kept contact of the other mate `b`: the pair `a`, `b` alone kills this row. -/
theorem IsCover.private_contact [Finite V] (hx : IsRays x) (hd : MatesAtMost x u 4) (h : IsCover x u G) (m : Mates x u a b)
    (hw : w ∈ rest x u) (haw : G.Adj a w) (hr : ¬Required x u a w) :
    ∃ c : Set V, u ∉ c ∧ a ∈ c ∧ w ∈ c ∧ (∀ T, Listed x u T → ∃ i, T i ∈ c) ∧
      (∀ p ∈ c, ∀ q ∈ c, G.Adj p q → p = a ∧ q = w ∨ p = w ∧ q = a) ∧ (∀ v ∈ c, G.Adj a v → v = w) ∧
        ∃ v ∈ c, v ∈ contacts x u b ∧ G.Adj b v := by
  obtain ⟨c, cu, ca, cw, hit, only⟩ := h.private_row haw hr
  have wa : w ≠ a := by rintro rfl; exact m.not_rest hw
  have nd : ¬Doubly x u a := fun k => hr (required_of_doubly hx hd k ⟨hw, h.sub _ _ haw⟩)
  refine ⟨c, cu, ca, cw, hit, only, fun v hv o => ?_, ?_⟩
  · rcases only a ca v hv o with k | k
    exacts [k.2, absurd k.1.symm wa]
  -- otherwise exchange `a` for `b`
  by_contra hn
  push Not at hn
  have bfree : ∀ v ∈ c \ {a}, ¬G.Adj b v := by
    rintro v ⟨hv, hva⟩ o
    rcases neighbour_cases hx m.symm (h.sub _ _ o) with rfl | rfl | k
    exacts [cu hv, hva rfl, hn v hv k o]
  refine h.forces (insert b (c \ {a})) ⟨?_, fun _ h => h.elim, ?_, fun T hT _ => ?_⟩
  · rintro (k | k)
    exacts [m.symm.ne_left hx k.symm, cu k.1]
  · rintro p (rfl | hp) q (rfl | hq) o
    · exact G.loopless.irrefl _ o
    · exact bfree q hq o
    · exact bfree p hp o.symm
    · rcases only p hp.1 q hq.1 o with k | k
      exacts [hp.2 k.1, hq.2 k.2]
  · by_cases hT' : ∃ i, T i = a
    · obtain ⟨i, hi⟩ := hT'
      rcases hT.2 with ⟨j, hj⟩ | k | ⟨j, hj⟩
      · obtain ⟨k, ki, kj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * -; revert i j; decide
        have o1 := hT.1 j k kj.symm
        have o2 := hT.1 i k ki.symm
        rw [hj] at o1; rw [hi] at o2
        exact ⟨k, Or.inl (partner_unique hx m.left o1 m.right o2 m.orth)⟩
      · exact absurd (hi ▸ k i) m.not_rest
      · by_cases ij : i = j
        · subst ij; exact absurd (hi ▸ hj) nd
        obtain ⟨l, li, lj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * -; revert i j; decide
        by_cases hu : ∃ k, T k = u
        · obtain ⟨n, hn⟩ := hu
          have ni : i ≠ n := by rintro rfl; exact m.ne_left hx (hi.symm.trans hn)
          obtain ⟨k, ki, kj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ n := by clear * -; revert i n; decide
          have o1 := hT.1 n k kj.symm
          have o2 := hT.1 i k ki.symm
          rw [hn] at o1; rw [hi] at o2
          exact ⟨k, Or.inl (partner_unique hx m.left o1 m.right o2 m.orth)⟩
        · push Not at hu
          -- the doubly shared mate `T j` is a neighbour of `a`, so it is `b`, and then `a` is doubly shared
          have o := hT.1 i j ij
          have o1 := hT.1 i l li.symm
          have o2 := hT.1 j l lj.symm
          rw [hi] at o o1
          exact absurd hj fun ⟨b', m', _⟩ => m'.not_rest (second_base hx m (hu j) (hu l) o o1 o2).1.1
    · push Not at hT'
      obtain ⟨i, hi⟩ := hit T hT
      exact ⟨i, Or.inr ⟨hi, hT' i⟩⟩

end LowMates
