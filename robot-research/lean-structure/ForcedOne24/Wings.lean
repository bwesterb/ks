import ForcedOne24.Perp
import LowMates.Sizes

/-! # Two wings (math-model 057zzg, sections 1 to 3): from 23 rays to the graphs of the search -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide LowMates ClosedNeighbourhood
open FifteenActive (Enumeration)
open SeventeenActive (OnlyOne16)

namespace ForcedOne24

variable {V : Type} {x : V → E} {u a b i j w : V} {S c : Set V} {t : Finset V} {G : SimpleGraph V}

/-- **Deleting any ray but `u` allows `u = 0`**: 22 rays are too few for a forced one. -/
theorem least_one (h23 : ForcedOne.OneNeeds 23) [Fintype V] (hx : IsRays x) (hn : Fintype.card V ≤ 23) (hu : ForcedOne.AlwaysOne x u) : LeastOne x u := by
  classical
  refine ⟨hu, fun w hw => ?_⟩
  by_contra hno
  push Not at hno
  have := h23 _ (fun z : ({w}ᶜ : Set V) => x z) ⟨u, Ne.symm hw⟩ (isRays_sub hx) fun c hc => by
    obtain ⟨z, hz, e⟩ := hno _ (isColouring_image hc)
    have : z = ⟨u, Ne.symm hw⟩ := Subtype.ext e
    rwa [← this]
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
  have e := Set.ncard_add_ncard_compl ({w} : Set V)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at e
  omega

theorem mates_at_least [Fintype V] (hx : IsRays x) (h : LeastOne x u) : MatesAtLeast x u 3 := fun _ _ m => h.degree hx (m.ne_left hx)

theorem contacts_two [Finite V] (hx : IsRays x) (hd : MatesAtMost x u 4) (m : Mates x u a b) : (contacts x u a).ncard ≤ 2 := by
  have := degree_eq hx m; have := hd a b m; omega

theorem contacts_eq [Finite V] (hx : IsRays x) (hd : MatesAtMost x u 4) (m : Mates x u a b) (hi : i ∈ contacts x u a) (hj : j ∈ contacts x u a)
    (hij : i ≠ j) : contacts x u a = {i, j} :=
  (Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl) <;> assumption) (by rw [Set.ncard_pair hij]; exact contacts_two hx hd m) (Set.toFinite _)).symm

/-! ### Section 1: selections and colourings -/

/-- **The three conditions suffice**: a selection for all right angles gives a colouring with `u = 0`. -/
theorem Selection.colouring [Finite V] (hx : IsRays x) (hd : MatesAtMost x u 4) (h : Selection x u (orthGraph x) S) :
    ∃ c, IsColouring x Set.univ c ∧ u ∉ c := by
  have hS : IsColouring x (rest x u) S := col_fin hx h.sub (fun a ha b hb o => h.indep a ha b hb ⟨hx.ne_of_orth o, o⟩) h.tri
  have none : ∀ {a b}, Mates x u a b → Needed x u S a → ∀ i ∈ contacts x u a, i ∉ S := by
    rintro a b m ⟨p, q, pu, qu, ap, aq, pq, hp, hq⟩ i hi
    obtain ⟨p1, q1⟩ := second_base hx m pu qu ap aq pq
    rw [contacts_eq hx hd m p1 q1 (hx.ne_of_orth pq)] at hi
    rcases hi with rfl | rfl <;> assumption
  have sh : ∀ {a}, Needed x u S a → Shared x u a := fun ⟨p, q, pu, qu, ap, aq, pq, _⟩ => ⟨p, q, pu, qu, ap, aq, pq⟩
  have all := (extends_iff hx hS).2 (by
    intro a b m
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨i, hi, o⟩, j, hj, o'⟩; exact h.opposite a b m i ⟨h.sub hi, o⟩ j ⟨h.sub hj, o'⟩ ⟨hi, hj⟩
    · rintro ⟨n1, n2⟩
      obtain ⟨i, hi, k | k⟩ := h.double a b m (sh n1) (sh n2)
      exacts [none m n1 i k hi, none m.symm n2 i k hi]
    · rintro ⟨⟨i, hi, o⟩, n⟩; exact none m n i ⟨h.sub hi, o⟩ hi)
  obtain ⟨c, h1, h2, -⟩ := all
  exact ⟨c, h1, h2⟩

/-- What is left of the conditions in a colouring of all rays but one ray `w` of `R`. -/
structure Partly (x : V → E) (u w : V) (S : Set V) : Prop where
  sub : S ⊆ rest x u
  out : w ∉ S
  indep : ∀ a ∈ S, ∀ b ∈ S, ¬Orth x a b
  tri : ∀ t, Exchange.IsBase x t → (∀ a ∈ t, a ∈ rest x u) → w ∉ t → ∃ a ∈ t, a ∈ S
  opposite : ∀ a b, Mates x u a b → ∀ i ∈ contacts x u a, ∀ j ∈ contacts x u b, ¬(i ∈ S ∧ j ∈ S)
  double : ∀ a b, Mates x u a b → Shared x u a → Shared x u b → w ∉ contacts x u a → w ∉ contacts x u b → ∃ i ∈ S, i ∈ contacts x u a ∨ i ∈ contacts x u b

theorem exists_partly (hx : IsRays x) (h : LeastOne x u) (hw : w ∈ rest x u) : ∃ S, Partly x u w S := by
  obtain ⟨c, hc, hu⟩ := h.drop w hw.1
  have ne : ∀ {a b}, Mates x u a b → a ≠ w := by rintro a b m rfl; exact m.not_rest hw
  have wing : ∀ {a b}, Mates x u a b → a ∈ c ∨ b ∈ c := fun {a b} m => by
    exact (col_hit hc (Ne.symm hw.1) (ne m) (ne m.symm) m.left m.right m.orth).resolve_left hu
  refine ⟨c ∩ rest x u, fun _ h => h.2, fun h => hc.subset h.1 rfl, fun a ha b hb => col_indep hx hc ha.1 hb.1, fun t ht hR hwt => ?_, ?_, ?_⟩
  · obtain ⟨a, ha, hac⟩ := hit_fin hc ht fun a ha e => hwt (e ▸ ha)
    exact ⟨a, ha, hac, hR a ha⟩
  · rintro a b m i hi j hj ⟨h1, h2⟩
    rcases wing m with k | k
    exacts [col_indep hx hc k h1.1 hi.2, col_indep hx hc k h2.1 hj.2]
  · intro a b m sa sb ha hb
    by_contra hno
    push Not at hno
    have key : ∀ {a b}, Mates x u a b → Shared x u a → w ∉ contacts x u a → (∀ i ∈ c ∩ rest x u, i ∉ contacts x u a) → a ∈ c := by
      rintro a b m ⟨p, q, pu, qu, ap, aq, pq⟩ hwa k
      obtain ⟨p1, q1⟩ := second_base hx m pu qu ap aq pq
      rcases col_hit hc (ne m) (fun e => hwa ((show p = w from e) ▸ p1)) (fun e => hwa ((show q = w from e) ▸ q1)) ap aq pq with h | h | h
      exacts [h, absurd p1 (k p ⟨h, p1.1⟩), absurd q1 (k q ⟨h, q1.1⟩)]
    exact col_indep hx hc (key m sa ha fun i hi => (hno i hi).1) (key m.symm sb hb fun i hi => (hno i hi).2) m.orth

/-- **Every ray of `R` is in a base inside `R` or is a contact of a double wing.** -/
theorem covered_or [Finite V] (hx : IsRays x) (hd : MatesAtMost x u 4) (h : LeastOne x u) (hw : w ∈ rest x u) :
    (∃ t, Exchange.IsBase x t ∧ w ∈ t ∧ ∀ a ∈ t, a ∈ rest x u) ∨ ∃ a, Doubly x u a ∧ w ∈ contacts x u a := by
  by_contra hno
  push Not at hno
  obtain ⟨S, hS⟩ := exists_partly hx h hw
  obtain ⟨c, hc, hu⟩ := Selection.colouring (S := S) hx hd ⟨hS.sub, fun a ha b hb k => hS.indep a ha b hb k.2, fun t ht hR => hS.tri t ht hR fun k => by
      obtain ⟨a, ha, k'⟩ := hno.1 t ht k; exact k' (hR a ha), hS.opposite,
    fun a b m sa sb => hS.double a b m sa sb (hno.2 a ⟨b, m, sa, sb⟩) (hno.2 b ⟨a, m.symm, sb, sa⟩)⟩
  exact hu (h.one c hc)

/-! ### Section 3: the least graph -/

theorem Installed.symm (h : Installed x u a b) : Installed x u b a := by
  rcases h with ⟨t, h, ha, hb, ab⟩ | ⟨o, h⟩
  exacts [Or.inl ⟨t, h, hb, ha, ab.symm⟩, Or.inr ⟨orth_symm o, h.symm⟩]

theorem Installed.orth (h : Installed x u a b) : Orth x a b := by
  rcases h with ⟨t, h, ha, hb, ab⟩ | ⟨o, -⟩
  exacts [orth_in h ha hb ab, o]

/-- **Every ray except `u` keeps at least three neighbours** in every graph that has the installed right angles and blocks all selections. -/
theorem kept_degree [Finite V] (hx : IsRays x) (hd : MatesAtMost x u 4) (h : LeastOne x u) (inst : ∀ a b, Installed x u a b → G.Adj a b)
    (sub : ∀ a b, G.Adj a b → Orth x a b) (blocks : ∀ S, ¬Selection x u G S) (hw : w ≠ u) : 3 ≤ {z | G.Adj w z}.ncard := by
  have := Fintype.ofFinite V
  rcases ray_cases x u w with k | ⟨m, hm⟩ | hR
  · exact absurd k hw
  · refine (h.degree hx hw).trans (Set.ncard_le_ncard (fun z hz => inst _ _ (Or.inr ⟨hz, Or.inl ⟨m, hm⟩⟩)) (Set.toFinite _))
  by_contra hlt
  obtain ⟨S, hS⟩ := exists_partly hx h hR
  have ind : ∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b := fun a ha b hb k => hS.indep a ha b hb (sub _ _ k)
  -- the only two neighbours
  have two : ∀ {p q}, p ≠ q → G.Adj w p → G.Adj w q → ∀ z, G.Adj w z → z = p ∨ z = q := by
    intro p q pq hp hq z hz
    have : ({p, q} : Set V) = {z | G.Adj w z} := Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl) <;> assumption)
      (by rw [Set.ncard_pair pq]; omega) (Set.toFinite _)
    have hz : z ∈ {z | G.Adj w z} := hz
    rwa [← this] at hz
  -- bases with `w`
  have inB : ∀ {t p q}, p ≠ q → G.Adj w p → G.Adj w q → Exchange.IsBase x t → w ∈ t → p ∈ t ∧ q ∈ t := by
    intro t p q pq hp hq ht hwt
    obtain ⟨r, s, wr, ws, rs, hr, hs, -⟩ := base_at ht hwt
    have r1 := two pq hp hq r (inst _ _ (Or.inl ⟨t, ht, hwt, hr, hx.ne_of_orth wr⟩))
    have s1 := two pq hp hq s (inst _ _ (Or.inl ⟨t, ht, hwt, hs, hx.ne_of_orth ws⟩))
    have := hx.ne_of_orth rs
    rcases r1 with rfl | rfl <;> rcases s1 with rfl | rfl
    exacts [absurd rfl this, ⟨hr, hs⟩, ⟨hs, hr⟩, absurd rfl this]
  have ins : ∀ {p q}, p ≠ q → G.Adj w p → G.Adj w q → p ∉ S → q ∉ S → ∀ a ∈ insert w S, ∀ b ∈ insert w S, ¬G.Adj a b := by
    intro p q pq hp hq pS qS
    have iso : ∀ z ∈ S, ¬G.Adj w z := by
      intro z hz k
      rcases two pq hp hq z k with rfl | rfl <;> contradiction
    rintro a (rfl | ha) b (rfl | hb) k
    exacts [G.loopless.irrefl _ k, iso b hb k, iso a ha k.symm, ind a ha b hb k]
  rcases covered_or hx hd h hR with ⟨t, ht, hwt, htR⟩ | ⟨a, ⟨m, am, sa, sm⟩, hwa⟩
  · obtain ⟨p, q, wp, wq, pq, hp, hq, -⟩ := base_at ht hwt
    have pq := hx.ne_of_orth pq
    have gp := inst _ _ (Or.inl ⟨t, ht, hwt, hp, hx.ne_of_orth wp⟩)
    have gq := inst _ _ (Or.inl ⟨t, ht, hwt, hq, hx.ne_of_orth wq⟩)
    have noc : ∀ {a b}, Mates x u a b → w ∉ contacts x u a := by
      intro a b m k
      rcases two pq gp gq a (inst _ _ (Or.inr ⟨orth_symm k.2, Or.inr ⟨b, m⟩⟩)) with rfl | rfl
      exacts [m.not_rest (htR _ hp), m.not_rest (htR _ hq)]
    by_cases hit : p ∈ S ∨ q ∈ S
    · refine blocks S ⟨hS.sub, ind, fun s hs hsR => ?_, hS.opposite, fun a b m sa sb => hS.double a b m sa sb (noc m) (noc m.symm)⟩
      by_cases hws : w ∈ s
      · obtain ⟨h1, h2⟩ := inB pq gp gq hs hws
        exact hit.elim (fun k => ⟨p, h1, k⟩) fun k => ⟨q, h2, k⟩
      · exact hS.tri s hs hsR hws
    · push Not at hit
      refine blocks (insert w S) ⟨Set.insert_subset hR hS.sub, ins pq gp gq hit.1 hit.2, fun s hs hsR => ?_, ?_, fun a b m sa sb => ?_⟩
      · by_cases hws : w ∈ s
        · exact ⟨w, hws, Or.inl rfl⟩
        · obtain ⟨z, hz, k⟩ := hS.tri s hs hsR hws; exact ⟨z, hz, Or.inr k⟩
      · rintro a b m i hi j hj ⟨rfl | h1, rfl | h2⟩
        exacts [noc m hi, noc m hi, noc m.symm hj, hS.opposite a b m i hi j hj ⟨h1, h2⟩]
      · obtain ⟨i, hi, k⟩ := hS.double a b m sa sb (noc m) (noc m.symm); exact ⟨i, Or.inr hi, k⟩
  · -- a contact `w` of a double wing `a`, `m`; `y` is the other contact of `a`
    obtain ⟨y, wy, hya, hbs⟩ : ∃ y, Orth x w y ∧ y ∈ contacts x u a ∧ Orth x a y := by
      obtain ⟨p, q, pu, qu, ap, aq, pq⟩ := sa
      obtain ⟨p1, q1⟩ := second_base hx am pu qu ap aq pq
      have := hwa
      rw [contacts_eq hx hd am p1 q1 (hx.ne_of_orth pq)] at this
      rcases this with rfl | rfl
      exacts [⟨q, pq, q1, aq⟩, ⟨p, orth_symm pq, p1, ap⟩]
    have aw : Orth x a w := hwa.2
    have ay : a ≠ y := hx.ne_of_orth hbs
    classical
    have hb := isBase_triple hx aw hbs wy
    have ga : G.Adj w a := inst _ _ (Or.inr ⟨orth_symm aw, Or.inr ⟨m, am⟩⟩)
    have gy : G.Adj w y := inst _ _ (Or.inl ⟨_, hb, by simp, by simp, hx.ne_of_orth wy⟩)
    have aS : a ∉ S := fun k => am.not_rest (hS.sub k)
    have noT : ∀ s, Exchange.IsBase x s → (∀ z ∈ s, z ∈ rest x u) → w ∉ s := fun s hs hsR k =>
      am.not_rest (hsR a (inB ay ga gy hs k).1)
    have noc : ∀ {p q}, Mates x u p q → w ∈ contacts x u p → p = a ∧ q = m := by
      intro p q k hp
      obtain rfl := contacts_disjoint hx k am hp hwa
      exact ⟨rfl, k.unique hx am⟩
    by_cases hit : y ∈ S ∨ ∃ i ∈ S, i ∈ contacts x u m
    · have hit' : ∃ i ∈ S, i ∈ contacts x u a ∨ i ∈ contacts x u m := by
        rcases hit with k | ⟨i, hi, k⟩
        exacts [⟨y, k, Or.inl hya⟩, ⟨i, hi, Or.inr k⟩]
      refine blocks S ⟨hS.sub, ind, fun s hs hsR => hS.tri s hs hsR (noT s hs hsR), hS.opposite, fun p q k sp sq => ?_⟩
      by_cases k1 : w ∈ contacts x u p
      · obtain ⟨rfl, rfl⟩ := noc k k1; exact hit'
      by_cases k2 : w ∈ contacts x u q
      · obtain ⟨rfl, rfl⟩ := noc k.symm k2
        obtain ⟨i, hi, k⟩ := hit'; exact ⟨i, hi, k.symm⟩
      exact hS.double p q k sp sq k1 k2
    · push Not at hit
      refine blocks (insert w S) ⟨Set.insert_subset hR hS.sub, ins ay ga gy aS hit.1, fun s hs hsR => ?_, ?_, fun p q k sp sq => ?_⟩
      · obtain ⟨z, hz, k⟩ := hS.tri s hs hsR (noT s hs hsR); exact ⟨z, hz, Or.inr k⟩
      · have key : ∀ {p q j}, Mates x u p q → w ∈ contacts x u p → j ∈ contacts x u q → j ∈ insert w S → False := by
          intro p q j k hp hj hjS
          obtain ⟨rfl, rfl⟩ := noc k hp
          rcases hjS with rfl | hjS
          · obtain ⟨e, -⟩ := noc k.symm hj; exact hx.ne_of_orth k.orth e.symm
          · exact hit.2 j hjS hj
        rintro p q k i hi j hj ⟨h1, h2⟩
        rcases h1 with rfl | h1
        · exact key k hi hj h2
        rcases h2 with rfl | h2
        · exact key k.symm hj hi (Or.inr h1)
        exact hS.opposite p q k i hi j hj ⟨h1, h2⟩
      · by_cases k1 : w ∈ contacts x u p
        · exact ⟨w, Or.inl rfl, Or.inl k1⟩
        by_cases k2 : w ∈ contacts x u q
        · exact ⟨w, Or.inl rfl, Or.inr k2⟩
        obtain ⟨i, hi, k⟩ := hS.double p q k sp sq k1 k2; exact ⟨i, Or.inr hi, k⟩

/-- **The graph of section 3 exists.**  (Any number of rays and wings.) -/
theorem exists_wing_cover [Finite V] (hx : IsRays x) (hd : MatesAtMost x u 4) (h : LeastOne x u) : ∃ G, IsWingCover x u G := by
  classical
  let P : SimpleGraph V → Prop := fun G => (∀ a b, G.Adj a b → Orth x a b) ∧ (∀ a b, Installed x u a b → G.Adj a b) ∧ ∀ S, ¬Selection x u G S
  have h0 : P (orthGraph x) := ⟨fun a b k => k.2, fun a b k => ⟨hx.ne_of_orth k.orth, k.orth⟩, fun S hS => by
    obtain ⟨c, hc, hu⟩ := hS.colouring hx hd; exact hu (h.one c hc)⟩
  obtain ⟨G, hG⟩ := (Set.toFinite {G | P G}).exists_minimal ⟨_, h0⟩
  obtain ⟨g1, g2, g3⟩ := hG.prop
  refine ⟨G, g1, g2, g3, fun a b hab hi => ?_, fun w hw => kept_degree hx hd h g2 g1 g3 hw, fun w hw => covered_or hx hd h hw⟩
  have : ∃ S, Selection x u (G.deleteEdges {s(a, b)}) S := by
    by_contra hn
    push Not at hn
    have hP : P (G.deleteEdges {s(a, b)}) := ⟨fun a b k => g1 a b (SimpleGraph.deleteEdges_adj.1 k).1, fun p q k =>
      SimpleGraph.deleteEdges_adj.2 ⟨g2 p q k, fun e => by
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hi k, hi k.symm]⟩, hn⟩
    exact (SimpleGraph.deleteEdges_adj.1 (hG.le_of_le hP (SimpleGraph.deleteEdges_le _) hab)).2 rfl
  obtain ⟨S, hS⟩ := this
  have both : a ∈ S ∧ b ∈ S := by
    by_contra hn
    refine g3 S ⟨hS.sub, fun p hp q hq k => hS.indep p hp q hq (SimpleGraph.deleteEdges_adj.2 ⟨k, fun e => hn ?_⟩), hS.tri, hS.opposite, hS.double⟩
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hp, hq⟩, ⟨hq, hp⟩]
  exact ⟨S, both.1, both.2, hS⟩

/-! ### Section 2: two wings -/

/-- Forbidding 00 needs twenty rays (051c), as a part of the uniqueness theorem. -/
theorem zeroZero_twenty (hU : ForcedCosts.UniqueTwenty) : ZeroZeroNeeds 20 := by
  intro Y _ y a b hy hab hf
  by_contra hlt
  obtain ⟨-, l, -⟩ := hU Y y a b hy hab hf (by omega)
  have := Fintype.card_congr l
  rw [Fintype.card_fin] at this
  omega

/-- **Inequality (1).** -/
theorem high_contacts (h15 : Enumeration) (h16 : OnlyOne16) (h23 : ForcedOne.OneNeeds 23) (hU : ForcedCosts.UniqueTwenty) (hS : FewPairsSearch)
    [Fintype V] (hx : IsRays x) (hn : Fintype.card V = 23) (hu : ForcedOne.AlwaysOne x u) (hd : MatesAtMost x u 4)
    (h2 : (Cutting.through x u).card = 2) : HighContacts x u := by
  classical
  intro a b i j m hij hi hj
  have ca := contacts_eq hx hd m hi hj hij
  have h4 : (horizontal x a).ncard = 4 := by rw [degree_eq hx m, ca, Set.ncard_pair hij]
  obtain ⟨k5, -⟩ := five_contexts h15 h16 h23 hU hS hx hn (F := {t | Exchange.IsBase x t}) (fun t ht => ht) (u := u) (v := a) (m := b)
    (fun c hc => hu c (col_fin hx (fun _ _ => trivial) hc.1 fun t ht _ => hc.2 t ht)) (orth_symm m.left) m.orth m.right h4
  let A : Set (Finset V) := {t | t ∈ Cutting.through x u ∧ a ∉ t}
  let B : Set (Finset V) := {t | Exchange.IsBase x t ∧ b ∈ t ∧ a ∉ t}
  let I : V → Set (Finset V) := fun i => {t | Exchange.IsBase x t ∧ i ∈ t ∧ ∀ z ∈ t, z ∈ rest x u}
  have cA : A.ncard ≤ 1 := by
    have e : A = ((Cutting.through x u).filter fun t => a ∉ t : Finset (Finset V)) := by ext t; simp [A]
    have k := mates_through hx m
    rw [e, Set.ncard_coe_finset]
    have : (Cutting.through x u).filter (fun t => a ∉ t) ⊆ (Cutting.through x u).erase {u, a, b} := by
      intro t ht
      rw [Finset.mem_filter] at ht
      exact Finset.mem_erase.2 ⟨by rintro rfl; exact ht.2 (by simp), ht.1⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem k, h2] at this
    exact this
  have atB : ∀ t ∈ B, Shared x u b ∧ ∀ z, z ∈ t ↔ z = b ∨ z ∈ contacts x u b := by
    rintro t ⟨ht, hb, ha⟩
    obtain ⟨p, q, bp, bq, pq, hp, hq, all⟩ := base_at ht hb
    have nu : ∀ {p q}, q ∈ t → Orth x b p → Orth x b q → Orth x p q → p ≠ u := by
      rintro p q hq bp bq pq rfl
      exact ha (partner_unique hx (orth_symm m.right) (orth_symm m.orth) bq m.left pq ▸ hq)
    have pu := nu hq bp bq pq
    have qu := nu hp bq bp (orth_symm pq)
    obtain ⟨p1, q1⟩ := second_base hx m.symm pu qu bp bq pq
    refine ⟨⟨p, q, pu, qu, bp, bq, pq⟩, fun z => ?_⟩
    rw [all, contacts_eq hx hd m.symm p1 q1 (hx.ne_of_orth pq)]; rfl
  have cB : B.ncard ≤ 1 := by
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro s hs t ht
    ext z; rw [(atB s hs).2, (atB t ht).2]
  have cB' : ¬Shared x u b → B.ncard = 0 := fun k => by
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    exact Set.eq_empty_of_forall_notMem fun t ht => k (atB t ht).1
  have sub : contexts x a {t | Exchange.IsBase x t} ⊆ A ∪ B ∪ (I i ∪ I j) := by
    rintro t ⟨ht, ha, h, hh, ah⟩
    by_cases hut : u ∈ t
    · exact Or.inl (Or.inl ⟨ClosedNeighbourhood.mem_through.2 ⟨ht, hut⟩, ha⟩)
    by_cases hbt : b ∈ t
    · exact Or.inl (Or.inr ⟨ht, hbt, ha⟩)
    have hc : h ∈ contacts x u a := by
      rcases neighbour_cases hx m ah with rfl | rfl | k
      exacts [absurd hh hut, absurd hh hbt, k]
    have all : ∀ z ∈ t, z ∈ rest x u := by
      intro z hz
      by_cases e : z = h
      · exact e ▸ hc.1
      refine ⟨fun k => hut (k ▸ hz), fun m' k => ha ?_⟩
      exact contacts_disjoint hx k m ⟨hc.1, orth_in ht hz hh e⟩ hc ▸ hz
    have hc' := hc
    rw [ca] at hc'
    rcases hc' with rfl | rfl
    exacts [Or.inr (Or.inl ⟨ht, hh, all⟩), Or.inr (Or.inr ⟨ht, hh, all⟩)]
  have k1 := Set.ncard_le_ncard sub (Set.toFinite _)
  have k2 := Set.ncard_union_le (A ∪ B) (I i ∪ I j)
  have k3 := Set.ncard_union_le A B
  have k4 := Set.ncard_union_le (I i) (I j)
  have e1 : (I i).ncard = inner x u i := rfl
  have e2 : (I j).ncard = inner x u j := rfl
  exact ⟨by omega, fun k => by have := cB' k; omega⟩

/-- By (1) at most one contact on each side lies in no base inside `R`. -/
theorem HighContacts.one_isolate (h : HighContacts x u) (m : Mates x u a b) (hi : i ∈ contacts x u a) (hj : j ∈ contacts x u a)
    (h1 : inner x u i = 0) (h2 : inner x u j = 0) : i = j := by
  by_contra hij
  have := (h a b i j m hij hi hj).1
  omega

/-- **Some wing has two contacts on both sides.** -/
theorem full_wing (hU : ForcedCosts.UniqueTwenty) [Fintype V] (hx : IsRays x) (hn : Fintype.card V = 23) (h : LeastOne x u) (hd : MatesAtMost x u 4)
    (h2 : (Cutting.through x u).card = 2) : ∃ a b, Mates x u a b ∧ (contacts x u a).ncard = 2 ∧ (contacts x u b).ncard = 2 := by
  classical
  by_contra hno
  push Not at hno
  have h3 := mates_at_least hx h
  -- each wing has a side with a single contact
  have single : ∀ t ∈ Cutting.through x u, ∃ i, ∃ a ∈ t, a ≠ u ∧ (∃ b, Mates x u a b) ∧ contacts x u a = {i} := by
    intro t ht
    obtain ⟨tb, ut⟩ := ClosedNeighbourhood.mem_through.1 ht
    obtain ⟨a, b, ua, ub, ab, ha, hb, -⟩ := base_at tb ut
    have m : Mates x u a b := ⟨ua, ub, ab⟩
    have c1 := contacts_card hx hd h3 m
    have c2 := contacts_card hx hd h3 m.symm
    by_cases k : (contacts x u a).ncard = 2
    · obtain ⟨i, hi⟩ := Set.ncard_eq_one.1 (show (contacts x u b).ncard = 1 by have := hno a b m k; omega)
      exact ⟨i, b, hb, hor_ne hx ub, ⟨a, m.symm⟩, hi⟩
    · obtain ⟨i, hi⟩ := Set.ncard_eq_one.1 (show (contacts x u a).ncard = 1 by omega)
      exact ⟨i, a, ha, hor_ne hx ua, ⟨b, m⟩, hi⟩
  obtain ⟨t1, t2, t12, e⟩ := Finset.card_eq_two.1 h2
  obtain ⟨i, a, ha, au, ⟨a', ma⟩, ci⟩ := single t1 (by rw [e]; simp)
  obtain ⟨j, b, hb, bu, ⟨b', mb⟩, cj⟩ := single t2 (by rw [e]; simp)
  have hi : i ∈ contacts x u a := by rw [ci]; rfl
  have hj : j ∈ contacts x u b := by rw [cj]; rfl
  have base1 : Exchange.IsBase x t1 ∧ u ∈ t1 := ClosedNeighbourhood.mem_through.1 (by rw [e]; simp)
  have base2 : Exchange.IsBase x t2 ∧ u ∈ t2 := ClosedNeighbourhood.mem_through.1 (by rw [e]; simp)
  have hij : i ≠ j := by
    rintro rfl
    obtain rfl := contacts_disjoint hx ma mb hi hj
    refine t12 ?_
    obtain ⟨p, mp, e1⟩ := base_through (ClosedNeighbourhood.mem_through.2 base1) ha au
    obtain ⟨q, mq, e2⟩ := base_through (ClosedNeighbourhood.mem_through.2 base2) hb bu
    rw [e1, e2, mp.unique hx mq]
  have cR : (rest x u).ncard = 18 := by have := card_eq hx u; rw [hn, h2] at this; omega
  -- a colouring of `R` with both single contacts at 0
  obtain ⟨d, hd', n1, n2⟩ : ∃ d, IsColouring (fun z : rest x u => x z) Set.univ d ∧ ⟨i, hi.1⟩ ∉ d ∧ ⟨j, hj.1⟩ ∉ d := by
    by_contra k
    push Not at k
    have := zeroZero_twenty hU _ (fun z : rest x u => x z) ⟨i, hi.1⟩ ⟨j, hj.1⟩ (isRays_sub hx) (fun e => hij (congrArg Subtype.val e))
      fun d hd => or_iff_not_imp_left.2 (k d hd)
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
    omega
  have hS := isColouring_image hd'
  have iS : i ∉ Subtype.val '' d := by rintro ⟨z, hz, e⟩; exact n1 (by rwa [show z = ⟨i, hi.1⟩ from Subtype.ext e] at hz)
  have jS : j ∉ Subtype.val '' d := by rintro ⟨z, hz, e⟩; exact n2 (by rwa [show z = ⟨j, hj.1⟩ from Subtype.ext e] at hz)
  -- in every wing one side is free and not shared
  have free : ∀ p q, Mates x u p q → ∃ r, (r = p ∨ r = q) ∧ (∃ s, Mates x u r s) ∧ (contacts x u r).ncard = 1 ∧ ∀ z ∈ contacts x u r, z ∉ Subtype.val '' d := by
    intro p q m
    have k := mates_through hx m
    rw [e, Finset.mem_insert, Finset.mem_singleton] at k
    rcases k with k | k
    · rw [← k] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      refine ⟨a, ha.resolve_left au, ⟨a', ma⟩, by rw [ci, Set.ncard_singleton], fun z hz => ?_⟩
      rw [ci] at hz; rwa [show z = i from hz]
    · rw [← k] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      refine ⟨b, hb.resolve_left bu, ⟨b', mb⟩, by rw [cj, Set.ncard_singleton], fun z hz => ?_⟩
      rw [cj] at hz; rwa [show z = j from hz]
  obtain ⟨c, hc, huc⟩ := Selection.colouring (S := Subtype.val '' d) hx hd ⟨hS.subset, fun p hp q hq k => col_indep hx hS hp hq k.2,
    fun t ht hR => hit_fin hS ht hR, fun p q m y hy z hz ⟨h1, h2⟩ => by
      obtain ⟨r, rfl | rfl, -, -, k⟩ := free p q m
      exacts [k y hy h1, k z hz h2], fun p q m sp sq => by
      obtain ⟨r, hr, ⟨s, mr⟩, k, -⟩ := free p q m
      have : Shared x u r := by rcases hr with rfl | rfl <;> assumption
      have := (contacts_card hx hd h3 mr).2.2 this
      omega⟩
  exact huc (h.one c hc)

end ForcedOne24
