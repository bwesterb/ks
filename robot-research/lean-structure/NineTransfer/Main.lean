import NineTransfer.Names

/-!
# Transferring the nine-base search to arbitrary multiplicity: main theorems (math-model 056ar)

* Section 1 (no hypothesis): `union_size`, `pair_bound` (1), `pair_bound_plane`, `one_bound` (2), `slot_bound` (3); the general forms for any number of bases are in `Count.lean`.
* Section 2: `two_inactive`, `two_le_contexts`, `cover_ge`, `twofold_le_five`, `exists_form_five`, `exists_form_four`; **`at_most_three`** is the theorem.
* Section 3: `rays_ge`, `equality_profile`, `contexts_le_four`, `thirteen_twentynine`, `thirteen_thirty`, `fourteen`, `profile_mates`; more general: `five_or_more`, `without_searches`.

Hypotheses that are not proved in Lean: `Searches` (the searches of 056bb, 056bd, 056bc, 056be: statements about finite graphs, the first three literally those of
`ActiveProblem`) and `ExternalNine` (056bm).
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away mem_away
open TwoThreefold CommonMate HeightSupports
open ActiveProblem

set_option linter.unusedSectionVars false

namespace NineTransfer

variable {V : Type} [Fintype V] {x : V → E} {o u v w h : V}

local notation "𝔾" => orthGraph x

/-! ### Section 1 -/

section
variable (S : Nine x o) {F : SimpleGraph V} (hF : Retained (orthGraph x) o F)
include S

lemma nine_away : (away 𝔾 o).card = 9 := by
  have := away_card (x := x) (o := o); have := S.nine; omega

include hF

/-- `|L(v)| = R(v) + k_F(v)`, and `L(u) ∪ L(v)` has `k_F(u) + k_F(v)` members for a pair of `F`. -/
theorem union_size : (∀ v, Act 𝔾 o v → (reach 𝔾 o F v).card = mul 𝔾 v + kF 𝔾 o F v) ∧
    ∀ u v, F.Adj u v → (reach 𝔾 o F u ∪ reach 𝔾 o F v).card = kF 𝔾 o F u + kF 𝔾 o F v :=
  ⟨fun _ h => reach_card S.ks hF h, fun _ _ h => reach_union S.ks hF h⟩

/-- **(1)**: `k_F(u) + k_F(v) ≤ 8` for every pair of `F`, whatever `R(X)` is. -/
theorem pair_bound (h : F.Adj u v) : kF 𝔾 o F u + kF 𝔾 o F v ≤ 8 := by
  have := pair_general S.ks hF h; have := S.nine; omega

/-- "If `X` lies in a coordinate plane the sum in (1) is at most **five**." -/
theorem pair_bound_plane (h : F.Adj u v) (hX : ∃ r s : ℝ, x o = r • x u + s • x v) : kF 𝔾 o F u + kF 𝔾 o F v ≤ 5 := by
  have := pair_plane S.ks hF h (Or.inr (Or.inr hX)); have := S.nine; omega

/-- **(2)**: `R(v) + k_F(v) ≤ 5 + ε(v)`. -/
theorem one_bound (h : Act 𝔾 o v) : mul 𝔾 v + kF 𝔾 o F v ≤ 5 + eps 𝔾 o v := by
  have := one_general S.ks hF h; have := S.nine; omega

/-- **(3)**, with the last remark of section 1: in a pair context `{v, h, w}` with inactive `h`, equality in (2) at `v` implies `k_F(w) ≤ R(v) + 1`, and `h` occurs just once among the
nine bases. -/
theorem slot_bound (hB : {v, h, w} ∈ bases 𝔾) (oh : (𝔾).Adj o h) (av : Act 𝔾 o v) (e : mul 𝔾 v + kF 𝔾 o F v = 5 + eps 𝔾 o v) :
    kF 𝔾 o F w ≤ mul 𝔾 v + 1 ∧ mulAway 𝔾 o h = 1 := by
  have e1 : eps 𝔾 o v = 1 := by
    unfold eps; exact ite_eq_left ⟨h, ⟨(triad hB).1, tog hB (by simp) (by simp)⟩, oh⟩
  have := slot_general S.ks hF hB oh av (by rw [S.nine]; omega)
  exact this.symm

end

/-! ### Section 2: the numbers -/

section
variable (S : Nine x o)
include S

/-- **27 slots**: active rays + twofold active rays + pair contexts. -/
theorem slots_count : (activeRays 𝔾 o).card + (twofold 𝔾 o).card + (contexts 𝔾 o).card = 27 := by
  obtain ⟨β⟩ : Nonempty (Fin 9 ≃ {t // t ∈ away 𝔾 o}) := ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact nine_away S)).symm⟩
  have L := lab_linear S β
  have a : ∑ i, (lab β i).card = 27 := by rw [Finset.sum_congr rfl fun i _ => L.three i]; simp
  have b : ∑ i, (lab β i).card = ∑ a, (Finset.univ.filter fun i => a ∈ lab β i).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]; congr 1; ext a; simp
  have c : ∑ a, (Finset.univ.filter fun i => a ∈ lab β i).card =
      ∑ a : Slot x o, (1 + if (Finset.univ.filter fun i => a ∈ lab β i).card = 2 then 1 else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 := L.two a
    obtain ⟨i, hi⟩ := L.cover a
    have h1 : 0 < (Finset.univ.filter fun i => a ∈ lab β i).card := Finset.card_pos.2 ⟨i, by simpa using hi⟩
    split_ifs <;> omega
  have d : Fintype.card (Slot x o) = (activeRays 𝔾 o).card + (contexts 𝔾 o).card := by
    let e : Slot x o ≃ {v : V // v ∈ activeRays 𝔾 o} ⊕ {t : Finset V // t ∈ contexts 𝔾 o} :=
      ⟨fun | .active v => Sum.inl v | .slot t => Sum.inr t, Sum.elim Slot.active Slot.slot, fun a => by cases a <;> rfl, fun a => by cases a <;> rfl⟩
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Finset.card_filter, lab_twofold S β, d] at c
  omega

lemma away_isBase : ∀ t ∈ away 𝔾 o, Exchange.IsBase x t := fun t ht => by
  have h := mem_bases.1 (mem_away.1 ht).1
  exact ⟨fun a ha b hb n => ⟨n, (h.1 a ha b hb n).2⟩, h.2⟩

lemma mem_inactive {v : V} : v ∈ inactiveRays 𝔾 o ↔ (𝔾).Adj o v ∧ ∃ t ∈ away 𝔾 o, v ∈ t := by
  unfold inactiveRays mulAway
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ => ⟨fun h => by obtain ⟨t, ht⟩ := Finset.card_pos.1 h; exact ⟨t, Finset.mem_filter.1 ht⟩,
    fun ⟨t, ht⟩ => Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ht⟩⟩

/-- **"There are at least two distinct inactive rays there."**  Nine bases have a colouring, and they never force a ray to 1 (057c). -/
theorem two_inactive : 2 ≤ (inactiveRays 𝔾 o).card := by
  have hx : Cutting.IsRays x := ⟨S.ks.ne_zero, S.ks.not_parallel⟩
  have hF := away_isBase S
  have c9 := nine_away S
  have some_col : ∃ c, TypeCosts.Colours 𝔾 (away 𝔾 o) c := by
    by_contra hno
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (away 𝔾 o).card)
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [(hF t ht).2]; norm_num : 0 < t.card)
    have := TypeCosts.zero_nine hx hF (u := a) fun c hc => absurd ⟨c, hc⟩ hno
    have : 0 < ((away 𝔾 o).filter fun t => a ∈ t).card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, ha⟩⟩
    omega
  by_contra hcon
  have one := Finset.card_le_one.1 (by omega : (inactiveRays 𝔾 o).card ≤ 1)
  obtain ⟨c, hc, hz⟩ : ∃ c, TypeCosts.Colours 𝔾 (away 𝔾 o) c ∧ ∀ h ∈ inactiveRays 𝔾 o, h ∉ c := by
    by_cases he : ∃ h, h ∈ inactiveRays 𝔾 o
    · obtain ⟨h, hh⟩ := he
      by_contra hno
      push Not at hno
      have := (TypeCosts.one_ten hx hF (u := h) ⟨some_col, fun c hc => by
        obtain ⟨h', h1, h2⟩ := hno c hc; rwa [one h hh h' h1]⟩).2.2.1
      omega
    · obtain ⟨c, hc⟩ := some_col
      exact ⟨c, hc, fun h hh => absurd ⟨h, hh⟩ he⟩
  refine no_colouring S.ks (c := insert o {v | v ∈ c ∧ ¬(𝔾).Adj o v}) ?_ fun t ht => ?_
  · rintro a (rfl | ha) b (rfl | hb) h
    exacts [h.ne rfl, hb.2 h, ha.2 h.symm, hc.indep a ha.1 b hb.1 h]
  · by_cases ho : o ∈ t
    · exact ⟨o, ho, Or.inl rfl⟩
    · have ht' := mem_away.2 ⟨ht, ho⟩
      obtain ⟨a, a1, a2⟩ := hc.meets t ht'
      exact ⟨a, a1, Or.inr ⟨a2, fun h => hz a ((mem_inactive S).2 ⟨h, t, ht', a1⟩) a2⟩⟩

/-- Different inactive rays are in different contexts. -/
theorem inactive_le : (inactiveRays 𝔾 o).card ≤ (contexts 𝔾 o).card := by
  have ex : ∀ h ∈ inactiveRays 𝔾 o, ∃ t ∈ away 𝔾 o, h ∈ t := fun h hh => ((mem_inactive S).1 hh).2
  choose! f f1 f2 using ex
  refine Finset.card_le_card_of_injOn f (fun h hh => mem_contexts.2 ⟨f1 h hh, h, f2 h hh, ((mem_inactive S).1 hh).1⟩) fun a ha b hb e => ?_
  exact one_inactive S.ks (f1 a ha) (f2 a ha) (by rw [e]; exact f2 b hb) ((mem_inactive S).1 ha).1 ((mem_inactive S).1 hb).1

/-- **`b ≥ 2`.** -/
theorem two_le_contexts : 2 ≤ (contexts 𝔾 o).card := (two_inactive S).trans (inactive_le S)

/-- **"The nine bases cover at least 22 distinct rays"** (056bm).  "Take their union. No other geometric basis can occur there since `X` is absent, and adjoining `X` with its pair
constraints forbids `X` at one." -/
theorem cover_ge (H : ExternalNine) : 22 ≤ (activeRays 𝔾 o).card + (inactiveRays 𝔾 o).card := by
  let Y := {v : V // ∃ t ∈ away 𝔾 o, v ∈ t}
  let y : Y → E := fun v => x v.1
  have adj : ∀ {a b : Y}, (orthGraph y).Adj a b ↔ (𝔾).Adj a.1 b.1 := fun {a b} =>
    ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩, fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
  have up : ∀ t ∈ away 𝔾 o, (t.subtype fun v => ∃ t ∈ away 𝔾 o, v ∈ t) ∈ bases (orthGraph y) := fun t ht => by
    have h := mem_bases.1 (mem_away.1 ht).1
    refine mem_bases.2 ⟨fun a ha b hb n => adj.2 (h.1 _ (Finset.mem_subtype.1 ha) _ (Finset.mem_subtype.1 hb) fun e => n (Subtype.ext e)), ?_⟩
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun v hv => ⟨t, ht, hv⟩, h.2]
  have dn : ∀ s ∈ bases (orthGraph y), ∃ t ∈ away 𝔾 o, (t.subtype fun v => ∃ t ∈ away 𝔾 o, v ∈ t) = s := fun s hs => by
    have h := mem_bases.1 hs
    refine ⟨s.map (Function.Embedding.subtype _), mem_away.2 ⟨mem_bases.2 ⟨fun a ha b hb n => ?_, by rw [Finset.card_map]; exact h.2⟩, fun ho => ?_⟩, ?_⟩
    · obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
      exact adj.1 (h.1 a ha' b hb' fun e => n (by rw [e]))
    · obtain ⟨a, -, e⟩ := Finset.mem_map.1 ho
      obtain ⟨t, ht, hv⟩ := a.2
      have e : a.1 = o := e
      exact (mem_away.1 ht).2 (e ▸ hv)
    · ext a; simpa using fun _ => a.2
  have card9 : (bases (orthGraph y)).card = 9 := by
    rw [← nine_away S]
    symm
    refine Finset.card_bij (fun t _ => t.subtype fun v => ∃ t ∈ away 𝔾 o, v ∈ t) up (fun t ht t' ht' e => ?_) fun s hs => by
      obtain ⟨t, h1, h2⟩ := dn s hs; exact ⟨t, h1, h2⟩
    ext v
    have := Finset.ext_iff.1 e
    exact ⟨fun h => Finset.mem_subtype.1 ((this ⟨v, t, ht, h⟩).1 (Finset.mem_subtype.2 h)), fun h => Finset.mem_subtype.1 ((this ⟨v, t', ht', h⟩).2 (Finset.mem_subtype.2 h))⟩
  have key := H y (x o) ⟨fun v => S.ks.ne_zero _, fun v w n => S.ks.not_parallel _ _ fun e => n (Subtype.ext e)⟩ card9
    (fun v => by obtain ⟨t, ht, hv⟩ := v.2; exact ⟨_, up t ht, Finset.mem_subtype.2 hv⟩) (S.ks.ne_zero o) fun c c1 c2 => by
      by_contra hcon
      push Not at hcon
      refine no_colouring S.ks (c := insert o (Subtype.val '' c)) ?_ fun t ht => ?_
      · rintro a (rfl | ⟨a, ha, rfl⟩) b (rfl | ⟨b, hb, rfl⟩) h
        exacts [h.ne rfl, c1 b hb h.2, c1 a ha h.symm.2, c2 a ha b hb (adj.2 h)]
      · by_cases ho : o ∈ t
        · exact ⟨o, ho, Or.inl rfl⟩
        · obtain ⟨a, a1, a2⟩ := hcon _ (up t (mem_away.2 ⟨ht, ho⟩))
          exact ⟨a.1, Finset.mem_subtype.1 a1, Or.inr ⟨a, a2, rfl⟩⟩
  refine key.trans ?_
  rw [Fintype.card_subtype, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun v hv => ?_
    obtain ⟨t, ht, h1⟩ := (Finset.mem_filter.1 hv).2
    by_cases oh : (𝔾).Adj o v
    · exact Finset.mem_union_right _ ((mem_inactive S).2 ⟨oh, t, ht, h1⟩)
    · exact Finset.mem_union_left _ (mem_activeRays.2 ⟨⟨fun e => (mem_away.1 ht).2 (e ▸ h1), oh⟩, Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨(mem_away.1 ht).1, h1⟩⟩⟩)
  · rw [Finset.disjoint_left]
    exact fun v h1 h2 => (mem_activeRays.1 h1).1.2 ((mem_inactive S).1 h2).1

/-- **"There are at most five repetitions"**, of active and of inactive rays together; so `q ≤ 5`. -/
theorem twofold_le_five (H : ExternalNine) : (twofold 𝔾 o).card + ((contexts 𝔾 o).card - (inactiveRays 𝔾 o).card) ≤ 5 := by
  have := cover_ge S H; have := slots_count S; have := inactive_le S; omega

/-! ### Section 2: the inputs of the four searches -/

/-- **`q = 5`**: the system gives a form on one of the 13 shapes of 056bb and 056bd, with `b` inactive labels. -/
theorem exists_form_five (hq : (twofold 𝔾 o).card = 5) :
    ∃ T ∈ connectedFive ++ splitFive, ∃ P F, P.card = (contexts 𝔾 o).card ∧ Form (triples T) P F := by
  obtain ⟨T, hT, ι, N, hb⟩ := exists_split S le_rfl hq tables_five
  obtain ⟨F, -, hF⟩ := Split.form S N
  exact ⟨T, hT, _, F, hb, hF⟩

/-- **`q = 4`**: one of the seven shapes of 056bc and 056be. -/
theorem exists_form_four (hq : (twofold 𝔾 o).card = 4) :
    ∃ T ∈ connectedFour ++ splitFour, ∃ P F, P.card = (contexts 𝔾 o).card ∧ Form (triples T) P F := by
  obtain ⟨T, hT, ι, N, hb⟩ := exists_split S (by norm_num) hq tables_four
  obtain ⟨F, -, hF⟩ := Split.form S N
  exact ⟨T, hT, _, F, hb, hF⟩

/-- **The theorem of 056ar.**  Let exactly nine bases miss `X`, no active ray be in more than two bases, and at most three of the nine bases contain a ray at a right angle to `X`
(`b ≤ 3`).  Then **at most three** active rays are in two bases, and the nine bases use at least `24 - b` active rays.  The multiplicity of `X`, the number of rays and
the multiplicities of the rays at a right angle to `X` are arbitrary. -/
theorem at_most_three (H : Searches) (H' : ExternalNine) (hb : (contexts 𝔾 o).card ≤ 3) :
    (twofold 𝔾 o).card ≤ 3 ∧ 24 ≤ (activeRays 𝔾 o).card + (contexts 𝔾 o).card := by
  have h5 := twofold_le_five S H'
  have h2 := two_le_contexts S
  have hc := slots_count S
  have : (twofold 𝔾 o).card ≤ 3 := by
    by_contra hcon
    rcases (by omega : (twofold 𝔾 o).card = 5 ∨ (twofold 𝔾 o).card = 4) with q | q
    · obtain ⟨T, hT, P, F, hP, hF⟩ := exists_form_five S q
      exact (List.mem_append.1 hT).elim (fun h => H.connected_five T h P F (by omega) hF) fun h => H.split_five T h P F (by omega) hF
    · obtain ⟨T, hT, P, F, hP, hF⟩ := exists_form_four S q
      exact (List.mem_append.1 hT).elim (fun h => H.connected_four T h P F (by omega) hF) fun h => H.split_four T h P F (by omega) hF
  exact ⟨this, by omega⟩

/-! ### Section 3 -/

/-- The mates of `X`: two for each of its bases. -/
theorem mates_card : (Finset.univ.filter fun y => Mate 𝔾 o y).card = 2 * mul 𝔾 o := by
  have e : (Finset.univ.filter fun y => Mate 𝔾 o y) = ((bases 𝔾).filter fun t => o ∈ t).biUnion fun t => t.erase o := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase]
    exact ⟨fun ⟨h, t, ht, a, b⟩ => ⟨t, ⟨ht, a⟩, h.ne', b⟩, fun ⟨t, ⟨ht, a⟩, n, b⟩ => ⟨(mem_bases.1 ht).1 _ a _ b n.symm, t, ht, a, b⟩⟩
  rw [e, Finset.card_biUnion, Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  · rfl
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.1 ht).2, (mem_bases.1 (Finset.mem_filter.1 ht).1).2]
  · intro t ht t' ht' n
    rw [Function.onFun, Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    obtain ⟨t3, t4⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht')
    exact n (base_eq (noSquare S.ks) t1 t3 (Finset.mem_erase.1 h1).1 (Finset.mem_erase.1 h1).2 t2 (Finset.mem_erase.1 h2).2 t4)

/-- `X`, its `2 R(X)` mates, its `e` extra neighbours and the active rays of the nine bases are different rays. -/
theorem order_ge : 1 + 2 * mul 𝔾 o + extraDeg 𝔾 o + (activeRays 𝔾 o).card ≤ Fintype.card V := by
  rw [← mates_card S]
  unfold extraDeg
  have d1 : Disjoint (Finset.univ.filter fun y => Mate 𝔾 o y) (Finset.univ.filter fun y => Extra 𝔾 o y) :=
    Finset.disjoint_left.2 fun y h1 h2 => (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2.2
  have d2 : Disjoint ((Finset.univ.filter fun y => Mate 𝔾 o y) ∪ Finset.univ.filter fun y => Extra 𝔾 o y) (activeRays 𝔾 o) :=
    Finset.disjoint_left.2 fun y h1 h2 => (mem_activeRays.1 h2).1.2 ((Finset.mem_union.1 h1).elim (fun h => (Finset.mem_filter.1 h).2.1) fun h => (Finset.mem_filter.1 h).2.1)
  have d3 : o ∉ ((Finset.univ.filter fun y => Mate 𝔾 o y) ∪ Finset.univ.filter fun y => Extra 𝔾 o y) ∪ activeRays 𝔾 o := fun h => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases h with (h | h) | h
    exacts [h.1.ne rfl, h.1.ne rfl, (mem_activeRays.1 h).1.1 rfl]
  have := Finset.card_le_univ (insert o (((Finset.univ.filter fun y => Mate 𝔾 o y) ∪ Finset.univ.filter fun y => Extra 𝔾 o y) ∪ activeRays 𝔾 o))
  rw [Finset.card_insert_of_notMem d3, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1] at this
  omega

/-- **`n ≥ 1 + 2r + e + 24 - b ≥ 22 + 2r + e`** if `b ≤ 3`. -/
theorem rays_ge (H : Searches) (H' : ExternalNine) (hb : (contexts 𝔾 o).card ≤ 3) :
    1 + 2 * mul 𝔾 o + extraDeg 𝔾 o + 24 ≤ Fintype.card V + (contexts 𝔾 o).card ∧ 22 + 2 * mul 𝔾 o + extraDeg 𝔾 o ≤ Fintype.card V := by
  have := order_ge S; have := (at_most_three S H H' hb).2; omega

/-- **The equality profile**: `r ≥ 4`, at most 30 rays and `b ≤ 3` force `n = 30`, `r = 4`, `b = 3`, `e = 0`, `q = 3`. -/
theorem equality_profile (H : Searches) (H' : ExternalNine) (hb : (contexts 𝔾 o).card ≤ 3) (h4 : 4 ≤ mul 𝔾 o) (h30 : Fintype.card V ≤ 30) :
    Fintype.card V = 30 ∧ mul 𝔾 o = 4 ∧ (contexts 𝔾 o).card = 3 ∧ extraDeg 𝔾 o = 0 ∧ (twofold 𝔾 o).card = 3 := by
  have := order_ge S; have := at_most_three S H H' hb; have := slots_count S; omega

/-- **"The bound `t(X) ≥ 5` of 024d gives `b ≤ 4`"** (024d is proved in Lean, `FiveUntouched`). -/
theorem contexts_le_four (h30 : Fintype.card V ≤ 30) : (contexts 𝔾 o).card ≤ 4 := by
  have a := five_free S.ks h30 o
  have b := nine_away S
  have c : free 𝔾 o ⊆ away 𝔾 o \ contexts 𝔾 o := fun t ht => by
    obtain ⟨h1, h2⟩ := mem_free.1 ht
    refine Finset.mem_sdiff.2 ⟨mem_away.2 ⟨h1, fun ho => ?_⟩, fun h => ?_⟩
    · obtain ⟨y, hy, n, -⟩ := third h1 o o
      exact h2 y hy ((mem_bases.1 h1).1 _ ho _ hy n.symm)
    · obtain ⟨-, y, hy, oy⟩ := mem_contexts.1 h; exact h2 y hy oy
  have d := Finset.card_le_card c
  have sub : contexts 𝔾 o ⊆ away 𝔾 o := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset sub] at d
  have := Finset.card_le_card sub
  omega

end

/-- The situation from the number of bases. -/
lemma Nine.of (hK : IsKS x) {r : ℕ} (hT : (bases 𝔾).card = r + 9) (hr : mul 𝔾 o = r) (low : ∀ v, Act 𝔾 o v → mul 𝔾 v ≤ 2) : Nine x o := ⟨hK, by rw [hT, hr], low⟩

/-- **13 bases, 29 rays**: a fourfold ray requires `b = 4`, if every ray that is not at a right angle to it is in at most two bases. -/
theorem thirteen_twentynine (H : Searches) (H' : ExternalNine) (hK : IsKS x) (hT : (bases 𝔾).card = 13) (hn : Fintype.card V = 29) (h4 : mul 𝔾 o = 4)
    (low : ∀ v, Act 𝔾 o v → mul 𝔾 v ≤ 2) : (contexts 𝔾 o).card = 4 := by
  have S := Nine.of hK (r := 4) hT h4 low
  have := contexts_le_four S (by omega)
  by_contra n
  have := equality_profile S H H' (by omega) h4.ge (by omega)
  omega

/-- **13 bases, 30 rays**: a fourfold ray requires `b = 4` or the equality profile. -/
theorem thirteen_thirty (H : Searches) (H' : ExternalNine) (hK : IsKS x) (hT : (bases 𝔾).card = 13) (hn : Fintype.card V = 30) (h4 : mul 𝔾 o = 4)
    (low : ∀ v, Act 𝔾 o v → mul 𝔾 v ≤ 2) : (contexts 𝔾 o).card = 4 ∨ ((contexts 𝔾 o).card = 3 ∧ extraDeg 𝔾 o = 0 ∧ (twofold 𝔾 o).card = 3) := by
  have S := Nine.of hK (r := 4) hT h4 low
  have := contexts_le_four S (by omega)
  by_cases n : (contexts 𝔾 o).card = 4
  · exact Or.inl n
  · exact Or.inr (equality_profile S H H' (by omega) h4.ge (by omega)).2.2

/-- **14 bases, at most 30 rays**: a fivefold ray requires `b = 4`. -/
theorem fourteen (H : Searches) (H' : ExternalNine) (hK : IsKS x) (hT : (bases 𝔾).card = 14) (hn : Fintype.card V ≤ 30) (h5 : mul 𝔾 o = 5)
    (low : ∀ v, Act 𝔾 o v → mul 𝔾 v ≤ 2) : (contexts 𝔾 o).card = 4 := by
  have S := Nine.of hK (r := 5) hT h5 low
  have := contexts_le_four S hn
  by_contra n
  have := equality_profile S H H' (by omega) (by omega) hn
  omega

/-- **More general than the last point**: whatever `T` is, at most 30 rays and `R(X) ≥ 5` require `b = 4`. -/
theorem five_or_more (S : Nine x o) (H : Searches) (H' : ExternalNine) (hn : Fintype.card V ≤ 30) (h5 : 5 ≤ mul 𝔾 o) : (contexts 𝔾 o).card = 4 := by
  have := contexts_le_four S hn
  by_contra n
  have := equality_profile S H H' (by omega) (by omega) hn
  omega

/-- **Without the four searches**: `n + b ≥ 23 + 2 R(X) + e`; so at most 30 rays give `R(X) ≤ 5`, and `R(X) = 5` needs `29 + e ≤ n`. -/
theorem without_searches (S : Nine x o) (H' : ExternalNine) : 23 + 2 * mul 𝔾 o + extraDeg 𝔾 o ≤ Fintype.card V + (contexts 𝔾 o).card ∧
    (Fintype.card V ≤ 30 → mul 𝔾 o ≤ 5 ∧ (mul 𝔾 o = 5 → 29 + extraDeg 𝔾 o ≤ Fintype.card V)) := by
  have a := order_ge S; have b := slots_count S; have c := twofold_le_five S H'
  refine ⟨by omega, fun hn => ?_⟩
  have := contexts_le_four S hn
  omega

/-- **"In the equality profile, if no ray other than `X` has multiplicity above two, then precisely three mates of `X` occur a second time."** -/
theorem profile_mates (S : Nine x o) (hn : Fintype.card V = 30) (h4 : mul 𝔾 o = 4) (hb : (contexts 𝔾 o).card = 3) (hq : (twofold 𝔾 o).card = 3)
    (low : ∀ v, v ≠ o → mul 𝔾 v ≤ 2) : (Finset.univ.filter fun y => Mate 𝔾 o y ∧ mul 𝔾 y = 2).card = 3 := by
  have a := order_ge S
  have b := slots_count S
  have m := mates_card S
  have T : (bases 𝔾).card = 13 := by rw [S.nine, h4]
  have tot : ∑ v, mul 𝔾 v = 39 := by
    unfold mul SixResidual.times
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have : ∀ t ∈ bases 𝔾, (∑ v, if v ∈ t then 1 else 0) = 3 := fun t ht => by
      rw [← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.card_eq_sum_ones]; exact (mem_bases.1 ht).2
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, T]
  -- the 30 rays
  set M := Finset.univ.filter fun y => Mate 𝔾 o y with hM
  have d2 : Disjoint M (activeRays 𝔾 o) := Finset.disjoint_left.2 fun y h1 h2 => (mem_activeRays.1 h2).1.2 (Finset.mem_filter.1 h1).2.1
  have d3 : o ∉ M ∪ activeRays 𝔾 o := fun h => by
    rcases Finset.mem_union.1 h with h | h
    exacts [(Finset.mem_filter.1 h).2.1.ne rfl, (mem_activeRays.1 h).1.1 rfl]
  have all : insert o (M ∪ activeRays 𝔾 o) = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    rw [Finset.card_insert_of_notMem d3, Finset.card_union_of_disjoint d2]; omega
  rw [← all, Finset.sum_insert d3, Finset.sum_union d2, h4] at tot
  have sum : ∀ A : Finset V, (∀ v ∈ A, mul 𝔾 v = 1 ∨ mul 𝔾 v = 2) → ∑ v ∈ A, mul 𝔾 v = A.card + (A.filter fun v => mul 𝔾 v = 2).card := fun A hA => by
    rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => by rcases hA v hv with h | h <;> simp [h]
  rw [sum M fun v hv => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hv).2
      have := together_mul h2
      have := low v h1.ne'
      omega,
    sum (activeRays 𝔾 o) fun v hv => by
      obtain ⟨h1, h2⟩ := mem_activeRays.1 hv
      have := S.low v h1
      omega] at tot
  have e1 : M.filter (fun v => mul 𝔾 v = 2) = Finset.univ.filter fun y => Mate 𝔾 o y ∧ mul 𝔾 y = 2 := by rw [hM, Finset.filter_filter]
  have e2 : (activeRays 𝔾 o).filter (fun v => mul 𝔾 v = 2) = twofold 𝔾 o := by
    ext v
    rw [Finset.mem_filter, mem_activeRays]
    unfold twofold
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  rw [e1, e2] at tot
  omega

end NineTransfer
