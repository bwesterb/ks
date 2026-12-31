import ThirtyContacts.Statement

/-!
# Section 1 of 056bp21: the count `I + J + D = 36 - E` and the base of three repeats

READ THIS.  `count`: `2I + 2J + 2D + 2E = 72`.  `meeting_ge`: `I ≥ 27 - |R|`.  `no_three_repeats`: with at least 29 contacts no base has all its three rays in a second base.
`no_external`: then no three pairwise disjoint bases contain three rays at right angles.  About graphs only; nothing is assumed.
-/

open Finset

namespace ThirtyContacts

section
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {b : Fin 9 → Finset V}

/-- A triangle that contains two rays of a base is the base. -/
theorem Nine.third (N : Nine G b) {k : Fin 9} {u v w : V} (hu : u ∈ b k) (hv : v ∈ b k) (uv : u ≠ v) (uw : G.Adj u w) (vw : G.Adj v w) : w ∈ b k := by
  obtain ⟨z, hz, zu, zv⟩ : ∃ z ∈ b k, z ≠ u ∧ z ≠ v := by
    by_contra h; push Not at h
    have : b k ⊆ {u, v} := fun z hz => by
      rw [mem_insert, mem_singleton]; by_cases e : z = u
      · exact Or.inl e
      · exact Or.inr (h z hz e)
    have := (card_le_card this).trans card_le_two
    rw [N.card] at this; omega
  rw [N.square u v w z uv uw vw (N.base k u hu z hz zu.symm) (N.base k v hv z hz zv.symm)]; exact hz

/-- Two different bases have at most one common ray. -/
theorem Nine.common (N : Nine G b) {k l : Fin 9} (kl : k ≠ l) {u v : V} (uk : u ∈ b k) (ul : u ∈ b l) (vk : v ∈ b k) (vl : v ∈ b l) : u = v := by
  by_contra uv
  refine kl (N.inj (eq_of_subset_of_card_le (fun w hw => ?_) (by rw [N.card, N.card])))
  by_cases e : w = u
  · rw [e]; exact ul
  by_cases e' : w = v
  · rw [e']; exact vl
  exact N.third ul vl uv (N.base k u uk w hw (Ne.symm e)) (N.base k v vk w hw (Ne.symm e'))

/-- **Two disjoint bases witness at most one right angle.** -/
theorem Nine.one (N : Nine G b) {k l : Fin 9} (d : Disjoint (b k) (b l)) {u v u' v' : V} (hu : u ∈ b k) (hv : v ∈ b l) (hu' : u' ∈ b k) (hv' : v' ∈ b l) (h : G.Adj u v) (h' : G.Adj u' v') :
    u = u' ∧ v = v' := by
  have no : ∀ w ∈ b k, w ∈ b l → False := fun w h1 h2 => disjoint_left.1 d h1 h2
  by_cases e : u = u'
  · subst e; refine ⟨rfl, ?_⟩
    by_contra e
    exact no u hu (N.third hv hv' e h.symm h'.symm)
  · exfalso
    by_cases e' : v = v'
    · subst e'; exact no v (N.third hu hu' e h h') hv
    · have := N.square u v' v u' (fun k => no u hu (k ▸ hv')) h (N.base l v' hv' v hv (Ne.symm e')) (N.base k u hu u' hu' e) h'.symm
      exact no v (this ▸ hu') hv

/-- The ordered pairs of disjoint bases with a contact. -/
noncomputable def touching (G : SimpleGraph V) (b : Fin 9 → Finset V) : Finset (Fin 9 × Fin 9) := univ.filter fun p => Touching G b p.1 p.2

theorem touching_symm {k l : Fin 9} (h : Touching G b k l) : Touching G b l k := ⟨h.1.symm, let ⟨u, hu, v, hv, e⟩ := h.2; ⟨v, hv, u, hu, e.symm⟩⟩

/-- Each ordered pair of touching bases belongs to exactly one contact. -/
theorem sum_witnesses (N : Nine G b) : ∑ p ∈ univ.filter (fun p : V × V => IsContact G b p.1 p.2), (witnesses b p.1 p.2).card = (touching G b).card := by
  rw [← card_biUnion]
  · congr 1; ext ⟨k, l⟩
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, witnesses, touching, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨a, -⟩, hu, hv, d⟩; exact ⟨d, u, hu, v, hv, a⟩
    · rintro ⟨d, u, hu, v, hv, a⟩; exact ⟨u, v, ⟨a, k, l, hu, hv, d⟩, hu, hv, d⟩
  · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' ne
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h h'
    refine disjoint_left.2 fun ⟨k, l⟩ h1 h2 => ne ?_
    simp only [witnesses, mem_filter, mem_univ, true_and] at h1 h2
    obtain ⟨e, e'⟩ := N.one h1.2.2 h1.1 h1.2.1 h2.1 h2.2.1 h.1 h'.1
    rw [e, e']

theorem witnesses_pos {u v : V} (h : IsContact G b u v) : 1 ≤ (witnesses b u v).card :=
  let ⟨_, k, l, h1, h2, h3⟩ := h; card_pos.2 ⟨(k, l), by simp only [witnesses, mem_filter, mem_univ, true_and]; exact ⟨h1, h2, h3⟩⟩

theorem two_contacts : (univ.filter fun p : V × V => IsContact G b p.1 p.2).card = 2 * numContacts G b := by
  unfold numContacts
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  refine sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij' (fun p _ => p.2) (fun w _ => (v, w)) ?_ ?_ ?_ ?_
  · rintro ⟨u, w⟩ h; simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨h, rfl⟩ := h; rw [SimpleGraph.mem_neighborFinset]; exact h
  · intro w h; rw [SimpleGraph.mem_neighborFinset] at h
    simp only [mem_filter, mem_univ, true_and, and_true]; exact h
  · rintro ⟨u, w⟩ h; simp only [mem_filter] at h; exact Prod.ext h.2.symm rfl
  · intro w _; rfl

/-- A symmetric relation holds for twice as many ordered pairs as pairs `k < l`. -/
theorem ordered (R : Fin 9 → Fin 9 → Prop) (s : ∀ k l, R k l → R l k) [DecidablePred fun p : Fin 9 × Fin 9 => p.1 ≠ p.2 ∧ R p.1 p.2]
    {i : DecidablePred fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ R p.1 p.2} : (univ.filter fun p : Fin 9 × Fin 9 => p.1 ≠ p.2 ∧ R p.1 p.2).card = 2 * (univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ R p.1 p.2).card := by
  have e : (univ.filter fun p : Fin 9 × Fin 9 => p.2 < p.1 ∧ R p.1 p.2).card = (univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ R p.1 p.2).card :=
    card_bij' (fun p _ => p.swap) (fun p _ => p.swap) (fun p h => by simp only [mem_filter, mem_univ, true_and] at h ⊢; exact ⟨h.1, s _ _ h.2⟩)
      (fun p h => by simp only [mem_filter, mem_univ, true_and] at h ⊢; exact ⟨h.1, s _ _ h.2⟩) (fun _ _ => rfl) fun _ _ => rfl
  rw [two_mul]; nth_rw 2 [← e]
  rw [← card_union_of_disjoint (disjoint_left.2 fun p h1 h2 => by simp only [mem_filter] at h1 h2; exact lt_asymm h1.2.1 h2.2.1)]
  congr 1; ext p
  simp only [mem_filter, mem_union, mem_univ, true_and]
  rw [← or_and_right, ne_iff_lt_or_gt]

theorem not_disjoint_self (N : Nine G b) (k : Fin 9) : ¬Disjoint (b k) (b k) := fun h => by
  have := N.card k; rw [(disjoint_self_iff_empty _).1 h, card_empty] at this; omega

/-- **`I + J + (touching pairs) = 36`.** -/
theorem pairs (N : Nine G b) : 2 * numMeeting b + 2 * numMisses G b + (touching G b).card = 72 := by
  unfold numMeeting numMisses
  rw [← ordered (fun k l => ¬Disjoint (b k) (b l)) fun _ _ h k => h k.symm, ← ordered (fun k l => Disjoint (b k) (b l) ∧ ¬Touching G b k l) fun _ _ h => ⟨h.1.symm, fun k => h.2 (touching_symm k)⟩]
  have t : touching G b = univ.filter fun p : Fin 9 × Fin 9 => p.1 ≠ p.2 ∧ Touching G b p.1 p.2 := by
    ext p; simp only [touching, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨fun e => not_disjoint_self N p.1 (by have := h.1; rwa [← e] at this), h⟩, fun h => h.2⟩
  rw [t, ← card_union_of_disjoint, ← card_union_of_disjoint]
  · rw [show (72 : ℕ) = (univ.filter fun p : Fin 9 × Fin 9 => p.1 ≠ p.2).card by decide]
    congr 1; ext p; simp only [mem_filter, mem_union, mem_univ, true_and]
    by_cases d : Disjoint (b p.1) (b p.2) <;> by_cases c : Touching G b p.1 p.2 <;> simp [d, c]
  · refine disjoint_left.2 fun p h1 h2 => ?_
    simp only [mem_filter, mem_union, mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1
    · exact h1.2 h2.2.1
    · exact h1.2.2 h2.2
  · refine disjoint_left.2 fun p h1 h2 => ?_
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact h1.2 h2.2.1

/-- **Section 1, the count**: `I + J + D = 36 - E`, all terms doubled. -/
theorem count (N : Nine G b) : 2 * numMeeting b + 2 * numMisses G b + twiceExcess G b + 2 * numContacts G b = 72 := by
  have e : twiceExcess G b + 2 * numContacts G b = (touching G b).card := by
    rw [← two_contacts, ← sum_witnesses N, twiceExcess, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun p h => Nat.sub_add_cancel (witnesses_pos (mem_filter.1 h).2)
  have := pairs N; omega

theorem mult_pos (N : Nine G b) (v : V) : 1 ≤ mult b v := let ⟨k, h⟩ := N.cover v; card_pos.2 ⟨k, mem_filter.2 ⟨mem_univ _, h⟩⟩

theorem sum_mult (N : Nine G b) : ∑ v, mult b v = 27 := by
  unfold mult
  simp only [card_filter]; rw [sum_comm]
  simp only [← card_filter, filter_mem_eq_inter, univ_inter, N.card]; rfl

/-- `r = Σ (a(x) - 1) = 27 - |R|`. -/
theorem sum_excess (N : Nine G b) : ∑ v, (mult b v - 1) + Fintype.card V = 27 := by
  rw [← sum_mult N, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => Nat.sub_add_cancel (mult_pos N v)

/-- `I = Σ binomial(a(x), 2)`, doubled. -/
theorem twice_meeting (N : Nine G b) : 2 * numMeeting b = ∑ v, mult b v * (mult b v - 1) := by
  unfold numMeeting
  rw [← ordered (fun k l => ¬Disjoint (b k) (b l)) fun _ _ h k => h k.symm]
  have e : ∀ v, mult b v * (mult b v - 1) = (univ.filter fun p : Fin 9 × Fin 9 => p.1 ≠ p.2 ∧ v ∈ b p.1 ∧ v ∈ b p.2).card := fun v => by
    rw [Nat.mul_sub_one, mult, ← offDiag_card]
    congr 1; ext p; simp only [mem_offDiag, mem_filter, mem_univ, true_and]; tauto
  simp only [e]
  rw [← card_biUnion]
  · congr 1; ext p; simp only [mem_filter, mem_biUnion, mem_univ, true_and, not_disjoint_iff]
    exact ⟨fun ⟨h, v, h'⟩ => ⟨v, h, h'⟩, fun ⟨v, h, h'⟩ => ⟨h, v, h'⟩⟩
  · intro u _ v _ uv
    refine disjoint_left.2 fun p h1 h2 => uv ?_
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact N.common h1.1 h1.2.1 h1.2.2 h2.2.1 h2.2.2

/-- **`I ≥ r = 27 - |R|`.** -/
theorem meeting_ge (N : Nine G b) : 27 ≤ numMeeting b + Fintype.card V := by
  have h : ∑ v, 2 * (mult b v - 1) ≤ ∑ v, mult b v * (mult b v - 1) := sum_le_sum fun v _ => by
    rcases Nat.lt_or_ge (mult b v) 2 with k | k
    · rw [show mult b v - 1 = 0 by omega]; simp
    · exact Nat.mul_le_mul_right _ k
  rw [← mul_sum, ← twice_meeting N] at h
  have := sum_excess N; omega

/-! ### A base of three repeats -/

/-- The bases through `y` that are disjoint from the base `k`. -/
noncomputable def away (b : Fin 9 → Finset V) (k : Fin 9) (y : V) : ℕ := (univ.filter fun l => y ∈ b l ∧ Disjoint (b k) (b l)).card

/-- The rays outside the base `k` that have a right angle to `x`. -/
noncomputable def outer (G : SimpleGraph V) (b : Fin 9 → Finset V) (k : Fin 9) (x : V) : Finset V := univ.filter fun y => y ∉ b k ∧ G.Adj x y

/-- **The two cases of the text**: the witnesses at `F = b k` of a contact `x y` are paid by `D`, up to `a(y) - 1` if `x y` is in a base. -/
theorem charge (N : Nine G b) {k : Fin 9} {x y : V} (hx : x ∈ b k) (hy : y ∉ b k) (xy : G.Adj x y) (two : 2 ≤ mult b x) :
    away b k y ≤ ((if IsContact G b x y then (witnesses b x y).card - 1 else 0) + if ∃ l, x ∈ b l ∧ y ∈ b l then mult b y - 1 else 0) := by
  by_cases h : ∃ l, x ∈ b l ∧ y ∈ b l
  · rw [ite_eq_left h]
    refine le_trans ?_ (Nat.le_add_left _ _)
    obtain ⟨l, h1, h2⟩ := h
    have : (univ.filter fun l => y ∈ b l ∧ Disjoint (b k) (b l)) ⊆ (univ.filter fun l => y ∈ b l).erase l := fun m hm => by
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hm ⊢
      exact ⟨fun e => disjoint_left.1 hm.2 hx (e ▸ h1), hm.1⟩
    have := card_le_card this
    rwa [card_erase_of_mem (by simp only [mem_filter, mem_univ, true_and]; exact h2)] at this
  · have dis : ∀ m l, x ∈ b m → y ∈ b l → Disjoint (b m) (b l) := fun m l hm hl => disjoint_left.2 fun z zm zl => by
      have zx : z ≠ x := fun e => h ⟨l, e ▸ zl, hl⟩
      have zy : z ≠ y := fun e => h ⟨m, hm, e ▸ zm⟩
      exact h ⟨m, hm, N.third hm zm zx.symm xy (N.base l z zl y hl zy)⟩
    have w : witnesses b x y = (univ.filter fun m => x ∈ b m) ×ˢ (univ.filter fun l => y ∈ b l) := by
      ext p; simp only [witnesses, mem_filter, mem_univ, true_and, mem_product]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, dis _ _ h.1 h.2⟩⟩
    obtain ⟨l, hl⟩ := N.cover y
    have ic : IsContact G b x y := ⟨xy, k, l, hx, hl, dis k l hx hl⟩
    rw [ite_eq_left ic, ite_eq_right h, add_zero, w, card_product]
    have a1 : away b k y ≤ mult b y := card_le_card fun m hm => by simp only [mem_filter, mem_univ, true_and] at hm ⊢; exact hm.1
    have a2 := mult_pos N y
    have a3 : 2 * mult b y ≤ mult b x * mult b y := Nat.mul_le_mul_right _ two
    change _ ≤ mult b x * mult b y - 1
    omega

/-- `s`: the number of other bases that meet the base `k` is `Σ (a(x) - 1)` over its rays. -/
theorem meeting_base (N : Nine G b) (k : Fin 9) : (univ.filter fun l => l ≠ k ∧ ¬Disjoint (b k) (b l)).card = ∑ x ∈ b k, (mult b x - 1) := by
  have e : ∀ x ∈ b k, mult b x - 1 = (univ.filter fun l => l ≠ k ∧ x ∈ b l).card := fun x hx => by
    rw [mult, ← card_erase_of_mem (a := k) (by simp only [mem_filter, mem_univ, true_and]; exact hx)]
    congr 1; ext l; simp only [mem_erase, mem_filter, mem_univ, true_and]
  rw [sum_congr rfl e, ← card_biUnion]
  · congr 1; ext l; simp only [mem_filter, mem_biUnion, mem_univ, true_and, not_disjoint_iff]
    exact ⟨fun ⟨h, x, h1, h2⟩ => ⟨x, h1, h, h2⟩, fun ⟨x, h1, h, h2⟩ => ⟨h, x, h1, h2⟩⟩
  · intro u hu v hv uv
    refine disjoint_left.2 fun l h1 h2 => uv ?_
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact N.common h1.1.symm hu h1.2 hv h2.2

/-- The disjoint bases that miss the base `k` are at most `J`. -/
theorem missed (N : Nine G b) (k : Fin 9) : (univ.filter fun l => Disjoint (b k) (b l) ∧ ¬Touching G b k l).card ≤ numMisses G b := by
  have ne : ∀ l, Disjoint (b k) (b l) → l ≠ k := fun l d e => not_disjoint_self N k (e ▸ d)
  refine card_le_card_of_injOn (fun l => if k < l then (k, l) else (l, k)) (fun l h => ?_) fun l h l' h' e => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h ⊢
    by_cases c : k < l
    · rw [ite_eq_left c]; exact ⟨c, h⟩
    · rw [ite_eq_right c]; exact ⟨lt_of_le_of_ne (not_lt.1 c) (ne l h.1), h.1.symm, fun t => h.2 (touching_symm t)⟩
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h h'
    have n1 := ne l h.1; have n2 := ne l' h'.1
    by_cases c : k < l <;> by_cases c' : k < l' <;> simp only [c, c', ite_true, ite_false, Prod.mk.injEq] at e
    · exact e.2
    · exact absurd e.1.symm n2
    · exact absurd e.1 n1
    · exact e.1

/-- The bases with a contact at `k`: each belongs to a pair `x ∈ b k`, `y ∉ b k`. -/
theorem touched (k : Fin 9) : (univ.filter fun l => Touching G b k l).card ≤ ∑ x ∈ b k, ∑ y ∈ outer G b k x, away b k y := by
  rw [← sum_sigma (b k) (fun x => outer G b k x) fun q => away b k q.2]
  refine le_trans (card_le_card fun l hl => ?_) (card_biUnion_le (s := (b k).sigma fun x => outer G b k x) (t := fun q => univ.filter fun l => q.2 ∈ b l ∧ Disjoint (b k) (b l)))
  simp only [mem_filter, mem_univ, true_and] at hl
  obtain ⟨d, x, hx, y, hy, a⟩ := hl
  simp only [mem_biUnion, mem_sigma, mem_filter, mem_univ, true_and, outer]
  exact ⟨⟨x, y⟩, ⟨hx, fun h => disjoint_left.1 d h hy, a⟩, hy, d⟩

/-- The duplicates of the contacts at the base `k` are part of `D`. -/
theorem duplicates (k : Fin 9) : 2 * ∑ x ∈ b k, ∑ y ∈ outer G b k x, (if IsContact G b x y then (witnesses b x y).card - 1 else 0) ≤ twiceExcess G b := by
  have sy : ∀ x y, (witnesses b x y).card = (witnesses b y x).card := fun x y =>
    card_bij' (fun p _ => p.swap) (fun p _ => p.swap) (fun p h => by simp only [witnesses, mem_filter, mem_univ, true_and] at h ⊢; exact ⟨h.2.1, h.1, h.2.2.symm⟩)
      (fun p h => by simp only [witnesses, mem_filter, mem_univ, true_and] at h ⊢; exact ⟨h.2.1, h.1, h.2.2.symm⟩) (fun _ _ => rfl) fun _ _ => rfl
  set f : V × V → ℕ := fun p => if IsContact G b p.1 p.2 then (witnesses b p.1 p.2).card - 1 else 0 with hf
  have fs : ∀ p : V × V, f p.swap = f p := fun p => by
    have : IsContact G b p.2 p.1 ↔ IsContact G b p.1 p.2 := ⟨fun h => (contactGraph G b).symm.symm _ _ h, fun h => (contactGraph G b).symm.symm _ _ h⟩
    simp only [hf, Prod.fst_swap, Prod.snd_swap, this, sy p.2 p.1]
  set A : Finset (V × V) := univ.filter fun p => p.1 ∈ b k ∧ p.2 ∈ outer G b k p.1 with hA
  have a1 : ∑ x ∈ b k, ∑ y ∈ outer G b k x, f (x, y) = ∑ p ∈ A, f p := by
    rw [sum_sigma']
    exact sum_bij' (fun q _ => (q.1, q.2)) (fun p _ => ⟨p.1, p.2⟩) (fun q h => by simpa [hA] using h) (fun p h => by simpa [hA] using h) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have a2 : ∑ p ∈ A.image Prod.swap, f p = ∑ p ∈ A, f p := by
    rw [sum_image fun p _ q _ h => Prod.swap_injective h]; exact sum_congr rfl fun p _ => fs p
  have dis : Disjoint A (A.image Prod.swap) := disjoint_left.2 fun p h h' => by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 h'
    simp only [hA, mem_filter, mem_univ, true_and, outer] at h hq
    exact hq.2.1 h.1
  change 2 * ∑ x ∈ b k, ∑ y ∈ outer G b k x, f (x, y) ≤ _
  rw [a1, two_mul]; nth_rw 2 [← a2]
  rw [← sum_union dis, twiceExcess, sum_filter]
  exact sum_le_sum_of_subset (subset_univ _)

/-- The part of the bound that is not paid by `D` is at most `r - s`. -/
theorem unpaid (N : Nine G b) (k : Fin 9) :
    ∑ x ∈ b k, ∑ y ∈ outer G b k x, (if ∃ l, x ∈ b l ∧ y ∈ b l then mult b y - 1 else 0) + ∑ x ∈ b k, (mult b x - 1) ≤ ∑ v, (mult b v - 1) := by
  rw [← sum_add_sum_compl (b k) fun v => mult b v - 1, add_comm]
  refine Nat.add_le_add_left ?_ _
  have dis : ((b k : Finset V) : Set V).PairwiseDisjoint fun x => outer G b k x := fun x hx x' hx' ne => disjoint_left.2 fun y h h' => by
    simp only [outer, mem_filter, mem_univ, true_and] at h h'
    exact h.1 (N.third hx hx' ne h.2 h'.2)
  refine le_trans (sum_le_sum fun x _ => sum_le_sum (g := fun y => mult b y - 1) fun y _ => by split_ifs <;> simp) ?_
  rw [← sum_biUnion dis]
  refine sum_le_sum_of_subset fun y h => ?_
  obtain ⟨x, -, h⟩ := mem_biUnion.1 h
  simp only [outer, mem_filter, mem_univ, true_and] at h
  exact mem_compl.2 h.1

/-- **A base of three repeats needs `I + J + D ≥ 8`**, that is, at most 28 contacts. -/
theorem three_repeats_le (N : Nine G b) (h : ThreeRepeats b) : numContacts G b ≤ 28 := by
  obtain ⟨k, hk⟩ := h
  have c := count N
  have i := meeting_ge N; have r := sum_excess N
  have s := meeting_base N k
  have m := missed N k
  have d := duplicates (G := G) (b := b) k
  have u := unpaid N k
  have t : (univ.filter fun l => Touching G b k l).card ≤ ∑ x ∈ b k, ∑ y ∈ outer G b k x, (if IsContact G b x y then (witnesses b x y).card - 1 else 0) +
      ∑ x ∈ b k, ∑ y ∈ outer G b k x, (if ∃ l, x ∈ b l ∧ y ∈ b l then mult b y - 1 else 0) := by
    refine (touched k).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    simp only [outer, mem_filter, mem_univ, true_and] at hy
    exact charge N hx hy.1 hy.2 (hk x hx)
  -- the eight other bases: meeting `k`, missing `k`, touching `k`
  have e : 8 ≤ (univ.filter fun l => l ≠ k ∧ ¬Disjoint (b k) (b l)).card + (univ.filter fun l => Disjoint (b k) (b l) ∧ ¬Touching G b k l).card + (univ.filter fun l => Touching G b k l).card := by
    have : (univ.erase k : Finset (Fin 9)).card = 8 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [← this]
    refine le_trans (card_le_card fun l hl => ?_) ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    simp only [mem_erase, mem_univ, and_true] at hl
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases d : Disjoint (b k) (b l) <;> by_cases c : Touching G b k l <;> simp [d, c, hl]
  omega

/-- **Section 1**: with at least 29 contacts there is no base of three repeats. -/
theorem no_three_repeats (N : Nine G b) (E : 29 ≤ numContacts G b) : ¬ThreeRepeats b := fun h => by have := three_repeats_le N h; omega

/-- **Section 1, the consequence**: without a base of three repeats, no three rays at right angles lie in three pairwise disjoint bases.
(That the second and third base are disjoint is not needed.) -/
theorem no_external (N : Nine G b) (h : ¬ThreeRepeats b) {k l m : Fin 9} (kl : Disjoint (b k) (b l)) (km : Disjoint (b k) (b m)) {u v w : V} (hu : u ∈ b k) (hv : v ∈ b l)
    (hw : w ∈ b m) : ¬(G.Adj u v ∧ G.Adj u w ∧ G.Adj v w) := fun ⟨uv, uw, vw⟩ => by
  obtain ⟨n, hn⟩ := N.all u v w uv uw vw
  have mem : ∀ z, z ∈ b n ↔ z = u ∨ z = v ∨ z = w := fun z => by rw [hn]; simp
  have two : ∀ {z i}, z ∈ b i → z ∈ b n → i ≠ n → 2 ≤ mult b z := fun {z i} h1 h2 h3 => by
    refine le_trans (card_pair h3).ge (card_le_card fun j hj => ?_)
    rw [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact mem_filter.2 ⟨mem_univ _, h1⟩
    · exact mem_filter.2 ⟨mem_univ _, h2⟩
  have nu := (mem u).2 (Or.inl rfl); have nv := (mem v).2 (Or.inr (Or.inl rfl)); have nw := (mem w).2 (Or.inr (Or.inr rfl))
  refine h ⟨n, fun z hz => ?_⟩
  rcases (mem z).1 hz with rfl | rfl | rfl
  · exact two hu nu fun e => disjoint_left.1 kl (e ▸ nv) hv
  · exact two hv nv fun e => disjoint_left.1 kl hu (e ▸ nu)
  · exact two hw nw fun e => disjoint_left.1 km hu (e ▸ nu)

end

end ThirtyContacts
