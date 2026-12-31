import ClosedNeighbourhood.Criterion

/-! # Consequences for the set of all rows of a Kochen-Specker system -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide

namespace ClosedNeighbourhood

variable {V : Type} {x : V → E} {v : V} {S W A c : Set V}

/-- **Every row has `P` nonempty and an obstruction.** -/
theorem row_blocked (hx : IsKS x) (hS : IsRow x v S) : (mustOne x v S).Nonempty ∧ (obstructions x v S).Nonempty := by
  have hr := hx.isRays
  have no : ∀ c, ¬IsColouring x (∅ᶜ : Set V) c := fun c hc => (isKS_iff.1 hx).2 ⟨c, by rwa [Set.compl_empty] at hc⟩
  constructor
  · by_contra h
    obtain ⟨c, hc, -⟩ := (extendsOne_iff hr (Set.empty_subset _) hS).2 (by rw [Set.not_nonempty_iff_eq_empty.1 h])
    exact no c hc
  · by_contra h
    obtain ⟨c, hc, -⟩ := (extendsZero_iff hr (Set.empty_subset _) hS).2 fun l hl => absurd ⟨l, hl⟩ h
    exact no c hc

/-- All obstructions contain `h`: there is one obstruction. -/
theorem single_obstruction (hx : IsKS x) (hS : IsRow x v S) {h : V} :
    (∀ l ∈ obstructions x v S, (l ∩ {h}).Nonempty) ↔ ∃ l, obstructions x v S = {l} ∧ h ∈ l := by
  constructor
  · intro H
    obtain ⟨l, hl⟩ := (row_blocked hx hS).2
    have mem : ∀ m ∈ obstructions x v S, h ∈ m := fun m hm => by obtain ⟨g, hg, rfl⟩ := H m hm; exact hg
    refine ⟨l, Set.eq_singleton_iff_unique_mem.2 ⟨hl, fun m hm => ?_⟩, mem l hl⟩
    exact obstructions_disjoint hx.isRays hm hl (mem m hm) (mem l hl)
  · rintro ⟨l, e, hl⟩ m hm
    rw [e] at hm
    obtain rfl : m = l := hm
    exact ⟨h, hl, rfl⟩

/-- **One deleted ray, `v = 1`**: possible exactly when some row has `P = {h}`. -/
theorem delete_one_iff (hx : IsKS x) {h : V} (vh : Orth x v h) :
    (∃ c, IsColouring x {h}ᶜ c ∧ v ∈ c) ↔ ∃ S, IsRow x v S ∧ mustOne x v S = {h} := by
  rw [one_possible_iff hx.isRays (Set.singleton_subset_iff.2 vh)]
  refine exists_congr fun S => and_congr_right fun hS => ⟨fun h1 => ?_, fun h1 => h1.subset⟩
  exact (Set.subset_singleton_iff_eq.1 h1).resolve_left (row_blocked hx hS).1.ne_empty

/-- **One deleted ray, `v = 0`**: possible exactly when some row has one obstruction only, and it contains `h`. -/
theorem delete_zero_iff (hx : IsKS x) {h : V} (vh : Orth x v h) :
    (∃ c, IsColouring x {h}ᶜ c ∧ v ∉ c) ↔ ∃ S, IsRow x v S ∧ ∃ l, obstructions x v S = {l} ∧ h ∈ l := by
  rw [zero_possible_iff hx.isRays (Set.singleton_subset_iff.2 vh)]
  exact exists_congr fun S => and_congr_right fun hS => single_obstruction hx hS

/-- **Every single deletion has a witness among the rows.** -/
theorem single_witness [Fintype V] (hx : RayCritical x) {h : V} (vh : Orth x v h) :
    ∃ S, IsRow x v S ∧ (mustOne x v S = {h} ∨ ∃ l, obstructions x v S = {l} ∧ h ∈ l) := by
  obtain ⟨c, hc⟩ := colouring_of_needed (A := ({h}ᶜ : Set V)) hx.ks.isRays (hx.needed h) (by simp)
  by_cases hv : v ∈ c
  · obtain ⟨S, h1, h2⟩ := (delete_one_iff hx.ks vh).1 ⟨c, hc, hv⟩; exact ⟨S, h1, Or.inl h2⟩
  · obtain ⟨S, h1, h2⟩ := (delete_zero_iff hx.ks vh).1 ⟨c, hc, hv⟩; exact ⟨S, h1, Or.inr h2⟩

/-- **The exact rule for restoring all of `H` without `v`**: no D and no OO. -/
theorem without_v_iff (hx : IsRays x) (hS : IsRow x v S) :
    (∃ c, IsColouring x {v}ᶜ c ∧ c ∩ active x v = S) ↔ (∀ h ∈ mustOne x v S, h ∉ mustZero x v S) ∧
      ∀ h ∈ mustOne x v S, ∀ k ∈ mustOne x v S, ¬Orth x h k := by
  have hA : active x v ⊆ {v}ᶜ := fun a ha => ha.1
  constructor
  · rintro ⟨c, hc, e⟩
    exact ⟨fun h h1 h2 => mustZero_not_mem hx hc e h2 (mustOne_mem hA hc e h1 (hor_ne hx h1.1)), fun h h1 k h2 =>
      col_indep hx hc (mustOne_mem hA hc e h1 (hor_ne hx h1.1)) (mustOne_mem hA hc e h2 (hor_ne hx h2.1))⟩
  · rintro ⟨H1, H2⟩
    refine ⟨S ∪ mustOne x v S, col_mk ?_ ?_ ?_, ?_⟩
    · rintro a (ha | ha)
      exacts [hA (hS.subset ha), hor_ne hx ha.1]
    · rintro a (ha | ha) b (hb | hb)
      · exact col_indep hx hS ha hb
      · exact fun o => H1 b hb ⟨hb.1, a, ⟨hS.subset ha, orth_symm o⟩, ha⟩
      · exact fun o => H1 a ha ⟨ha.1, b, ⟨hS.subset hb, o⟩, hb⟩
      · exact H2 a ha b hb
    · intro a b d ha hb hd ab ad bd
      refine base_cases (v := v) hx ab ad bd ?_ (fun h p q vh pq e => ?_) (fun k1 k2 k3 => ?_)
      · rintro (rfl | rfl | rfl)
        exacts [absurd rfl ha, absurd rfl hb, absurd rfl hd]
      · have m : ∀ {w}, w ∈ ({h, p, q} : Set V) → w ∈ S ∪ mustOne x v S →
            a ∈ S ∪ mustOne x v S ∨ b ∈ S ∪ mustOne x v S ∨ d ∈ S ∪ mustOne x v S := by
          intro w hw hS
          rw [← e] at hw
          rcases hw with rfl | rfl | rfl
          exacts [Or.inl hS, Or.inr (Or.inl hS), Or.inr (Or.inr hS)]
        by_cases hp : p ∈ S
        · exact m (by simp) (Or.inl hp)
        by_cases hq : q ∈ S
        · exact m (by simp) (Or.inl hq)
        exact m (w := h) (by simp) (Or.inr ⟨vh, p, q, pq, hp, hq⟩)
      · exact (col_hit hS k1 k2 k3 ab ad bd).imp Or.inl (Or.imp Or.inl Or.inl)
    · ext a
      constructor
      · rintro ⟨h | h, h'⟩
        exacts [h, absurd h' (not_active_hor h.1)]
      · exact fun h => ⟨Or.inl h, hS.subset h⟩

/-- **Some row has only ZZ obstructions, at least one.** -/
theorem only_zz [Fintype V] (hx : RayCritical x) (v : V) :
    ∃ S, IsRow x v S ∧ (obstructions x v S).Nonempty ∧ (∀ h ∈ mustOne x v S, h ∉ mustZero x v S) ∧
      ∀ l ∈ obstructions x v S, ∃ h k, Orth x h k ∧ h ∈ mustZero x v S \ mustOne x v S ∧
        k ∈ mustZero x v S \ mustOne x v S ∧ l = {h, k} := by
  have hr := hx.ks.isRays
  obtain ⟨c, hc⟩ := colouring_of_needed (A := ({v}ᶜ : Set V)) hr (hx.needed v) (by simp)
  have hS := row_of (v := v) (fun a ha => ha.1) hc
  obtain ⟨h1, h2⟩ := (without_v_iff hr hS).1 ⟨c, hc, rfl⟩
  refine ⟨_, hS, (row_blocked hx.ks hS).2, h1, ?_⟩
  rintro l (⟨h, a, b, -⟩ | h | ⟨h, k, o, a, b, -⟩)
  exacts [absurd b (h1 h a), h, absurd o (h2 h a.1 k b.1)]

/-! ### Counting rows -/

/-- The obstructions depend only on `P` and `Q`. -/
theorem obstructions_congr {S S' : Set V} (h1 : mustOne x v S = mustOne x v S') (h2 : mustZero x v S = mustZero x v S') :
    obstructions x v S = obstructions x v S' := by
  unfold obstructions; rw [h1, h2]

theorem pair_card (h k : V) : ({h, k} : Set V).ncard ≤ 2 := by
  have := Set.ncard_insert_le h {k}
  rwa [Set.ncard_singleton] at this

/-- An obstruction has at most two rays. -/
theorem obstruction_card {l : Set V} (hl : l ∈ obstructions x v S) : l.ncard ≤ 2 := by
  rcases hl with ⟨h, -, -, rfl⟩ | ⟨h, k, -, -, -, rfl⟩ | ⟨h, k, -, -, -, rfl⟩
  · simp
  · exact pair_card _ _
  · exact pair_card _ _

/-- The single deletions that a state `(P, Q)` witnesses. -/
def witnessed (x : V → E) (v : V) (p : Set V × Set V) : Set V :=
  {h | ∃ S, IsRow x v S ∧ p = (mustOne x v S, mustZero x v S) ∧
    (mustOne x v S = {h} ∨ ∃ l, obstructions x v S = {l} ∧ h ∈ l)}

theorem witnessed_card [Finite V] (p : Set V × Set V) : (witnessed x v p).ncard ≤ 3 := by
  classical
  by_cases hp : ∃ S, IsRow x v S ∧ p = (mustOne x v S, mustZero x v S)
  · obtain ⟨S, hS, rfl⟩ := hp
    have key : ∃ A B : Set V, A.ncard ≤ 1 ∧ B.ncard ≤ 2 ∧ witnessed x v (mustOne x v S, mustZero x v S) ⊆ A ∪ B := by
      refine ⟨{h | mustOne x v S = {h}}, {h | ∃ l, obstructions x v S = {l} ∧ h ∈ l}, ?_, ?_, ?_⟩
      · rw [Set.ncard_le_one (Set.toFinite _)]
        intro a (ha : _ = _) b (hb : _ = _)
        exact Set.singleton_injective (ha.symm.trans hb)
      · by_cases hl : ∃ l, obstructions x v S = {l}
        · obtain ⟨l, e⟩ := hl
          refine (Set.ncard_le_ncard (t := l) ?_ (Set.toFinite _)).trans (obstruction_card (S := S) (x := x) (v := v) (by rw [e]; rfl))
          rintro h ⟨m, e', hm⟩
          rwa [Set.singleton_injective (e.symm.trans e')]
        · rw [show {h | ∃ l, obstructions x v S = {l} ∧ h ∈ l} = ∅ from
            Set.eq_empty_of_forall_notMem fun h ⟨l, e, _⟩ => hl ⟨l, e⟩]
          simp
      · rintro h ⟨S', -, e, k⟩
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [obstructions_congr e1 e2]
        change mustOne x v S = {h} ∨ _
        rw [e1]; exact k
    obtain ⟨A, B, hA, hB, hs⟩ := key
    have := Set.ncard_le_ncard hs (Set.toFinite _)
    have := Set.ncard_union_le A B
    omega
  · rw [show witnessed x v p = ∅ from Set.eq_empty_of_forall_notMem fun h ⟨S, h1, h2, _⟩ => hp ⟨S, h1, h2⟩]
    simp

/-- **At least `⌈d(v)/3⌉` different states.** -/
theorem degree_le_states [Fintype V] (hx : RayCritical x) (v : V) : (horizontal x v).ncard ≤ 3 * (states x v).ncard := by
  classical
  have hs : horizontal x v ⊆ ⋃ p ∈ (states x v).toFinite.toFinset, witnessed x v p := by
    intro h vh
    obtain ⟨S, h1, h2⟩ := single_witness hx vh
    exact Set.mem_iUnion₂.2 ⟨_, (Set.Finite.mem_toFinset _).2 ⟨S, h1, rfl⟩, S, h1, rfl, h2⟩
  calc (horizontal x v).ncard ≤ (⋃ p ∈ (states x v).toFinite.toFinset, witnessed x v p).ncard :=
        Set.ncard_le_ncard hs (Set.toFinite _)
    _ ≤ ∑ p ∈ (states x v).toFinite.toFinset, (witnessed x v p).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ (states x v).toFinite.toFinset.card * 3 := Finset.sum_le_card_nsmul _ _ _ fun p _ => witnessed_card p
    _ = 3 * (states x v).ncard := by rw [Set.ncard_eq_toFinset_card _ (states x v).toFinite, mul_comm]

/-- An obstruction with an unpaired ray is a D: the ray is in `P`. -/
theorem unpaired_obstruction {h : V} (hh : h ∈ unpaired x v) {l : Set V} (hl : l ∈ obstructions x v S) (h1 : h ∈ l) :
    h ∈ mustOne x v S := by
  rcases hl with ⟨g, g1, -, rfl⟩ | ⟨g, k, o, g1, g2, rfl⟩ | ⟨g, k, -, g1, g2, rfl⟩
  · obtain rfl : h = g := h1; exact g1
  · rcases h1 with rfl | rfl
    exacts [absurd o (hh.2 k g2.1.1), absurd (orth_symm o) (hh.2 g g1.1.1)]
  · rcases h1 with rfl | rfl
    exacts [g1.1, g2.1]

/-- **Two unpaired horizontal rays never use the same state**, so there are at least `d(v) - 2 r(v)` states. -/
theorem unpaired_le_states [Fintype V] (hx : RayCritical x) (v : V) : (unpaired x v).ncard ≤ (states x v).ncard := by
  classical
  choose! f h1 h2 using fun h (vh : Orth x v h) => single_witness (v := v) hx vh
  refine Set.ncard_le_ncard_of_injOn (fun h => (mustOne x v (f h), mustZero x v (f h))) (fun h hh => ⟨f h, h1 h hh.1, rfl⟩)
    (fun h hh k hk e => ?_) (Set.toFinite _)
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e3 := obstructions_congr e1 e2
  have hD : ∀ g ∈ unpaired x v, g ∈ mustOne x v (f g) := by
    intro g hg
    rcases h2 g hg.1 with k | ⟨l, k, hl⟩
    · rw [k]; rfl
    · exact unpaired_obstruction hg (by rw [k]; rfl) hl
  rcases h2 h hh.1 with k1 | ⟨l, k1, hl⟩
  · have := hD k hk
    rw [← e1, k1] at this; exact this.symm
  rcases h2 k hk.1 with k2 | ⟨m, k2, hm⟩
  · have := hD h hh
    rw [e1, k2] at this; exact this
  -- both use the same single obstruction, which is a D
  obtain rfl : l = m := Set.singleton_injective (k1.symm.trans (e3.trans k2))
  have hl' : l ∈ obstructions x v (f h) := by rw [k1]; rfl
  rcases hl' with ⟨g, -, -, rfl⟩ | ⟨g, g', o, a, b, rfl⟩ | ⟨g, g', o, a, b, rfl⟩
  · exact (hl : h = g).trans (hm : k = g).symm
  all_goals
    rcases hl with rfl | rfl
    exacts [absurd o (hh.2 _ b.1.1), absurd (orth_symm o) (hh.2 _ a.1.1)]

/-! ### The least number of deleted rays for one row -/

/-- **`|P|` rays must be deleted for `v = 1`**, and that is enough. -/
theorem least_one [Finite V] (hx : IsRays x) (hS : IsRow x v S) :
    IsLeast {n | ∃ W ⊆ horizontal x v, W.ncard = n ∧ ExtendsOne x v W S} (mustOne x v S).ncard := by
  refine ⟨⟨mustOne x v S, fun h k => k.1, rfl, (extendsOne_iff hx (fun h k => k.1) hS).2 subset_rfl⟩, ?_⟩
  rintro n ⟨W, hW, rfl, h⟩
  exact Set.ncard_le_ncard ((extendsOne_iff hx hW hS).1 h) (Set.toFinite _)

/-- **As many rays as obstructions must be deleted for `v = 0`**, and that is enough. -/
theorem least_zero [Finite V] (hx : IsRays x) (hS : IsRow x v S) :
    IsLeast {n | ∃ W ⊆ horizontal x v, W.ncard = n ∧ ExtendsZero x v W S} (obstructions x v S).ncard := by
  classical
  have : Nonempty V := ⟨v⟩
  have low : ∀ W ⊆ horizontal x v, ExtendsZero x v W S → (obstructions x v S).ncard ≤ W.ncard := by
    intro W hW h
    choose! f hf using (extendsZero_iff hx hW hS).1 h
    exact Set.ncard_le_ncard_of_injOn f (fun l hl => (hf l hl).2) (fun l hl m hm e =>
      obstructions_disjoint hx hl hm (hf l hl).1 (e ▸ (hf m hm).1)) (Set.toFinite _)
  constructor
  · choose! f hf using fun l (hl : l ∈ obstructions x v S) => (obstruction_hor hl).2
    have hW : f '' obstructions x v S ⊆ horizontal x v := by
      rintro _ ⟨l, hl, rfl⟩; exact (obstruction_hor hl).1 (hf l hl)
    have he : ExtendsZero x v (f '' obstructions x v S) S := (extendsZero_iff hx hW hS).2 fun l hl => ⟨f l, hf l hl, l, hl, rfl⟩
    exact ⟨_, hW, le_antisymm (Set.ncard_image_le (Set.toFinite _)) (low _ hW he), he⟩
  · rintro n ⟨W, hW, rfl, h⟩
    exact low W hW h

end ClosedNeighbourhood
