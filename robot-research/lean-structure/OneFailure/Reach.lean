import OneFailure.Product
import LinearRelations.Size

/-! # What a selection with one failure reaches (section 3), without any computer search -/

open scoped InnerProductSpace
open TriangleRules CosineField SevenPairs LinearRelations

namespace OneFailure

variable {V : Type} {S Y : Set V} {F : Fin 3 → V} {x : V → E}

theorem reached_mono {Z : Set V} (h : Y ⊆ reached x Z) : reached x Y ⊆ reached x Z :=
  reached_least h fun _ _ ha _ hb hab h1 h2 => .perp _ _ _ ha hb hab h1 h2

/-! ### Spreading outside `S`: any set `S` for which every ray outside has a blocker -/

section Spread
variable (bl : ∀ v ∉ S, (blockers (orthGraph x) S v).Nonempty)
include bl

/-- **Knowledge of one ray outside `S` spreads to its neighbours outside `S`.** -/
theorem spread_step (hY : S ⊆ Y) {v w : V} (hv : v ∉ S) (hw : w ∉ S) (h : v ∈ reached x Y) (a : (orthGraph x).Adj v w) : w ∈ reached x Y := by
  obtain ⟨s, hs, ws⟩ := bl w hw
  exact .perp w v s h (subset_reached (hY hs)) (fun e => hv (e ▸ hs)) a.symm ws

theorem spread (hY : S ⊆ Y) {v w : V} (h : v ∈ reached x Y) (hw : w ∈ component x S v) : w ∈ reached x Y := by
  obtain ⟨hv, hw, ⟨p⟩⟩ := hw
  have : ∀ {a b : ↥Sᶜ}, ((orthGraph x).induce Sᶜ).Walk a b → a.1 ∈ reached x Y → b.1 ∈ reached x Y := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons u v _ ad _ ih => exact fun h => ih (spread_step bl hY u.2 v.2 h ad)
  exact this p h

omit bl in
theorem component_symm {v w : V} (h : w ∈ component x S v) : v ∈ component x S w := by
  obtain ⟨h1, h2, h3⟩ := h; exact ⟨h2, h1, h3.symm⟩

omit bl in
theorem component_trans {u v w : V} (h : v ∈ component x S u) (h' : w ∈ component x S v) : w ∈ component x S u := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨h4, h5, h6⟩ := h'; exact ⟨h1, h5, h3.trans h6⟩

omit bl in
theorem component_adj {v w : V} (hv : v ∉ S) (hw : w ∉ S) (a : (orthGraph x).Adj v w) : w ∈ component x S v :=
  ⟨hv, hw, SimpleGraph.Adj.reachable (show ((orthGraph x).induce Sᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from a)⟩

/-- **What `S` reaches**: exactly the components (of the graph of the rays outside `S`) that contain a ray with two blockers.  So the unreached components are
precisely those in which every ray has just one blocker. -/
theorem reached_iff {v : V} (hv : v ∉ S) : v ∈ reached x S ↔ ∃ w ∈ component x S v, ∃ a ∈ blockers (orthGraph x) S w, ∃ b ∈ blockers (orthGraph x) S w, a ≠ b := by
  constructor
  · intro h
    have := reached_least (x := x) (Y := S) (A := S ∪ {v | v ∉ S ∧ ∃ w ∈ component x S v, ∃ a ∈ blockers (orthGraph x) S w, ∃ b ∈ blockers (orthGraph x) S w, a ≠ b})
      Set.subset_union_left (fun v a ha b hb hab h1 h2 => ?_) h
    · exact (this.resolve_left hv).2
    · by_cases hv : v ∈ S
      · exact Or.inl hv
      refine Or.inr ⟨hv, ?_⟩
      rcases ha with ha | ⟨ha, w, hw, r⟩
      · rcases hb with hb | ⟨hb, w, hw, r⟩
        · exact ⟨v, component_self hv, a, ⟨ha, h1⟩, b, ⟨hb, h2⟩, hab⟩
        · exact ⟨w, component_trans (component_adj hv hb h2) hw, r⟩
      · exact ⟨w, component_trans (component_adj hv ha h1) hw, r⟩
  · rintro ⟨w, hw, a, ha, b, hb, hab⟩
    exact spread bl subset_rfl (.perp w a b (subset_reached ha.1) (subset_reached hb.1) hab ha.2 hb.2) (component_symm hw)

end Spread

section
variable (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F)
include hx h

/-- **A ray outside `S` that lies in a base has a blocker** (also for the axes of `F`: otherwise the axis could be added to `S`).  So if every ray is in a base,
`S` is a maximal independent set, although this was not asked for. -/
theorem blocker_of_base {v : V} (hv : v ∉ S) (hb : InBase (orthGraph x) v) : (blockers (orthGraph x) S v).Nonempty := by
  obtain ⟨a, b, hb⟩ := hb
  rcases h.met v a b hb with m | m | m | m
  · exact absurd m hv
  · exact ⟨a, m, hb.1⟩
  · exact ⟨b, m, hb.2.1⟩
  · -- the base is `F`
    have : ∃ i, F i = v := by
      by_contra hn
      push Not at hn
      have m' : ∀ i, F i = a ∨ F i = b := fun i => (m i).resolve_left (hn i)
      have n01 := (h.base 0 1 (by decide)).ne; have n02 := (h.base 0 2 (by decide)).ne; have n12 := (h.base 1 2 (by decide)).ne
      rcases m' 0 with e | e <;> rcases m' 1 with e' | e' <;> rcases m' 2 with e'' | e'' <;> simp_all
    obtain ⟨i, rfl⟩ := this
    exact blockers_nonempty (square_of_ks hx) h (noColouring_of_ks hx) i

/-- `S` and one axis recover the two other axes. -/
theorem axes_reached (hY : S ⊆ reached x Y) {i : Fin 3} (hi : F i ∈ reached x Y) (j : Fin 3) : F j ∈ reached x Y := by
  by_cases hij : j = i
  · exact hij ▸ hi
  obtain ⟨s, hs, a⟩ := blockers_nonempty (square_of_ks hx) h (noColouring_of_ks hx) j
  exact .perp _ (F i) s hi (hY hs) (fun e => h.out i (e ▸ hs)) (h.base j i hij) a

omit hx h in
/-- The leaves of a compulsory pair are reached from `S` alone. -/
theorem Compulsory.reached {i : Fin 3} {s y z : V} (c : Compulsory x S F i s y z) : y ∈ reached x S ∧ z ∈ reached x S := by
  have go : ∀ {y z}, Base (orthGraph x) s y z → BlockedOff (orthGraph x) S (F i) y → y ∈ SevenPairs.reached x S ∧ z ∈ SevenPairs.reached x S := by
    rintro y z hb ⟨a, ha, na, ya⟩
    have as : s ≠ a := fun e => na (e ▸ c.centre.2)
    have hy : y ∈ SevenPairs.reached x S := .perp _ s a (subset_reached c.centre.1) (subset_reached ha) as hb.1.symm ya
    exact ⟨hy, .perp _ s y (subset_reached c.centre.1) hy hb.1.ne hb.2.1.symm hb.2.2.symm⟩
  rcases le_total (cosSq (x (F i)) (x z)) (cosSq (x (F i)) (x y)) with e | e
  · exact go c.base (c.first e)
  · exact (go c.base.swap (c.second e)).symm

/-- **Three different pairs on at least four rays**, all interior, outside `S`, and reached from `S` alone (end of section 1). -/
theorem four_interiors : ∃ A : Finset V, 4 ≤ A.card ∧ (∀ v ∈ A, v ∉ S ∧ Interior (orthGraph x) F v ∧ v ∈ reached x S) ∧
    ∃ s y z : Fin 3 → V, (∀ i, Compulsory x S F i (s i) (y i) (z i) ∧ y i ∈ A ∧ z i ∈ A) ∧
      ∀ i j, i ≠ j → s i ≠ s j ∧ ¬(y i = y j ∧ z i = z j) ∧ ¬(y i = z j ∧ z i = y j) := by
  classical
  have sq := square_of_ks hx
  choose s y z c using compulsory hx h
  have sne : ∀ i j, i ≠ j → s i ≠ s j := fun i j hij e => blocker_one sq h (c i).centre.1 hij (c i).centre.2 (e ▸ (c j).centre.2)
  have pne : ∀ i j, i ≠ j → ¬(y i = y j ∧ z i = z j) ∧ ¬(y i = z j ∧ z i = y j) := fun i j hij => by
    constructor <;> rintro ⟨e1, e2⟩
    · exact sq (s i) (y i) (s j) (z i) (sne i j hij) (c i).base.2.2.ne (c i).base.1 (e1 ▸ (c j).base.1.symm) (e2 ▸ (c j).base.2.1) (c i).base.2.1.symm
    · exact sq (s i) (y i) (s j) (z i) (sne i j hij) (c i).base.2.2.ne (c i).base.1 (e1 ▸ (c j).base.2.1.symm) (e2 ▸ (c j).base.1) (c i).base.2.1.symm
  let A : Finset V := Finset.univ.image y ∪ Finset.univ.image z
  have my : ∀ i, y i ∈ A := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have mz : ∀ i, z i ∈ A := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hA : ∀ v ∈ A, v ∉ S ∧ Interior (orthGraph x) F v ∧ v ∈ reached x S := fun v hv => by
    rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exacts [⟨(c i).outside.1, (c i).interior.1, (c i).reached |>.1⟩, ⟨(c i).outside.2, (c i).interior.2, (c i).reached |>.2⟩]
  refine ⟨A, ?_, hA, s, y, z, fun i => ⟨c i, my i, mz i⟩, fun i j hij => ⟨sne i j hij, pne i j hij⟩⟩
  by_contra hlt
  -- three different pairs among at most three rays are all pairs, so these rays form a base
  have yz : ∀ i, y i ≠ z i := fun i => (c i).base.2.2.ne
  have h1 := pne 0 1 (by decide); have h2 := pne 0 2 (by decide); have h3 := pne 1 2 (by decide)
  obtain ⟨w, hw, w1, w2⟩ : ∃ w ∈ A, w ≠ y 0 ∧ w ≠ z 0 := by
    by_contra hn
    push Not at hn
    have := yz 0; have := yz 1
    have a := hn (y 1) (my 1); have b := hn (z 1) (mz 1)
    by_cases e : y 1 = y 0
    · by_cases e' : z 1 = y 0
      · exact yz 1 (e.trans e'.symm)
      · exact h1.1 ⟨e.symm, (b e').symm⟩
    · by_cases e' : z 1 = y 0
      · exact h1.2 ⟨e'.symm, (a e).symm⟩
      · exact yz 1 ((a e).trans (b e').symm)
  have hall : ∀ v ∈ A, v = y 0 ∨ v = z 0 ∨ v = w := fun v hv => by
    by_contra hn
    push Not at hn
    have sub : ({v, y 0, z 0, w} : Finset V) ⊆ A := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      exacts [hv, my 0, mz 0, hw]
    have := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp [hn.1, hn.2.1, hn.2.2]), Finset.card_insert_of_notMem (by simp [yz 0, w1.symm]),
      Finset.card_insert_of_notMem (by simp [w2.symm]), Finset.card_singleton] at this
    omega
  have adj : ∀ i, (orthGraph x).Adj (y i) (z i) := fun i => (c i).base.2.2
  have hb : (orthGraph x).Adj (y 0) w ∧ (orthGraph x).Adj (z 0) w := by
    have a1 := adj 1; have a2 := adj 2; have n1 := yz 1; have n2 := yz 2
    rcases hall _ (my 1) with e1 | e1 | e1 <;> rcases hall _ (mz 1) with e2 | e2 | e2 <;> rcases hall _ (my 2) with e3 | e3 | e3 <;>
      rcases hall _ (mz 2) with e4 | e4 | e4 <;> rw [e1, e2] at a1 n1 h1 h3 <;> rw [e3, e4] at a2 n2 h2 h3 <;>
      first | exact absurd rfl n1 | exact absurd rfl n2 | exact absurd ⟨rfl, rfl⟩ h1.1 | exact absurd ⟨rfl, rfl⟩ h1.2 | exact absurd ⟨rfl, rfl⟩ h2.1 |
        exact absurd ⟨rfl, rfl⟩ h2.2 | exact absurd ⟨rfl, rfl⟩ h3.1 | exact absurd ⟨rfl, rfl⟩ h3.2 | exact ⟨a1, a2⟩ | exact ⟨a2, a1⟩ | exact ⟨a1.symm, a2⟩ |
        exact ⟨a1, a2.symm⟩ | exact ⟨a1.symm, a2.symm⟩ | exact ⟨a2.symm, a1⟩ | exact ⟨a2, a1.symm⟩ | exact ⟨a2.symm, a1.symm⟩
  rcases h.met (y 0) (z 0) w ⟨adj 0, hb.1, hb.2⟩ with m | m | m | m
  · exact (hA _ (my 0)).1 m
  · exact (hA _ (mz 0)).1 m
  · exact (hA _ hw).1 m
  · rcases m 0 with e | e | e
    exacts [((hA _ (my 0)).2.1 0).1 e.symm, ((hA _ (mz 0)).2.1 0).1 e.symm, ((hA _ hw).2.1 0).1 e.symm]

/-- **At any order: the closure of `S` and one axis contains `|S| + 7` rays (at least eleven) that meet every base.** -/
theorem start_set [Finite V] (i : Fin 3) : ∃ Y : Set V, Y ⊆ reached x (insert (F i) S) ∧ MeetsBases x Y ∧ S.ncard + 7 ≤ Y.ncard ∧ 11 ≤ Y.ncard := by
  classical
  obtain ⟨A, hA, hA', -⟩ := four_interiors hx h
  have sub : S ⊆ reached x (insert (F i) S) := fun s hs => subset_reached (Or.inr hs)
  have h4 := four_selected hx h
  have inj : Function.Injective F := fun j k e => by by_contra hjk; exact (h.base j k hjk).ne e
  have c3 : (Set.range F).ncard = 3 := by rw [← Set.image_univ, Set.ncard_image_of_injective _ inj]; simp
  have d1 : Disjoint S (Set.range F) := Set.disjoint_left.2 fun v hv ⟨j, e⟩ => h.out j (e ▸ hv)
  have d2 : Disjoint (S ∪ Set.range F) (A : Set V) := Set.disjoint_left.2 fun v hv hA'' => by
    rcases hv with hv | ⟨j, e⟩
    · exact (hA' v hA'').1 hv
    · exact ((hA' v hA'').2.1 j).1 e.symm
  have c : (S ∪ Set.range F ∪ (A : Set V)).ncard = S.ncard + 3 + A.card := by
    rw [Set.ncard_union_eq d2 (Set.toFinite _) (Set.toFinite _), Set.ncard_union_eq d1 (Set.toFinite _) (Set.toFinite _), c3, Set.ncard_coe_finset]
  refine ⟨S ∪ Set.range F ∪ A, ?_, fun a b d h1 h2 h3 => ?_, by omega, by omega⟩
  · rintro v ((hv | ⟨j, rfl⟩) | hv)
    · exact sub hv
    · exact axes_reached hx h sub (subset_reached (Or.inl rfl)) j
    · exact reached_mono sub (hA' v hv).2.2
  · rcases h.met a b d ⟨h1, h2, h3⟩ with m | m | m | m
    · exact Or.inl (Or.inl (Or.inl m))
    · exact Or.inr (Or.inl (Or.inl (Or.inl m)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl m)))
    · rcases m 0 with e | e | e
      exacts [Or.inl (Or.inl (Or.inr ⟨0, e⟩)), Or.inr (Or.inl (Or.inl (Or.inr ⟨0, e⟩))), Or.inr (Or.inr (Or.inl (Or.inr ⟨0, e⟩)))]

end

end OneFailure
