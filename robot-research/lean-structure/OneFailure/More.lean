import OneFailure.Main

/-!
# Generalisations (not in the text of 064)

* `recover_short`: any order, no search: `n ≤ |S| + 16`.
* `recover_components`: any order, no search: every component of the graph of the rays outside `S` contains `F`, a ray with two blockers, or a ray in two bases.
* `recover_failures`: several failures: a set without a right angle that blocks every other ray, and one ray of each base that it misses.
-/

open TriangleRules OneCut SevenPairs LinearRelations EightPairs TenDetermine

namespace OneFailure

variable {V : Type} {S : Set V} {F : Fin 3 → V} {x : V → E}

/-- **Larger orders I.**  A ray-critical system of any finite order: if `n ≤ |S| + 16`, then `S` and one axis generate.  No hypothesis from a search. -/
theorem recover_short [Fintype V] (hx : RayCritical x) (h : IsOneFailure (orthGraph x) S F) (hn : Fintype.card V ≤ S.ncard + 16) (i : Fin 3) :
    reached x (insert (F i) S) = Set.univ := by
  obtain ⟨Y, h1, h2, h3, -⟩ := start_set hx.ks h i
  refine Set.eq_univ_of_forall fun v => ?_
  by_contra hv
  have p : Piece x (reached x (insert (F i) S)) (reached x (insert (F i) S))ᶜ := ⟨fun _ h => h, ⟨v, hv⟩, fun _ _ _ h _ => h⟩
  have h10 := (piece_ten hx (meets_mono h2 h1) reached_oneInside p).1
  have c := Set.ncard_add_ncard_compl (reached x (insert (F i) S)) (Set.toFinite _) (Set.toFinite _)
  rw [Nat.card_eq_fintype_card] at c
  have := Set.ncard_le_ncard h1 (Set.toFinite _)
  omega

/-- **Larger orders II.**  Any order, every ray in a base, no search, no criticality.  `S` and one axis generate if (and only if, see `recover_components_iff`) every
ray outside `S` is connected, outside `S`, with an axis or with a ray that has two blockers or lies in at least two bases. -/
theorem recover_components (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hb : ∀ v, InBase (orthGraph x) v) (i : Fin 3)
    (hc : ∀ v ∉ S, ∃ w ∈ component x S v, (∃ j, w = F j) ∨ (∃ a ∈ blockers (orthGraph x) S w, ∃ b ∈ blockers (orthGraph x) S w, a ≠ b) ∨
      2 ≤ mult (orthGraph x) w) : reached x (insert (F i) S) = Set.univ := by
  have bl : ∀ v ∉ S, (blockers (orthGraph x) S v).Nonempty := fun v hv => blocker_of_base hx h hv (hb v)
  have sub : S ⊆ insert (F i) S := Set.subset_insert _ _
  have axes := axes_reached hx h (Y := insert (F i) S) (fun s hs => subset_reached (Or.inr hs)) (subset_reached (Or.inl rfl))
  refine Set.eq_univ_of_forall fun v => ?_
  by_cases hv : v ∈ S
  · exact subset_reached (Or.inr hv)
  obtain ⟨w, hw, c⟩ := hc v hv
  have hwS := component_sub hw
  refine spread bl sub ?_ (component_symm hw)
  by_contra hr
  have nF : ∀ j, w ≠ F j := fun j e => hr (e ▸ axes j)
  obtain ⟨s, hs⟩ := bl w hwS
  have one : ∀ a ∈ blockers (orthGraph x) S w, a = s := fun a ha => by
    by_contra ne
    exact hr (.perp w a s (subset_reached (Or.inr ha.1)) (subset_reached (Or.inr hs.1)) ne ha.2 hs.2)
  rcases c with ⟨j, e⟩ | ⟨a, ha, b, hb', hab⟩ | c
  · exact nF j e
  · exact hab ((one a ha).trans (one b hb').symm)
  · have := (mult_le hx h hwS one).2 nF; omega

/-- The condition of `recover_components` without the multiplicities is also necessary. -/
theorem recover_components_iff (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hb : ∀ v, InBase (orthGraph x) v) (i : Fin 3) :
    reached x (insert (F i) S) = Set.univ ↔
      ∀ v ∉ S, ∃ w ∈ component x S v, (∃ j, w = F j) ∨ ∃ a ∈ blockers (orthGraph x) S w, ∃ b ∈ blockers (orthGraph x) S w, a ≠ b := by
  constructor
  · intro gen v hv
    by_cases hr : v ∈ reached x S
    · obtain ⟨w, hw, r⟩ := (reached_iff (fun v hv => blocker_of_base hx h hv (hb v)) hv).1 hr
      exact ⟨w, hw, Or.inr r⟩
    · rcases obstacle hx h hb gen with e | o
      · exact absurd (e ▸ Set.mem_univ v) hr
      · have : v ∈ component x S (F i) := o.component i ▸ hr
        exact ⟨F i, component_symm this, Or.inl ⟨i, rfl⟩⟩
  · intro hc
    refine recover_components hx h hb i fun v hv => ?_
    obtain ⟨w, hw, c⟩ := hc v hv
    exact ⟨w, hw, c.imp_right Or.inl⟩

/-- The rays of the bases that `S` misses. -/
def missed (x : V → E) (S : Set V) : Set V := {v | ∃ a b, Base (orthGraph x) v a b ∧ v ∉ S ∧ a ∉ S ∧ b ∉ S}

/-- **Several failures.**  At most thirty rays, ray-critical; every ray outside `S` has a blocker in `S` (for example `S` a maximal set without right angles);
`D` contains a ray of each base that `S` misses.  If `S` and the missed bases together leave at most nineteen rays, `S ∪ D` generates.  The hypotheses of 059c. -/
theorem recover_failures [Fintype V] (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (h9 : NineSearch) (hx : RayCritical x)
    (hn : Fintype.card V ≤ 30) (bl : ∀ v ∉ S, (blockers (orthGraph x) S v).Nonempty) {D : Set V}
    (hD : ∀ a b c, Base (orthGraph x) a b c → a ∉ S → b ∉ S → c ∉ S → a ∈ D ∨ b ∈ D ∨ c ∈ D)
    (hc : Fintype.card V ≤ S.ncard + (missed x S).ncard + 19) : reached x (S ∪ D) = Set.univ := by
  have hS : S ⊆ reached x (S ∪ D) := fun v hv => subset_reached (Or.inl hv)
  have next : ∀ v w, v ∉ S → w ∉ S → v ∈ D → (orthGraph x).Adj v w → w ∈ reached x (S ∪ D) := fun v w hv hw hd a =>
    spread_step bl Set.subset_union_left hv hw (subset_reached (Or.inr hd)) a
  have hM : missed x S ⊆ reached x (S ∪ D) := by
    rintro v ⟨a, b, hb, hv, ha, hb'⟩
    rcases hD v a b hb hv ha hb' with d | d | d
    exacts [subset_reached (Or.inr d), next a v ha hv d hb.1.symm, next b v hb' hv d hb.2.1.symm]
  have disj : Disjoint S (missed x S) := Set.disjoint_left.2 fun v hv ⟨_, _, _, h, _⟩ => h hv
  have meets : MeetsBases x (S ∪ missed x S) := fun a b c h1 h2 h3 => by
    by_cases ha : a ∈ S
    · exact Or.inl (Or.inl ha)
    by_cases hb : b ∈ S
    · exact Or.inr (Or.inl (Or.inl hb))
    by_cases hc : c ∈ S
    · exact Or.inr (Or.inr (Or.inl hc))
    exact Or.inl (Or.inr ⟨b, c, ⟨h1, h2, h3⟩, ha, hb, hc⟩)
  refine Set.eq_univ_of_univ_subset (recover_nineteen hR h7 h8 h9 hx hn meets ?_ ▸ reached_mono (Set.union_subset hS hM))
  rw [Set.ncard_union_eq disj (Set.toFinite _) (Set.toFinite _)]; exact hc

end OneFailure
