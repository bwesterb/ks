import SharedPair.Split
import SharedPair.Forced
import SharedPair.Singles
import ThreeExtraEnds.Main

/-!
# Main theorems

`noSharedPair_of`: math-model 041h, from its search (`ConnectedSearch`).  `threeAlways_of`, `threeExtra_of`: `M ≥ 3` without exception.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside
open scoped InnerProductSpace

namespace SharedPair
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

theorem uncolourable_iff : SevenCaps.Uncolourable x T ↔ ¬Colourable (orthGraph x) T := by
  refine ⟨not_colourable, fun h c hc => ?_⟩
  by_contra! hcon
  exact h ⟨c, fun a ha b hb e => hc a ha b hb e.1 e.2, hcon⟩

/-- The situation `Joined` for the graph of right angles. -/
theorem joined_of (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (hn : (Partial.raysOf T).card ≤ 30) {h g : V} (H : OnlyPair x T h g) :
    Joined (orthGraph x) T h g := by
  obtain ⟨-, -, -, H⟩ := H
  have hends : ∀ v w, IsEnd x T v w → (v, w) = (h, g) ∨ (v, w) = (g, h) := fun v w e =>
    ((H v w).1 e).imp (fun e => by rw [e.1, e.2]) fun e => by rw [e.1, e.2]
  have two := flat_of hx hT hends
  have e1 : IsEnd x T h g := (H h g).2 (Or.inl ⟨rfl, rfl⟩)
  exact
  { square := square hx
    three := fun t ht => (hT t ht).2
    clique := fun t ht a ha b hb n => (hT t ht).1 ha hb n
    two := two
    only := fun A hA B hB n v h1 h2 C hC w hw e => by
      by_contra! hcon
      rcases (H v w).1 ⟨A, hA, B, hB, n, h1, h2, ⟨C, hC, hw⟩, e.2, hcon.1, hcon.2.1⟩ with h3 | h3
      · exact hcon.2.2.1 h3.1 h3.2
      · exact hcon.2.2.2 h3.1 h3.2
    away := away_of two e1
    adj := end_adj e1
    ten := fun F hF h10 => by
      obtain ⟨c, hc, h⟩ := TenRequired.colourPrice x F hx (fun t ht => hT t (hF ht)) (by omega)
      exact colourable_of hc h
    fixed := fixed hx hT
    avoid := avoid hx hT
    card := by unfold Partial.raysOf at hn; convert hn }

theorem isEnd_mono {T₀ : Finset (Finset V)} (hs : T₀ ⊆ T) {v w : V} : IsEnd x T₀ v w → IsEnd x T v w :=
  fun ⟨A, hA, B, hB, n, h1, h2, ⟨C, hC, h3⟩, h4⟩ => ⟨A, hs hA, B, hs hB, n, h1, h2, ⟨C, hs hC, h3⟩, h4⟩

/-- **From a minimal list to the situation of the search.** -/
theorem core_of (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) {h g : V} (hends : ∀ a b, IsEnd x T a b → (a = h ∧ b = g) ∨ (a = g ∧ b = h))
    (E : Least (orthGraph x) T h g) : ∃ P C, Core x T h g P C := by
  obtain ⟨S, P, C, hs⟩ := exists_strict (baseGraph V) T
  obtain rfl := E.S_empty hs
  have ih : Inside h C := (E.setting.inside_or hs E.shared).resolve_left fun ⟨F, hF, hh⟩ => E.inside_part hs hF hh
  have ig : Inside g C := (E.setting.inside_or hs E.swap.shared).resolve_left fun ⟨F, hF, hh⟩ => E.swap.inside_part hs hF hh
  have need : ∀ {h g : V}, Least (orthGraph x) T h g → Inside h C → ¬PairedWithout h C := fun {h g} E ih ⟨m, hm⟩ =>
    E.need hs ih ⟨m, fun A hA => ⟨(hm A hA).1, ⟨(hm A hA).2.1, (hm A hA).2.2.1⟩, (hm A hA).2.2.2⟩⟩
  have pair : ∀ {h g : V}, Least (orthGraph x) T h g → IsEnd x T h g := fun {h g} E => by
    obtain ⟨A, hA, B, hB, n, h1, h2⟩ := E.shared
    obtain ⟨Z, hZ, -, -, -, h3, -⟩ := E.swap.shared
    exact ⟨A, hA, B, hB, n, h1, h2, ⟨Z, hZ, h3⟩, E.adj.2, E.away A hA h1, E.away B hB h2⟩
  exact ⟨P, C,
  { rays := hx
    bases := hT
    card := by have := E.card; unfold Partial.raysOf; convert this
    bad := uncolourable_iff.2 E.bad
    least := fun T₀ h0 hu => uncolourable_iff.1 hu (E.least T₀ h0)
    pair := ⟨E.adj.ne, E.shared, E.swap.shared, fun a b => ⟨hends a b, by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact pair E
      · exact pair E.swap⟩⟩
    parts := hs
    in_h := ih
    in_g := ig
    connected := fun C₁ h1 h2 h3 => E.connected hs ih ig h1 h2 h3
    need_h := need E ih
    need_g := need E.swap ig
    leaf := fun D hD Z hZ n hall u u1 u2 => by
      have hC := Two.subC hs
      by_contra! hcon
      refine E.no_leaf (hC hD) (hC hZ) n u1 u2 hcon.1 hcon.2 fun B hB ⟨n', v, v1, v2⟩ => ?_
      rcases Two.cases_mem hs hB with ⟨D', hD', h⟩ | h
      · exact (Two.disjC hs hD' h hD v2 v1).elim
      · exact hall B h n'.symm ⟨v, v1, v2⟩ }⟩

/-- **Math-model 041h**, from its search. -/
theorem noSharedPair_of (H : ConnectedSearch) : NoSharedPair := fun {V} x T hx hT hn hu h g hp => by
  have E := joined_of hx hT hn hp
  have key : ∀ n, ∀ T' : Finset (Finset V), T' ⊆ T → T'.card = n → Colourable (orthGraph x) T' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T' hs hc
      by_contra hbad
      obtain ⟨P, C, k⟩ := core_of hx (fun t ht => hT t (hs ht)) (h := h) (g := g) (fun a b e => (hp.2.2.2 a b).1 (isEnd_mono hs e))
        ⟨E.mono hs, hbad, fun T₀ h0 => ih _ (hc ▸ Finset.card_lt_card h0) T₀ (h0.1.trans hs) rfl⟩
      exact H x T' h g P C k
  exact not_colourable hu (key _ T subset_rfl rfl)

/-- **At least three extra ends, without exception**, from 041f (`TwoRays`) and 041h. -/
theorem threeAlways_of' (H : TwoRays) (H' : NoSharedPair) : ThreeAlways := fun x T hx hT hn hu => by
  rcases threeEnds_of H x T hx hT hn hu with h | ⟨v, w, n, h1, h2, h3⟩
  · exact h
  · exact (H' x T hx hT hn hu v w ⟨n, h1, h2, h3⟩).elim

/-- **`M ≥ 3` without exception.** -/
theorem threeExtra_of' (H : TwoRays) (H' : NoSharedPair) : ThreeExtra := fun x T hx hT hn hf hu => by
  rcases textForm_of (threeEnds_of H) x T hx hT hn hf hu with h | ⟨v, w, n, h1, h2, h3⟩
  · exact h
  · exact (H' x T hx hT ((Finset.card_le_univ _).trans hn) hu v w ⟨n, h1, h2, h3⟩).elim

/-- **Math-model 041f** from the last open kind of lists. -/
theorem twoRays_of_sole (H : SoleBoundary) : TwoRays := twoRays_of sameNines sameSingles H

/-- **Math-model 041f** from the search at fifteen active rays (math-model 028, 028b). -/
theorem twoRays_of_search (H : FifteenActive.Enumeration) : TwoRays := twoRays_of_sole (soleBoundary_of_search H)

/-- **`M ≥ 3`** from two searches: the one of 041h and the one at fifteen active rays. -/
theorem threeAlways_of (H : ConnectedSearch) (H' : FifteenActive.Enumeration) : ThreeAlways :=
  threeAlways_of' (twoRays_of_search H') (noSharedPair_of H)

theorem threeExtra_of (H : ConnectedSearch) (H' : FifteenActive.Enumeration) : ThreeExtra :=
  threeExtra_of' (twoRays_of_search H') (noSharedPair_of H)

end SharedPair
