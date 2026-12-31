import ThirtySevenContacts.Count

/-!
# Thirty-seven contacts: main theorems (math-model 063c)

Open hypotheses: `ClashBound cMax` (063b, `frame.cpp`) and `RectBounds cTwo cThree cAny` (`pairs.cpp`, `heights.cpp`), both about real numbers
only; `OneHighRay` (041i); `SharedPair.ThreeAlways` (041h with its predecessors; `SharedPair/` proves it from two searches).

Proved without hypothesis: `joint_average`, `edge_average`, `joint_count` (section "the new point"); `winner_high`, `two_choices`,
`almost_every_pole` (section 1); `row_contacts`, `rectangle` (section 2); `mates_in_two` (section 3).
-/

open Classical TriangleRules

namespace ThirtySevenContacts
open ThirtyFiveContacts (ClashBound cMax)
open TwoWinners (numContacts)

/-- **The table of section 2**, from the three numbers. -/
theorem row_table_theorem : RectBounds cTwo cThree cAny → RowTable cTwo cThree cAny := row_table

/-- **The three consequences at any order.** -/
theorem any_order_theorem : ClashBound cMax → RectBounds cTwo cThree cAny → AnyOrder := any_order

/-- **What at most 36 contacts leave open, at any number of rays** (section 3 without 041h and 041i). -/
theorem shape_36 (H1 : ClashBound cMax) (H2 : TwoBound cTwo) (H3 : HeightBound 3 cThree) : Shape 36 :=
  shape_of cMax_pos.le num_three num_long H1 H2 H3

/-- **For any constants**: `N + 1` contacts on at most 30 rays, if `3 c₂ + (N - 6) c < 1` and `c₃ + c₂ + (N - 5) c < 1`. -/
theorem contacts_from {c c₂ c₃ : ℝ} {N : ℕ} (c0 : 0 ≤ c) (n1 : 3 * c₂ + c * (N - 6) < 1) (n2 : c₃ + c₂ + c * (N - 5) < 1)
    (H1 : ClashBound c) (H2 : TwoBound c₂) (H3 : HeightBound 3 c₃) (Hhigh : OneHighRay) (Hflat : SharedPair.ThreeAlways)
    {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)) (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    (h30 : (Partial.raysOf T).card ≤ 30) (hG : GraphUncolourable (orthGraph x) T) : N < numContacts x T := by
  by_contra hN
  obtain ⟨T₀, hs, hG₀, h⟩ := shape_of c0 n1 n2 H1 H2 H3 x T hx hT hG (not_lt.1 hN)
  have hT₀ : Turns.Bases x T₀ := fun t ht => hT t (hs ht)
  have h30₀ : (Partial.raysOf T₀).card ≤ 30 := (Finset.card_le_card (OneException.rays_mono hs)).trans h30
  rcases h with ⟨-, h⟩ | ⟨v, hv, h1, h2⟩
  · obtain ⟨p₁, p₂, p₃, n12, n13, n23, i1, i2, i3⟩ := Hflat x T₀ ⟨hx.ne_zero, hx.not_parallel⟩ (fun t ht => hT₀ t ht) h30₀ fun c hc =>
      hG₀ c fun v hv w hw h => hc v hv w hw h.1 h.2
    exact h p₁ p₂ p₃ n12 n13 n23 i1 i2 i3
  · exact Hhigh x T₀ hx hT₀ (by omega) v hv h1 h2 hG₀

/-- **At least 37 contacts on at most 30 rays.**  Of the three rectangle bounds only the first two are needed. -/
theorem thirty_seven_two_rows (H1 : ClashBound cMax) (H2 : TwoBound cTwo) (H3 : HeightBound 3 cThree) (Hhigh : OneHighRay)
    (Hflat : SharedPair.ThreeAlways) : ThirtySeven := fun x T hx hT h30 hG =>
  contacts_from cMax_pos.le num_three num_long H1 H2 H3 Hhigh Hflat x T hx hT h30 hG

/-- **At least 37 contacts on at most 30 rays** (063c). -/
theorem thirty_seven (H1 : ClashBound cMax) (H : RectBounds cTwo cThree cAny) (Hhigh : OneHighRay) (Hflat : SharedPair.ThreeAlways) :
    ThirtySeven := thirty_seven_two_rows H1 H.1 H.2.1 Hhigh Hflat

/-- The same with the two searches from which `SharedPair/` proves `ThreeAlways`. -/
theorem thirty_seven_searches (H1 : ClashBound cMax) (H : RectBounds cTwo cThree cAny) (Hhigh : OneHighRay)
    (S1 : SharedPair.ConnectedSearch) (S2 : FifteenActive.Enumeration) : ThirtySeven :=
  thirty_seven H1 H Hhigh (SharedPair.threeAlways_of S1 S2)

/-- The same for a Kochen-Specker system and all its bases. -/
theorem thirty_seven_ks (H1 : ClashBound cMax) (H : RectBounds cTwo cThree cAny) (Hhigh : OneHighRay) (Hflat : SharedPair.ThreeAlways)
    {V : Type} [Fintype V] (x : V → E) (hx : IsKS x) (h30 : Fintype.card V ≤ 30) : 37 ≤ numContacts x ((orthGraph x).cliqueFinset 3) := by
  refine thirty_seven H1 H Hhigh Hflat x _ ⟨hx.ne_zero, hx.not_parallel⟩ (fun B hB => SimpleGraph.mem_cliqueFinset_iff.1 hB)
    ((Finset.card_le_univ _).trans h30) ?_
  convert hx.uncol

/-! ### The hypothesis 041i -/

/-- Math-model 041i in the words of the library `OneHighRay` (M167, copied from its `Statement.lean`, definitions unfolded): every extra end is
at `h`, and `h` has at most two extra neighbours and shared mates, counted separately. -/
def OneHighRayText : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), Cutting.IsRays x → (∀ t ∈ T, Exchange.IsBase x t) → (Partial.raysOf T).card ≤ 31 →
    3 ≤ (OneException.marked T h).card → (∀ v w, TwoExtraEnds.IsEnd x T v w → v = h) →
    ((Partial.raysOf T).filter fun w => w ≠ h ∧ inner ℝ (x h) (x w) = 0 ∧ ∀ A ∈ T, h ∈ A → w ∉ A).card +
      ((Partial.raysOf T).filter fun w => w ≠ h ∧ (∃ A ∈ T, h ∈ A ∧ w ∈ A) ∧ ThreeExtraEnds.Shared T w).card ≤ 2 →
    ∃ c : Set V, Cutting.NoRightAngle x c ∧ ∀ t ∈ T, ∃! a, a ∈ t ∧ a ∈ c

/-- **The two forms of 041i**: the text form gives the hypothesis of the main theorem. -/
theorem oneHighRay_of_text (H : OneHighRayText) : OneHighRay := by
  intro V _ x T hx hT h31 v hv hoth hle hG
  suffices k : _ ∧ _ by
    obtain ⟨c, hc, hit⟩ := H x T v ⟨hx.ne_zero, hx.not_parallel⟩ (fun t ht => hT t ht) h31 hv k.1 k.2
    obtain ⟨t, ht, k⟩ := hG c fun a ha b hb ab => hc a ha b hb ab.1 ab.2
    obtain ⟨a, ⟨h1, h2⟩, -⟩ := hit t ht
    exact k a h1 h2
  constructor
  · rintro w u ⟨A, hA, B, hB, n, wA, wB, ⟨C, hC, uC⟩, o, uA, uB⟩
    by_contra hw
    have sub : ({A, B} : Finset (Finset V)) ⊆ OneException.marked T w := by
      intro D hD
      rcases Finset.mem_insert.1 hD with rfl | hD
      · exact OneException.mem_marked.2 ⟨hA, wA⟩
      · rw [Finset.mem_singleton.1 hD]; exact OneException.mem_marked.2 ⟨hB, wB⟩
    have c2 := Finset.card_pair n
    obtain ⟨e2, no⟩ := hoth w hw (by rw [← c2]; exact Finset.card_le_card sub)
    have e := Finset.eq_of_subset_of_card_le sub (by rw [c2, e2])
    refine no u ⟨⟨fun e => uA (e ▸ wA), o⟩, OneException.mem_rays.2 ⟨C, hC, uC⟩, fun D hD wD uD => ?_⟩
    have : D ∈ ({A, B} : Finset (Finset V)) := e ▸ OneException.mem_marked.2 ⟨hD, wD⟩
    rcases Finset.mem_insert.1 this with rfl | this
    · exact uA uD
    · rw [Finset.mem_singleton.1 this] at uD; exact uB uD
  · rw [← Finset.card_union_of_disjoint, ← Set.ncard_coe_finset]
    · refine (Set.ncard_le_ncard (fun u hu => ?_) (Set.toFinite _)).trans hle
      rcases Finset.mem_union.1 hu with hu | hu <;> obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hu
      · exact .inl ⟨⟨h2.symm, h3⟩, h1, h4⟩
      · obtain ⟨A, hA, B, hB, n, uA, uB⟩ := h4
        refine .inr ⟨h2, h3, Finset.one_lt_card.2 ⟨A, OneException.mem_marked.2 ⟨hA, uA⟩, B, OneException.mem_marked.2 ⟨hB, uB⟩, n⟩⟩
    · rw [Finset.disjoint_left]
      intro u h1 h2
      obtain ⟨-, -, -, h1⟩ := Finset.mem_filter.1 h1
      obtain ⟨-, -, ⟨A, hA, a, b⟩, -⟩ := Finset.mem_filter.1 h2
      exact h1 A hA a b

end ThirtySevenContacts
