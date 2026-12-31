import TenDetermine.Cases
import TenDetermine.Steps
import EightPairs.Coordinates

/-!
# Any ten rays that meet every base determine a system of 29 rays: main theorems (math-model 059c)

Four hypotheses rest on computer searches, and are written where they are used:
* `NineSearch`: **the search of this text**, sections 1 to 5 (nine outside pairs and at most twelve other rays: the signs of the inner products and
  the squared cosines never both fit);
* `NoSigns 14` (059b, exactly eight pairs), `NoPlacement` (059, exactly seven pairs), `ForcedZeroRule` (051e): the searches of the earlier texts.

More statements, in the files named: `exists_case`, `not_pairs` (Cases: the list of cases is complete, for any number of pairs), `exists_inOrder` (Order),
`cosinesFit` (Cosines: the refutation by intervals is correct), and in Steps each test of the program on graphs.
-/

open scoped InnerProductSpace
open TriangleRules OneCut LinearRelations CosineField SevenPairs EightPairs

namespace TenDetermine

variable {V : Type} [Fintype V] {x : V → E}

/-! ### The theorem -/

/-- **The theorem.**  A ray-critical system of at most thirty rays, `Y` a set of rays that meets every base.  Taking common
perpendiculars from `Y` reaches all rays, or the rays that are not reached form one connected component of at least twenty
rays (an even number). -/
theorem recover (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (h9 : NineSearch) (hx : RayCritical x) (hn : Fintype.card V ≤ 30)
    {Y : Set V} (hY : MeetsBases x Y) : reached x Y = Set.univ ∨ (((orthGraph x).induce (reached x Y)ᶜ).Connected ∧
      20 ≤ (reached x Y)ᶜ.ncard ∧ Even (reached x Y)ᶜ.ncard) := by
  rcases SevenPairs.recover hR h7 hx hn hY with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  refine Or.inr ⟨h1, ?_, h3⟩
  have ⟨v, hv⟩ : (reached x Y)ᶜ.Nonempty := (Set.ncard_pos (Set.toFinite _)).1 (by omega)
  exact piece_twenty hR h7 h8 h9 hx (reached_meets hY) reached_oneInside ⟨fun _ h => h, ⟨v, hv⟩, fun _ _ _ h _ => h⟩ hn

/-- **At most nineteen rays missing**: the process reaches everything. -/
theorem recover_nineteen (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (h9 : NineSearch) (hx : RayCritical x)
    (hn : Fintype.card V ≤ 30) {Y : Set V} (hY : MeetsBases x Y) (hc : Fintype.card V ≤ Y.ncard + 19) : reached x Y = Set.univ :=
  Set.eq_univ_of_forall (nothing_outside_nineteen hR h7 h8 h9 hx (reached_meets hY) reached_oneInside hn
    (hc.trans (Nat.add_le_add_right (Set.ncard_le_ncard subset_reached (Set.toFinite _)) 19)))

/-- **Ten rays determine a system of 29 rays**, if they meet every base. -/
theorem ten_of_twentynine (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (h9 : NineSearch) (hx : RayCritical x)
    (hn : Fintype.card V = 29) {Y : Set V} (hY : MeetsBases x Y) (hc : 10 ≤ Y.ncard) : reached x Y = Set.univ :=
  recover_nineteen hR h7 h8 h9 hx (by omega) hY (by omega)

/-- **Eleven rays determine a system of 30 rays**, if they meet every base. -/
theorem eleven_of_thirty (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (h9 : NineSearch) (hx : RayCritical x)
    (hn : Fintype.card V = 30) {Y : Set V} (hY : MeetsBases x Y) (hc : 11 ≤ Y.ncard) : reached x Y = Set.univ :=
  recover_nineteen hR h7 h8 h9 hx (by omega) hY (by omega)

/-- **Any nineteen rays without a whole base are recovered in order**: `L` lists them (the last one first), each at a right angle to
two rays that are not among the nineteen or were recovered before. -/
theorem any_nineteen (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (h9 : NineSearch) (hx : RayCritical x)
    (hn : Fintype.card V ≤ 30) {F : Set V} (hF : F.ncard ≤ 19)
    (hB : ∀ a b c, (orthGraph x).Adj a b → (orthGraph x).Adj a c → (orthGraph x).Adj b c → ¬(a ∈ F ∧ b ∈ F ∧ c ∈ F)) :
    ∃ L, Order x Fᶜ L ∧ ∀ v, v ∈ L ↔ v ∈ F := by
  have h4 := Set.ncard_add_ncard_compl F (Set.toFinite _) (Set.toFinite _)
  rw [Nat.card_eq_fintype_card] at h4
  obtain ⟨L, h1, h2⟩ := exists_order (x := x) (Y := Fᶜ)
  refine ⟨L, h1, fun v => ?_⟩
  rw [h2, recover_nineteen hR h7 h8 h9 hx hn (meets_compl hB) (by omega)]
  simp

/-! ### Further searches -/

/-- The search of 059b gives the search of this file for eight pairs. -/
theorem refuted_eight (h8 : NoSigns 14) : Refuted 8 14 := by
  rintro n hn R G mu h h1 h2 D ⟨h3, h4⟩
  refine h8 n hn R G mu h (fun i => ⟨?_, (h1 i).2⟩) h2 ⟨D.tri, D.adj, D.inv, D.normal, D.square, D.degree, ?_, D.terminal, D.one, ?_⟩ h3
  · have a := (h1 i).1
    have b := i.2
    by_contra hcon
    exact absurd ((Nat.pow_le_pow_left (show 4 ≤ _ from not_le.1 hcon) 2).trans a) (by omega)
  · have := D.bases; omega
  · rintro c hc v w hv hw ⟨T, iT, hT⟩
    exact D.blocked c hc ⟨T, iT, fun u hu => hT u (fun e => hu (e ▸ hv)) fun e => hu (e ▸ hw)⟩

/-- **What further searches would give.**  At most thirty rays; if the searches for `8, 9, ..., K - 1` pairs find nothing, at least `2 K` rays are
left out.  (`K = 10` is the theorem of the text; for `K = 15` only the thirty rays themselves could be left out, so any set that
meets every base would determine everything.) -/
theorem recover_of_searches (hR : ForcedZeroRule) (h7 : NoPlacement) {K : ℕ} (hK : ∀ k, 8 ≤ k → k < K → Refuted k (30 - 2 * k))
    (hx : RayCritical x) (hn : Fintype.card V ≤ 30) {Y : Set V} (hY : MeetsBases x Y) :
    reached x Y = Set.univ ∨ (((orthGraph x).induce (reached x Y)ᶜ).Connected ∧ 2 * K ≤ (reached x Y)ᶜ.ncard) := by
  rcases SevenPairs.recover hR h7 hx hn hY with h | ⟨h1, h2, k, h3⟩
  · exact Or.inl h
  refine Or.inr ⟨h1, ?_⟩
  have ⟨v, hv⟩ : (reached x Y)ᶜ.Nonempty := (Set.ncard_pos (Set.toFinite _)).1 (by omega)
  by_contra hlt
  have h4 : (reached x Y)ᶜ.ncard ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have e : (reached x Y)ᶜ.ncard = 2 * k := by omega
  exact not_pairs hR (hK k (by omega) (by omega)) (by omega) hx (reached_meets hY) reached_oneInside
    ⟨fun _ h => h, ⟨v, hv⟩, fun _ _ _ h _ => h⟩ (by omega) e

/-! ### Coordinates -/

section
variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E}

/-- **The field of the coordinates.**  At most thirty rays, `Y` meets every base and misses at most nineteen rays.  The projective
coordinates of all rays lie in the field generated (over `K`) by those of the rays of `Y`.  For any basis `b` with inner products in `K`; for an
orthonormal basis any `K` will do (`gramIn_orthonormal`). -/
theorem coordinates_nineteen (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (h9 : NineSearch) (hx : RayCritical x) (hG : GramIn K b)
    (hn : Fintype.card V ≤ 30) {Y : Set V} (hY : MeetsBases x Y) (hc : Fintype.card V ≤ Y.ncard + 19) :
    allField K b x = fieldOf K b x Y :=
  allField_eq hG hx.ks (recover_nineteen hR h7 h8 h9 hx hn hY hc)

/-- **Rays over a field.**  At most thirty rays, and the `K`-rays (for a basis with inner products in `K`) meet every base.  Then all rays are
`K`-rays, or at least twenty are not (so at most `n - 20` are). -/
theorem known (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (h9 : NineSearch) (hx : RayCritical x) (hG : GramIn K b)
    (hM : MeetsBases x (kRays K b x)) (hn : Fintype.card V ≤ 30) : (∀ v, IsKRay K b (x v)) ∨ (kRays K b x).ncard + 20 ≤ Fintype.card V := by
  by_cases h : Fintype.card V ≤ (kRays K b x).ncard + 19
  · exact Or.inl (nothing_outside_nineteen hR h7 h8 h9 hx hM (oneInside_kRays hG hx.ks) hn h)
  · exact Or.inr (by omega)

/-- **Squared cosines.**  A smallest system of at most thirty rays; `Y` contains a base with a ray in each of its planes and an interior ray, and
meets every base; at most nineteen rays are outside `Y`.  Then all squared cosines lie in the field of those within `Y`. -/
theorem cosines_nineteen (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (h9 : NineSearch) (hx : IsSmallestKS x) {Y : Set V}
    (f : Frame x Y) (hY : MeetsBases x Y) (hn : Fintype.card V ≤ 30) (hc : Fintype.card V ≤ Y.ncard + 19) : cosField x = partField x Y := by
  obtain ⟨β, hG, hk, e⟩ := frame_coords hx.ks.ne_zero f
  rw [← e]
  have hx' := rayCritical_of_smallest hx
  exact allField_known (nothing_outside_nineteen hR h7 h8 h9 hx' (meets_mono hY hk) (oneInside_kRays hG hx'.ks) hn
    (hc.trans (Nat.add_le_add_right (Set.ncard_le_ncard hk (Set.toFinite _)) 19)))

end

end TenDetermine
