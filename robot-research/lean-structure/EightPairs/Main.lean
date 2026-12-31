import EightPairs.Coordinates
import EightPairs.Steps

/-!
# A set that meets every base generates seventeen further rays: main theorems (math-model 059b)

Three hypotheses rest on computer searches, and are written where they are used:
* `NoSigns 14`: **the search of this text**, sections 1 to 4 (joined graphs of eight outside pairs and at most fourteen other rays: the
  signs of the inner products never fit);
* `ForcedZeroRule` (051e) and `NoPlacement` (059, exactly seven pairs): the searches of the earlier texts, as in `SevenPairs`.

More statements, in the files named: `exists_case` (Eight: the list of cases is complete), `exists_inOrder`, `built_core` (Order, Core: the two
generators reach every graph), `signsFit` (Signs: the refutation is correct), the steps of sections 1 to 3 (Steps).
-/

open scoped InnerProductSpace
open TriangleRules OneCut LinearRelations CosineField SevenPairs

namespace EightPairs

variable {V : Type} [Fintype V] {x : V → E}

/-! ### The theorem -/

/-- **The theorem.**  A ray-critical system of at most thirty rays, `Y` a set of rays that meets every base.  Taking common
perpendiculars from `Y` reaches all rays, or the rays that are not reached form one connected component of at least eighteen
rays (an even number). -/
theorem recover (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) {Y : Set V}
    (hY : MeetsBases x Y) : reached x Y = Set.univ ∨ (((orthGraph x).induce (reached x Y)ᶜ).Connected ∧
      18 ≤ (reached x Y)ᶜ.ncard ∧ Even (reached x Y)ᶜ.ncard) := by
  rcases SevenPairs.recover hR h7 hx hn hY with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  refine Or.inr ⟨h1, ?_, h3⟩
  have ⟨v, hv⟩ : (reached x Y)ᶜ.Nonempty := (Set.ncard_pos (Set.toFinite _)).1 (by omega)
  exact piece_eighteen hR h7 h8 hx (reached_meets hY) reached_oneInside ⟨fun _ h => h, ⟨v, hv⟩, fun _ _ _ h _ => h⟩ hn

/-- **At most seventeen rays missing**: the process reaches everything. -/
theorem recover_seventeen (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (hx : RayCritical x) (hn : Fintype.card V ≤ 30)
    {Y : Set V} (hY : MeetsBases x Y) (hc : Fintype.card V ≤ Y.ncard + 17) : reached x Y = Set.univ :=
  Set.eq_univ_of_forall (nothing_outside_seventeen hR h7 h8 hx (reached_meets hY) reached_oneInside hn
    (hc.trans (Nat.add_le_add_right (Set.ncard_le_ncard subset_reached (Set.toFinite _)) 17)))

/-- **Twelve rays determine a system of 29 rays**, if they meet every base. -/
theorem twelve_of_twentynine (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (hx : RayCritical x) (hn : Fintype.card V = 29)
    {Y : Set V} (hY : MeetsBases x Y) (hc : 12 ≤ Y.ncard) : reached x Y = Set.univ :=
  recover_seventeen hR h7 h8 hx (by omega) hY (by omega)

/-- **Thirteen rays determine a system of 30 rays**, if they meet every base. -/
theorem thirteen_of_thirty (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (hx : RayCritical x) (hn : Fintype.card V = 30)
    {Y : Set V} (hY : MeetsBases x Y) (hc : 13 ≤ Y.ncard) : reached x Y = Set.univ :=
  recover_seventeen hR h7 h8 hx (by omega) hY (by omega)

/-- **Any seventeen rays without a whole base are recovered in order**: `L` lists them (the last one first), each at a right angle to
two rays that are not among the seventeen or were recovered before. -/
theorem any_seventeen (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) {F : Set V}
    (hF : F.ncard ≤ 17) (hB : ∀ a b c, (orthGraph x).Adj a b → (orthGraph x).Adj a c → (orthGraph x).Adj b c → ¬(a ∈ F ∧ b ∈ F ∧ c ∈ F)) :
    ∃ L, Order x Fᶜ L ∧ ∀ v, v ∈ L ↔ v ∈ F := by
  have h4 := Set.ncard_add_ncard_compl F (Set.toFinite _) (Set.toFinite _)
  rw [Nat.card_eq_fintype_card] at h4
  obtain ⟨L, h1, h2⟩ := exists_order (x := x) (Y := Fᶜ)
  refine ⟨L, h1, fun v => ?_⟩
  rw [h2, recover_seventeen hR h7 h8 hx hn (meets_compl hB) (by omega)]
  simp

/-! ### Coordinates -/

section
variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E}

/-- **The field of the coordinates.**  At most thirty rays, `Y` meets every base and misses at most seventeen rays.  The projective
coordinates of all rays lie in the field generated (over `K`) by those of the rays of `Y`.  For any basis `b` with inner products in `K`; for an
orthonormal basis any `K` will do (`gramIn_orthonormal`). -/
theorem coordinates_seventeen (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (hx : RayCritical x) (hG : GramIn K b)
    (hn : Fintype.card V ≤ 30) {Y : Set V} (hY : MeetsBases x Y) (hc : Fintype.card V ≤ Y.ncard + 17) :
    allField K b x = fieldOf K b x Y :=
  allField_eq hG hx.ks (recover_seventeen hR h7 h8 hx hn hY hc)

/-- **Known rays.**  At most thirty rays, and the `K`-rays (for a basis with inner products in `K`) meet every base.  Then all rays are
`K`-rays, or at least eighteen are not (so at most twelve are). -/
theorem known (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (hx : RayCritical x) (hG : GramIn K b)
    (hM : MeetsBases x (kRays K b x)) (hn : Fintype.card V ≤ 30) : (∀ v, IsKRay K b (x v)) ∨ (kRays K b x).ncard + 18 ≤ Fintype.card V := by
  by_cases h : Fintype.card V ≤ (kRays K b x).ncard + 17
  · exact Or.inl (nothing_outside_seventeen hR h7 h8 hx hM (oneInside_kRays hG hx.ks) hn h)
  · exact Or.inr (by omega)

/-- **Squared cosines.**  A smallest system of at most thirty rays; `Y` contains a base with a ray in each of its planes and an interior ray, and
meets every base; at most seventeen rays are outside `Y`.  Then all squared cosines lie in the field of those within `Y`. -/
theorem cosines_seventeen (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (hx : IsSmallestKS x) {Y : Set V} (f : Frame x Y)
    (hY : MeetsBases x Y) (hn : Fintype.card V ≤ 30) (hc : Fintype.card V ≤ Y.ncard + 17) : cosField x = partField x Y := by
  obtain ⟨β, hG, hk, e⟩ := frame_coords hx.ks.ne_zero f
  rw [← e]
  have hx' := rayCritical_of_smallest hx
  exact allField_known (nothing_outside_seventeen hR h7 h8 hx' (meets_mono hY hk) (oneInside_kRays hG hx'.ks) hn
    (hc.trans (Nat.add_le_add_right (Set.ncard_le_ncard hk (Set.toFinite _)) 17)))

end

end EightPairs
