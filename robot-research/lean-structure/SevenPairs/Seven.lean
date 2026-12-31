import SevenPairs.Terminals
import LinearRelations.Main
import TenRequired.Main

/-! # Sections 1 and 3: exactly seven pairs outside -/

open scoped InnerProductSpace
open Classical TriangleRules SevenApart OneCut LinearRelations

namespace SevenPairs

variable {V : Type} [Fintype V] {x : V → E} {S C : Set V} {m h : V → V}

/-- The rays outside `C`, with their right angles. -/
abbrev others (x : V → E) (C : Set V) : {v // v ∉ C} → E := fun w => x w.1

omit [Fintype V] in
/-- A colouring of the rays outside `C`, as a set of labels of all rays. -/
theorem rest_others {c : Set {v // v ∉ C}} (hc : BowTies.IsColouring (others x C) Set.univ c) :
    Rest x C {v | ∃ h : v ∉ C, (⟨v, h⟩ : {v // v ∉ C}) ∈ c} :=
  rest_of (Q := fun v => v ∉ C) (fun _ h => h) (fun _ _ _ _ _ _ hp hq hr => ⟨hp, hq, hr⟩) hc

theorem card_others (C : Set V) : Fintype.card {v // v ∉ C} + C.ncard = Fintype.card V := by
  have := Fintype.card_subtype_compl (fun v => v ∈ C)
  have h2 := Fintype.card_subtype_le (fun v => v ∈ C)
  have h3 : C.ncard = Fintype.card {v // v ∈ C} := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [h3]; omega

/-- **051e**: with at most 19 rays outside `C` each of them is 1 in some colouring. -/
theorem others_one (hR : ForcedZeroRule) (hx : RayCritical x) (hn : Fintype.card V ≤ C.ncard + 19) (v : {v // v ∉ C}) :
    ∃ c, BowTies.IsColouring (others x C) Set.univ c ∧ v ∈ c := by
  by_contra hcon
  push Not at hcon
  have := (hR _ (others x C) v (isRays_sub hx.ks _) hcon).1
  have := card_others C
  omega

section
variable (hR : ForcedZeroRule) (hx : RayCritical x) (hM : MeetsBases x S) (P : Pairing x S m h) (hC : Piece x S C)
include hR hx hM P hC

/-- The pairs outside `S`, their normals and the colourings of the other rays. -/
theorem outside (hn : Fintype.card V ≤ C.ncard + 19) :
    Outside (W := {v // v ∈ C}) (Y := {v // v ∉ C}) ((orthGraph x).comap Subtype.val)
      (fun v => ⟨m v.1, hC.closed v.1 v.2 _ (P.mS v.1 (hC.sub v.1 v.2)) (P.vm v.1 (hC.sub v.1 v.2))⟩)
      (fun v => ⟨h v.1, fun h' => hC.sub _ h' (P.hS v.1 (hC.sub v.1 v.2))⟩)
      (BowTies.IsColouring (others x C) Set.univ) (BowTies.Orth (others x C)) where
  square := fun a b c d hac hbd => noSquare (cut_rays hx.ks) a.1 b.1 c.1 d.1 (fun e => hac (Subtype.ext e)) fun e => hbd (Subtype.ext e)
  tri := fun a b c h1 h2 h3 => by
    rcases hM a.1 b.1 c.1 h1 h3.symm h2 with h' | h' | h'
    exacts [hC.sub _ a.2 h', hC.sub _ b.2 h', hC.sub _ c.2 h']
  adj := fun v => P.vm v.1 (hC.sub v.1 v.2)
  inv := fun v => Subtype.ext (P.mm (hC.sub v.1 v.2))
  normal := fun v => Subtype.ext (P.hm (hC.sub v.1 v.2))
  contact := fun v w a hne => by
    have hv := hC.sub v.1 v.2
    have hw := hC.sub w.1 w.2
    have ne : h v.1 ≠ h w.1 := fun e =>
      hne (Subtype.ext (P.mate v.1 hv w.1 (h v.1) (P.hS _ hv) a (P.vh _ hv) (e ▸ P.vh _ hw)))
    refine ⟨fun e => ne (congrArg Subtype.val e), fun o => ?_⟩
    exact noSquare (cut_rays hx.ks) v.1 (h v.1) (h w.1) w.1 (fun e => hv (e ▸ P.hS _ hw)) (fun e => hw (e ▸ P.hS _ hv)) (P.vh _ hv)
      ⟨ne, o⟩ (P.vh _ hw).symm (SimpleGraph.Adj.symm a)
  shared := fun v w z hvw _ h1 h2 e => by
    have hv := hC.sub v.1 v.2
    have hw := hC.sub w.1 w.2
    have e : h v.1 = h w.1 := congrArg Subtype.val e
    exact noSquare (cut_rays hx.ks) v.1 z.1 w.1 (h v.1) (fun e => hvw (Subtype.ext e)) (fun e => hC.sub _ z.2 (e ▸ P.hS _ hv)) h1
      (SimpleGraph.Adj.symm h2) (e ▸ P.vh _ hw) (P.vh _ hv).symm
  one := fun v => others_one hR hx hn _
  sel := fun c hc T hT => by
    by_contra hcon
    push Not at hcon
    refine no_selection hx hM P hC (T := Subtype.val '' T) (rest_others hc) ?_ ?_ fun v hv hn => ?_
    · rintro _ ⟨v, -, rfl⟩; exact v.2
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩; exact hT v hv w hw
    · by_cases hvT : (⟨v, hv⟩ : {v // v ∈ C}) ∈ T
      · exact Or.inl ⟨_, hvT, rfl⟩
      · exact Or.inr ⟨_, hcon ⟨v, hv⟩ (fun h' => hn ⟨_, h'⟩) hvT, rfl⟩

end

/-- **Section 1: independent rays outside.**  Rays of a component `C` without a right angle between them: at most half of `|C|` minus 2
(so at most five for fourteen rays), if there are at most 19 other rays. -/
theorem piece_independent (hR : ForcedZeroRule) (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S) (hC : Piece x S C)
    (hn : Fintype.card V ≤ C.ncard + 19) {T : Set V} (hT : T ⊆ C) (iT : ∀ v ∈ T, ∀ w ∈ T, ¬(orthGraph x).Adj v w) :
    2 * T.ncard + 4 ≤ C.ncard := by
  classical
  obtain ⟨m, h, P⟩ := exists_pairing hx hM hO
  obtain ⟨h10, p, hp⟩ := piece_ten hx hM hO hC
  by_contra hlt
  have D := outside hR hx hM P hC hn
  have cW : Fintype.card {v // v ∈ C} = C.ncard := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  obtain ⟨T', h1, h2⟩ := Finset.exists_subset_card_eq (s := T.toFinset) (n := p - 1) (by rw [← Set.ncard_eq_toFinset_card']; omega)
  have hT' : ∀ v ∈ T', v ∈ T := fun v hv => Set.mem_toFinset.1 (h1 hv)
  obtain ⟨v, hv, w, hw, a⟩ := D.indep (s := p - 1) (by rw [cW]; omega) (T'.subtype fun v => v ∈ C) (by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun v hv => hT (hT' v hv), h2])
  exact iT v.1 (hT' _ (Finset.mem_subtype.1 hv)) w.1 (hT' _ (Finset.mem_subtype.1 hw)) a

/-- **Section 1: a normal occurs at most twice.**  A ray `s` of `S` is at a right angle to at most `|C| - 10` rays of the component
(so to at most four, two pairs, for fourteen rays). -/
theorem piece_normal (hR : ForcedZeroRule) (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S) (hC : Piece x S C)
    (hn : Fintype.card V ≤ C.ncard + 19) {s : V} (hs : s ∈ S) : {v | v ∈ C ∧ (orthGraph x).Adj v s}.ncard + 10 ≤ C.ncard := by
  classical
  obtain ⟨m, h, P⟩ := exists_pairing hx hM hO
  have hsC : s ∉ C := fun h' => hC.sub s h' hs
  obtain ⟨c, hc, h1⟩ := others_one hR hx hn ⟨s, hsC⟩
  have hc := rest_others hc
  set c' : Set V := {v | ∃ h : v ∉ C, (⟨v, h⟩ : {v // v ∉ C}) ∈ c}
  have hs' : s ∈ c' := ⟨hsC, h1⟩
  let D : Finset V := C.toFinset.filter fun v => h v ∉ c'
  have hD : ∀ v, v ∈ D ↔ v ∈ C ∧ h v ∉ c' := fun v => by simp [D]
  have h5 := five_zero hx hM P hC hc D hD
  -- `D` has two rays for each of its pairs
  have sub : ∀ t ∈ D.image P.base, 2 ≤ (D.filter fun v => P.base v = t).card := fun t ht => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hvC, hv0⟩ := (hD v).1 hv
    have hvS := hC.sub v hvC
    rw [← Finset.card_pair (P.vm v hvS).ne]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_filter.2 ⟨hv, rfl⟩
    · rw [Finset.mem_singleton.1 hz]
      exact Finset.mem_filter.2 ⟨(hD _).2 ⟨hC.closed v hvC _ (P.mS v hvS) (P.vm v hvS), by rw [P.hm hvS]; exact hv0⟩, P.base_m hvS⟩
  have h2 : (D.image P.base).card * 2 ≤ D.card := by
    rw [Finset.card_eq_sum_card_image P.base D, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ sub
  have dis : Disjoint ({v | v ∈ C ∧ (orthGraph x).Adj v s} : Set V) (D : Set V) := by
    rw [Set.disjoint_left]
    rintro v ⟨h1, h2⟩ h3
    exact ((hD v).1 h3).2 (P.normal v (hC.sub v h1) s hs h2 ▸ hs')
  have := Set.ncard_le_ncard (show ({v | v ∈ C ∧ (orthGraph x).Adj v s} : Set V) ∪ (D : Set V) ⊆ C by
    rintro v (h | h)
    exacts [h.1, ((hD v).1 h).1]) (Set.toFinite _)
  rw [Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _), Set.ncard_coe_finset] at this
  omega

/-- **Section 2.**  A component of fourteen rays, at most 33 rays in all: the other rays contain terminals with one of the fifteen
patterns.  (In the proof the terminals are the normals of the pairs of `C`; the statement does not say so.) -/
theorem piece_pattern (hR : ForcedZeroRule) (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S) (hC : Piece x S C)
    (h14 : C.ncard = 14) (hn : Fintype.card V ≤ 33) : ∃ P ∈ patterns, Placed (others x C) P := by
  classical
  obtain ⟨m, h, P⟩ := exists_pairing hx hM hO
  have cW : Fintype.card {v // v ∈ C} = 14 := by rw [← h14, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  obtain ⟨p, hp, τ, h1, h2, h3⟩ := (outside hR hx hM P hC (by omega)).shows cW
  exact ⟨p, hp, _, h1, h2, h3⟩

theorem baseCount_eq {Y : Type} [Fintype Y] (y : Y → E) [DecidableEq Y] [DecidableRel (orthGraph y).Adj] :
    baseCount y = ((orthGraph y).cliqueFinset 3).card :=
  congrArg Finset.card (Finset.ext fun t => by simp only [SimpleGraph.mem_cliqueFinset_iff])

/-- **The bases outside `C`**: all bases but one for each pair of `C`. -/
theorem bases_others (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S) (hC : Piece x S C) :
    22 ≤ 2 * baseCount (others x C) + C.ncard := by
  classical
  obtain ⟨m, h, P⟩ := exists_pairing hx hM hO
  have h11 := TenRequired.eleven_bases x hx.ks
  have hD : ∀ v, v ∈ C.toFinset ↔ v ∈ C := fun v => Set.mem_toFinset
  have hc := card_pairs P hC C.toFinset hD
  rw [← Set.ncard_eq_toFinset_card'] at hc
  have sub : (orthGraph x).cliqueFinset 3 ⊆ C.toFinset.image P.base ∪
      ((orthGraph (others x C)).cliqueFinset 3).image (Finset.map (Function.Embedding.subtype _)) := by
    intro t ht
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
    rw [Finset.mem_union]
    have key : ∀ v ∈ C, ∀ y z, (orthGraph x).Adj v y → (orthGraph x).Adj v z → (orthGraph x).Adj y z →
        P.base v = {v, y, z} := fun v hv y z a1 a2 a3 => by
      rcases P.base_of hM (hC.sub v hv) a1 a2 a3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [Finset.pair_comm]; rfl
    by_cases hp : p ∈ C
    · exact Or.inl (Finset.mem_image.2 ⟨p, (hD p).2 hp, key p hp q r pq pr qr⟩)
    by_cases hq : q ∈ C
    · refine Or.inl (Finset.mem_image.2 ⟨q, (hD q).2 hq, (key q hq p r pq.symm qr pr).trans (Finset.insert_comm _ _ _)⟩)
    by_cases hr : r ∈ C
    · refine Or.inl (Finset.mem_image.2 ⟨r, (hD r).2 hr, (key r hr p q pr.symm qr.symm pq).trans ?_⟩)
      rw [Finset.insert_comm, Finset.pair_comm]
    refine Or.inr (Finset.mem_image.2 ⟨{⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩}, ?_, by
      rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]; rfl⟩)
    refine SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨fun e => pq.ne (congrArg Subtype.val e), pq.2⟩,
      ⟨fun e => pr.ne (congrArg Subtype.val e), pr.2⟩, ⟨fun e => qr.ne (congrArg Subtype.val e), qr.2⟩, rfl⟩)
  have h1 := (h11.trans (Finset.card_le_card sub)).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  have h4 : baseCount (others x C) = ((orthGraph (others x C)).cliqueFinset 3).card := baseCount_eq _
  rw [h4]
  generalize ((orthGraph (others x C)).cliqueFinset 3).card = b at h1 ⊢
  generalize (C.toFinset.image P.base).card = p at h1 hc
  omega

/-- **Exactly seven pairs are impossible** for at most thirty rays. -/
theorem not_fourteen (hR : ForcedZeroRule) (hN : NoPlacement) (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S)
    (hC : Piece x S C) (hn : Fintype.card V ≤ 30) : C.ncard ≠ 14 := fun h14 => by
  obtain ⟨p, hp, h⟩ := piece_pattern hR hx hM hO hC h14 (by omega)
  have h1 := card_others C
  have h2 := bases_others hx hM hO hC
  exact hN _ (others x C) (isRays_sub hx.ks _) (by omega) (by omega) (others_one hR hx (by omega)) p hp h

/-- **At least sixteen rays** in every component outside `S`, for at most thirty rays. -/
theorem piece_sixteen (hR : ForcedZeroRule) (hN : NoPlacement) (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S)
    (hC : Piece x S C) (hn : Fintype.card V ≤ 30) : 16 ≤ C.ncard := by
  have h1 := piece_fourteen hR hx hM hO hC hn
  obtain ⟨k, hk⟩ := (piece_ten hx hM hO hC).2
  have h2 := not_fourteen hR hN hx hM hO hC hn
  omega

/-- **Nothing outside** if at most fifteen rays are outside. -/
theorem nothing_outside_fifteen (hR : ForcedZeroRule) (hN : NoPlacement) (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S)
    (hn : Fintype.card V ≤ 30) (hS : Fintype.card V ≤ S.ncard + 15) (v : V) : v ∈ S := by
  by_contra hv
  have p := piece_component (x := x) hv
  have h1 := piece_sixteen hR hN hx hM hO p hn
  have h2 := card_others S
  have h3 : (component x S v).ncard ≤ Sᶜ.ncard := Set.ncard_le_ncard p.sub (Set.toFinite _)
  have h4 := Set.ncard_add_ncard_compl S (Set.toFinite _) (Set.toFinite _)
  rw [Nat.card_eq_fintype_card] at h4
  omega

end SevenPairs
