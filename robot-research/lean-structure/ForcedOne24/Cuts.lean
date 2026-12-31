import ForcedOne24.Statement
import SmallCuts.Main
import SmallCuts.Angle
import LowMates.Pairs

/-! # Consequences for small cuts (math-model 057zzg, section 6)

`h20 : ThreeLoose.ZeroNeeds 20` (051e, a forced 0 needs 20 rays) and `h24 : ForcedOne.OneNeeds 24` (the theorem of `Main.lean`). -/

open Classical
open scoped InnerProductSpace
open TriangleRules BowTies OneCut SmallCuts
open TwoTerminals (absCos)

namespace ForcedOne24

variable {V : Type} {x : V → E} {p q : V} {A B S T : Set V}

theorem typ2_swap : typ2 x S q p = {s | (s.2, s.1) ∈ typ2 x S p q} := by
  ext ⟨a, b⟩
  exact ⟨fun ⟨c, h, h1, h2⟩ => ⟨c, h, h2, h1⟩, fun ⟨c, h, h1, h2⟩ => ⟨c, h, h2, h1⟩⟩

/-- The gadget of Clifton is symmetric in its marks. -/
theorem clifton_symm (h : IsClifton x S p q) : IsClifton x S q p := by
  obtain ⟨f, ⟨inj, e, o⟩, rfl, rfl⟩ := h
  let g : Fin 8 → Fin 8 := ![1, 0, 2, 3, 6, 7, 4, 5]
  have gg : ∀ i, g (g i) = i := by decide
  have gi : Function.Injective g := fun i j h => by rw [← gg i, h, gg]
  have key : ∀ i j, joined clifton (g i) (g j) ↔ joined clifton i j := by decide +kernel
  refine ⟨f ∘ g, ⟨inj.comp gi, ?_, fun i j => (o _ _).trans (key i j)⟩, rfl, rfl⟩
  rw [e, Set.range_comp, Set.range_eq_univ.2 fun i => ⟨g i, gg i⟩, Set.image_univ]

theorem absCos_symm (u w : E) : absCos u w = absCos w u := by
  rw [absCos, absCos, ThreeSquares.cosSq, ThreeSquares.cosSq, real_inner_comm w u, mul_comm (‖u‖ ^ 2)]

/-- At most two elements: a list of two. -/
theorem two_of_card [Finite V] {N : Set V} (h : N.ncard ≤ 2) (v : V) : ∃ y z, ∀ w ∈ N, w = y ∨ w = z := by
  rcases Nat.lt_or_ge N.ncard 2 with k | k
  · rcases (Set.ncard_le_one (Set.toFinite N)).1 (by omega) with k
    by_cases e : N.Nonempty
    · obtain ⟨y, hy⟩ := e; exact ⟨y, y, fun w hw => Or.inl (k w hw y hy)⟩
    · exact ⟨v, v, fun w hw => (e ⟨w, hw⟩).elim⟩
  · obtain ⟨y, z, -, e⟩ := Set.ncard_eq_two.1 (le_antisymm h k)
    exact ⟨y, z, fun w hw => by rw [e] at hw; exact hw⟩

variable [Fintype V]

theorem TwoCut.symm (h : TwoCut x p q A B) : TwoCut x q p A B := by
  refine ⟨?_, ?_, clifton_symm h.clifton, h.cardB, h.cardA, absCos_symm _ _ ▸ h.angle, fun n r hr => h.thirty n r hr.symm⟩
  · rw [typ2_swap, h.both]; ext ⟨a, b⟩; simp [and_comm]
  · exact (clifton_symm h.clifton).typ

/-- **A terminal of degree at most two in `A` can be deleted**: with 30 rays both marks have three neighbours in the large side. -/
theorem three_in_large (hx : IsRays x) (h24 : ForcedOne.OneNeeds 24) (pA : p ∈ A) (qA : q ∈ A) (pq : p ≠ q) (h : AllOne x A p) (hA : A.ncard ≤ 24) :
    3 ≤ (nbrs x q ∩ A).ncard := by
  by_contra k
  obtain ⟨y, z, hyz⟩ := two_of_card (N := nbrs x q ∩ A) (by omega) q
  have one : AllOne x (A \ {q}) p := fun c hc => by
    obtain ⟨d, hd, e⟩ := extend_ray hx qA (fun w hw o => hyz w ⟨o, hw⟩) hc
    exact (e p pq).1 (h d hd)
  have h1 := one.card hx h24 ⟨pA, pq⟩
  have h2 := Set.ncard_sdiff_singleton_add_one qA (Set.toFinite _)
  omega

/-- The marks have two neighbours in the gadget of Clifton. -/
theorem clifton_two (h : IsClifton x B p q) : 2 ≤ (nbrs x p ∩ B).ncard := by
  obtain ⟨f, ⟨inj, e, o⟩, rfl, rfl⟩ := h
  rw [← Set.ncard_pair (inj.ne (show (6 : Fin 8) ≠ 7 by decide))]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro w (rfl | rfl)
  exacts [⟨(o _ _).2 (by decide +kernel), e ▸ ⟨_, rfl⟩⟩, ⟨(o _ _).2 (by decide +kernel), e ▸ ⟨_, rfl⟩⟩]

/-- The first row of the table of 054b is the only one, with the sharper numbers. -/
theorem twoCut_of (hx : RayCritical x) (h24 : ForcedOne.OneNeeds 24) (hs : Sides2 x p q A B) (npq : ¬Orth x p q) (t : Table2 x p q A B) :
    TwoCut x p q A B := by
  have hr := hx.ks.isRays
  have hc := hs.card
  rcases t with ⟨tA, -, hB, h8, -⟩ | ⟨tA, -, -, -, -, hA⟩
  · have both : ∀ c, IsColouring x A c → p ∈ c ∧ q ∈ c := fun c hc => by
      have : (decide (p ∈ c), decide (q ∈ c)) ∈ typ2 x A p q := ⟨c, hc, by simp, by simp⟩
      rw [tA] at this
      simpa using this
    have pA : AllOne x A p := fun c hc => (both c hc).1
    have qA : AllOne x A q := fun c hc => (both c hc).2
    refine ⟨tA, hB.typ, hB, h8, pA.card hr h24 hs.pA, hB.angle hr, fun n r hr' => ?_⟩
    have hA : A.ncard ≤ 24 := by omega
    have three : 3 ≤ (nbrs x r ∩ A).ncard := by
      rcases hr' with rfl | rfl
      exacts [three_in_large hr h24 hs.qA hs.pA hs.ne.symm qA hA, three_in_large hr h24 hs.pA hs.qA hs.ne pA hA]
    have two : 2 ≤ (nbrs x r ∩ B).ncard := by
      rcases hr' with rfl | rfl
      exacts [clifton_two hB, clifton_two (clifton_symm hB)]
    refine ⟨three, ?_⟩
    have dis : Disjoint (nbrs x r ∩ A) (nbrs x r ∩ B) := by
      rw [Set.disjoint_left]
      rintro w ⟨o, h1⟩ ⟨-, h2⟩
      have o : Orth x r w := o
      rcases hr' with rfl | rfl <;> rcases (hs.meet w).1 ⟨h1, h2⟩ with rfl | rfl
      exacts [not_orth_self hr _ o, npq o, npq (sym0 o), not_orth_self hr _ o]
    have k := Set.ncard_le_ncard (Set.union_subset (Set.inter_subset_left (s := nbrs x r) (t := A)) (Set.inter_subset_left (s := nbrs x r) (t := B)))
      (Set.toFinite _)
    rw [Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)] at k
    omega
  · have one : AllOne x A p := fun c hc => by
      have : (decide (p ∈ c), decide (q ∈ c)) ∈ typ2 x A p q := ⟨c, hc, by simp, by simp⟩
      rw [tA] at this
      simpa using congrArg Prod.fst this
    have := one.card hr h24 hs.pA
    omega

/-- **Section 6, two-vertex cuts.**  At least 30 rays, two components, marks not at a right angle, and for any two sides one is the gadget of Clifton and the
other one forces both marks to 1. -/
theorem two_vertex_cut (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h24 : ForcedOne.OneNeeds 24) (hn : Fintype.card V ≤ 31) (pq : p ≠ q)
    (h : ¬(withoutTwo x p q).Connected) : 30 ≤ Fintype.card V ∧ ¬Orth x p q ∧ Nat.card (withoutTwo x p q).ConnectedComponent = 2 ∧
      (∃ A B, Sides2 x p q A B) ∧ ∀ A B, Sides2 x p q A B → TwoCut x p q A B ∨ TwoCut x p q B A := by
  obtain ⟨-, npq, h2, hs, tab⟩ := two_rays hx h20 (LowMates.oneNeeds_mono (by norm_num) h24) hn pq h
  have nqp : ¬Orth x q p := fun o => npq (sym0 o)
  have all : ∀ A B, Sides2 x p q A B → TwoCut x p q A B ∨ TwoCut x p q B A := by
    intro A B hs
    rcases tab A B hs with t | t | t | t
    exacts [Or.inl (twoCut_of hx h24 hs npq t), Or.inl (twoCut_of hx h24 hs.swap nqp t).symm, Or.inr (twoCut_of hx h24 hs.symm npq t),
      Or.inr (twoCut_of hx h24 hs.symm.swap nqp t).symm]
  refine ⟨?_, npq, h2, hs, all⟩
  obtain ⟨A, B, hs⟩ := hs
  have hc := hs.card
  rcases all A B hs with k | k
  · have := k.cardA; have := k.cardB; omega
  · have := k.cardA; have := k.cardB; omega

/-! ### Four edges -/

/-- No crossing base: the side outside `T` forces a one, if `T` is small. -/
theorem large_24 (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h24 : ForcedOne.OneNeeds 24) (h : (across x S).ncard = 4)
    (h0 : (crossingBases x S).ncard = 0) (hT : Sᶜ.ncard ≤ 13) : 24 ≤ S.ncard := by
  have hr := hx.ks.isRays
  have h0 : crossingBases x S = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 h0
  obtain ⟨f, inj, e⟩ := four_list h
  have mem : ∀ i, f i ∈ across x S := fun i => by rw [e]; exact ⟨i, rfl⟩
  have C : Cut4 x S (fun i => (f i).1) fun i => (f i).2 := by
    refine ⟨fun i j h1 h2 => inj (Prod.ext h1 h2), fun i => (mem i).1, fun i => (mem i).2.1, fun i => (mem i).2.2, fun p hp q hq o => ?_, fun T hT => ?_⟩
    · have : (p, q) ∈ across x S := ⟨hp, hq, o⟩
      rw [e] at this
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by simp [hi], by simp [hi]⟩
    · by_contra k
      push Not at k
      have : Set.range T ∈ crossingBases x S := ⟨T, hT, rfl, k.2, k.1⟩
      rw [h0] at this
      exact this
  obtain ⟨i, d, hd, hi⟩ := three_of_four (B := Sᶜ) hr h20 (LowMates.oneNeeds_mono (by norm_num) h24) hT C.memB
  have forced : AllOne x S (f i).1 := fun c hc => by
    obtain ⟨j, h1, h2⟩ := C.no_glue hx.ks hc hd
    by_cases ji : j = i
    · exact ji ▸ h1
    · exact (hi j ji h2).elim
  exact forced.card hr h24 (C.memA i)

/-- **One crossing base**: the small side is a ray and one or two private bases, and the other side alone forces a one. -/
theorem one_base (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h24 : ForcedOne.OneNeeds 24) (hn : Fintype.card V ≤ 31)
    (hS : 4 ≤ S.ncard) (hS' : 4 ≤ Sᶜ.ncard) (h : (across x S).ncard = 4) (h1 : (crossingBases x S).ncard = 1) :
    ∃ T, (T = S ∨ T = Sᶜ) ∧ IsRayAnd x T ∧ 24 ≤ Tᶜ.ncard := by
  have h23 : ForcedOne.OneNeeds 23 := LowMates.oneNeeds_mono (by norm_num) h24
  have hr := hx.ks.isRays
  obtain ⟨R, c1⟩ := Set.ncard_eq_one.1 h1
  obtain ⟨v, y, z, eR, vy, vz, yz, hy, hz⟩ := apex_of (S := S) (x := x) (R := R) (by rw [c1]; rfl)
  have key : ∀ {S : Set V}, 4 ≤ S.ncard → 4 ≤ Sᶜ.ncard → (across x S).ncard = 4 → crossingBases x S = {R} → v ∈ S → y ∉ S → z ∉ S →
      IsRayAnd x S ∧ 24 ≤ Sᶜ.ncard := by
    intro S hS hS' h c1 vS yS zS
    have n := hr.ne_of_orth yz
    have sub : ({(v, y), (v, z)} : Set (V × V)) ⊆ across x S := by
      rintro _ (rfl | rfl)
      exacts [⟨vS, yS, vy⟩, ⟨vS, zS, vz⟩]
    have p2 : ({(v, y), (v, z)} : Set (V × V)).ncard = 2 := Set.ncard_pair fun e => n (congrArg Prod.snd e)
    have only : ∀ w, Orth x v w → w ∉ S → w = y ∨ w = z := by
      intro w o hw
      by_contra k
      push Not at k
      have h1 := at_ray hx h20 h23 hn v (other hS v) (other hS' v)
      have sub : ({(v, y), (v, z), (v, w)} : Set (V × V)) ⊆ across x S ∩ {e | e.1 = v ∨ e.2 = v} := by
        rintro _ (rfl | rfl | rfl)
        exacts [⟨⟨vS, yS, vy⟩, Or.inl rfl⟩, ⟨⟨vS, zS, vz⟩, Or.inl rfl⟩, ⟨⟨vS, hw, o⟩, Or.inl rfl⟩]
      have h3 := Set.ncard_le_ncard sub (Set.toFinite _)
      rw [Set.ncard_eq_three.2 ⟨_, _, _, fun e => n (congrArg Prod.snd e), fun e => k.1 (congrArg Prod.snd e).symm, fun e => k.2 (congrArg Prod.snd e).symm, rfl⟩] at h3
      omega
    have h2 : (across x S \ {(v, y), (v, z)}).ncard = 2 := by
      have := Set.ncard_sdiff_add_ncard_of_subset sub (Set.toFinite _)
      omega
    obtain ⟨e, f, -, ef⟩ := Set.ncard_eq_two.1 h2
    have mem : ∀ i : Fin 2, ![e, f] i ∈ across x S \ {(v, y), (v, z)} := by
      intro i; rw [ef]; fin_cases i <;> simp
    have C : Cut1 x v S (insert v Sᶜ) (fun i => (![e, f] i).1) fun i => (![e, f] i).2 := by
      refine ⟨fun w => ?_, fun w => ?_, fun i => (mem i).1.1, fun i => Or.inr (mem i).1.2.1, fun i k => ?_, fun i k => (mem i).1.2.1 (k ▸ vS), fun i => (mem i).1.2.2,
        fun p hp q hq pv qv o => ?_, fun T hT => ?_⟩
      · by_cases k : w ∈ S
        exacts [Or.inl k, Or.inr (Or.inr k)]
      · constructor
        · rintro ⟨h1, h2 | h2⟩
          exacts [h2, absurd h1 h2]
        · rintro rfl; exact ⟨vS, Or.inl rfl⟩
      · have o := (mem i).1.2.2
        rw [k] at o
        apply (mem i).2
        rcases only _ o (mem i).1.2.1 with e' | e'
        exacts [Or.inl (Prod.ext k e'), Or.inr (Prod.ext k e')]
      · have : (p, q) ∈ across x S \ {(v, y), (v, z)} := ⟨⟨hp, hq.resolve_left qv, o⟩, by
          rintro (h | h) <;> exact pv (congrArg Prod.fst h)⟩
        rw [ef] at this
        rcases this with h | h
        exacts [⟨0, congrArg Prod.fst h, congrArg Prod.snd h⟩, ⟨1, congrArg Prod.fst h, congrArg Prod.snd h⟩]
      · by_contra k
        push Not at k
        obtain ⟨⟨i, hi⟩, j, hj⟩ := k
        have hj' : T j ∈ S := by_contra fun h => hj (Or.inr h)
        have : Set.range T ∈ crossingBases x S := ⟨T, hT, rfl, ⟨j, hj'⟩, i, hi⟩
        rw [c1, Set.mem_singleton_iff, eR] at this
        have : T j ∈ ({v, y, z} : Set V) := this ▸ ⟨j, rfl⟩
        rcases this with e | e | e
        exacts [hj (Or.inl e), yS (e ▸ hj'), zS (e ▸ hj')]
    have onlyc : ∀ w ∈ insert v Sᶜ, Orth x v w → w = y ∨ w = z := fun w hw o => by
      rcases hw with rfl | hw
      exacts [(not_orth_self hr _ o).elim, only w o hw]
    have cp : Copy x v (insert v Sᶜ) := ⟨y, Or.inr yS, z, Or.inr zS, vy, vz, yz, onlyc⟩
    rcases C.big hx h20 h23 with b | b
    · exact (C.copy_small hx h20 h23 hn b (by rw [Set.ncard_insert_of_notMem (show v ∉ Sᶜ from fun k => k vS) (Set.toFinite _)]; omega) cp).elim
    · refine ⟨C.symm.copy_large hx h20 h23 hn b hS cp, ?_⟩
      -- without the copy of `v` the end is still forced
      obtain ⟨a1, -⟩ := C.symm.core hx h20 h23 hn b hS
      have e' : insert v Sᶜ \ {v} = Sᶜ := by
        ext w
        constructor
        · rintro ⟨rfl | h, k⟩
          exacts [(k rfl).elim, h]
        · exact fun h => ⟨Or.inr h, fun k => h (by rw [show w = v from k]; exact vS)⟩
      have one : AllOne x Sᶜ (![e, f] 0).2 := fun c hc => by
        obtain ⟨d, hd, k⟩ := extend_ray hr (A := insert v Sᶜ) (Or.inl rfl) onlyc (by rwa [e'])
        exact (k _ (C.bv 0)).1 (a1 0 d hd)
      exact one.card hr h24 (mem 0).1.2.1
  by_cases vS : v ∈ S
  · exact ⟨S, Or.inl rfl, key hS hS' h c1 vS (hy.1 vS) (hz.1 vS)⟩
  · have y' : y ∈ S := by tauto
    have z' : z ∈ S := by tauto
    exact ⟨Sᶜ, Or.inr rfl, key hS' (by rwa [compl_compl]) (by rwa [across_compl_ncard]) (by rwa [crossingBases_compl]) vS (fun k => k y') fun k => k z'⟩

/-- **Section 6, four-edge cuts.** -/
theorem four_edge_cut (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h24 : ForcedOne.OneNeeds 24) (hn : Fintype.card V ≤ 31)
    (hS : 4 ≤ S.ncard) (hS' : 4 ≤ Sᶜ.ncard) (h : (across x S).ncard = 4) :
    ∃ T, (T = S ∨ T = Sᶜ) ∧ FourTable x T (crossingBases x S).ncard := by
  have h23 : ForcedOne.OneNeeds 23 := LowMates.oneNeeds_mono (by norm_num) h24
  have hr := hx.ks.isRays
  have cT : ∀ T : Set V, T.ncard + Tᶜ.ncard = Fintype.card V := fun T => by rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  obtain ⟨T, hT, k⟩ := four_edges hx h20 h23 hn hS hS' h
  have aT : (across x T).ncard = 4 := by rcases hT with rfl | rfl; exacts [h, by rwa [across_compl_ncard]]
  have bT : crossingBases x T = crossingBases x S := by rcases hT with rfl | rfl; exacts [rfl, crossingBases_compl]
  have T4 : 4 ≤ T.ncard ∧ 4 ≤ Tᶜ.ncard := by rcases hT with rfl | rfl; exacts [⟨hS, hS'⟩, ⟨hS', by rwa [compl_compl]⟩]
  rcases k with ⟨k0, k, -⟩ | ⟨k1, -⟩ | ⟨k2, p, q, hs, t, size⟩
  · have big : T.ncard ≤ 13 → 24 ≤ Tᶜ.ncard := fun h' => large_24 hx h20 h24 (by rwa [across_compl_ncard]) (by rw [crossingBases_compl, bT, k0]) (by rwa [compl_compl])
    have := cT T
    rcases k with ⟨k, h6⟩ | ⟨-, h8⟩
    · have := big (by omega)
      exact ⟨T, hT, Or.inl ⟨k0, k, h6, by omega⟩⟩
    · have := big (by omega); omega
  · obtain ⟨T, hT, k, big⟩ := one_base hx h20 h24 hn hS hS' h k1
    have := cT T
    refine ⟨T, hT, Or.inr (Or.inl ⟨k1, k, ?_⟩)⟩
    obtain ⟨v, -, ⟨-, h4⟩ | ⟨f, -, -, -, h7⟩⟩ := k
    exacts [Or.inl h4, Or.inr ⟨h7, by omega⟩]
  · have npq := (hs.table hx h20 h23 hn).1
    have C := twoCut_of hx h24 hs npq t
    have hc := hs.card
    have hB := C.cardB
    have hA := C.cardA
    have T8 : T.ncard = 8 := by
      have := Set.ncard_le_ncard (Set.subset_union_left (s := T) (t := {p, q})) (Set.toFinite _)
      omega
    have e : T ∪ {p, q} = T := (Set.eq_of_subset_of_ncard_le Set.subset_union_left (by omega) (Set.toFinite _)).symm
    have pT : p ∈ T := e ▸ Or.inr (Or.inl rfl)
    refine ⟨T, hT, Or.inr (Or.inr ⟨k2, T8, ?_, p, q, hs, C⟩)⟩
    by_contra k
    have n30 : Fintype.card V = 30 := by omega
    -- `p` has at most two neighbours in the large side
    have h3 := (C.thirty n30 p (Or.inl rfl)).1
    have h1 := at_ray hx h20 h23 hn p (other T4.1 p) (other T4.2 p)
    have h2 := Set.ncard_le_ncard_of_injOn (s := nbrs x p ∩ (Tᶜ ∪ {p, q})) (t := across x T ∩ {e | e.1 = p ∨ e.2 = p}) (fun w => (p, w))
      (fun w hw => ⟨⟨pT, by
        rcases hw.2 with k | rfl | rfl
        exacts [k, (not_orth_self hr _ hw.1).elim, (npq hw.1).elim], hw.1⟩, Or.inl rfl⟩) (fun a _ b _ e => congrArg Prod.snd e) (Set.toFinite _)
    omega

end ForcedOne24
