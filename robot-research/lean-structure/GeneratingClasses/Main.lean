import GeneratingClasses.Statement

/-! # The theorem of 107i -/

open scoped InnerProductSpace
open TriangleRules OneCut OneFailure UnreachedComponent TwoExceptions
open SevenPairs (reached subset_reached)

namespace GeneratingClasses

variable {V : Type} {x : V → E} {S : Set V} {F : Fin 3 → V}

/-- The signs of any rays solve the equations. -/
theorem signs_free (hx : IsKS x) (hb : ∀ i j, i ≠ j → (orthGraph x).Adj (F i) (F j)) : SignsFree (orthGraph x) := by
  obtain ⟨σ, D, h1, h2, -, h4, h5, h6⟩ := signs_fit (S := ∅) hx hb ⟨fun _ => 1, fun v hv => absurd hv (Set.notMem_empty v)⟩
  exact ⟨σ, D, h1, h2, h4, h5, h6⟩

variable [Fintype V]

theorem Generation.obstacle (H : Generation) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (h : IsOneFailure (orthGraph x) S F) : outside x S = ∅ ∨ Obstacle x S F :=
  (alone_or_obstacle H.zeroRule H.placement H.eight H.nine hx hn h).imp_left fun e => by unfold outside; rw [e, Set.compl_univ]

/-- **Section 2**: if an independent part of `O` contains an axis and meets every pair, there are only three rays outside. -/
theorem three_of_available (W : ForcedOne.OneNeeds 25) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
    (i : Fin 3) (a : ¬Shut (orthGraph x) (outside x S) (mu x S) (F i)) : OnlyF x S F := by
  have f := forces_of_available hx.ks h o ⟨i, rfl⟩ a
  have c := forced_card hx.ks W (blk_in o (o.axes i)) f
  have s := split (x := x) (S := S)
  rcases small_any_order hx h o with e | ⟨e, -⟩ | e
  · exact e
  all_goals omega

/-- **Through nine rays outside there is only the exception**; no run is needed. -/
theorem through_nine (W : ForcedOne.OneNeeds 25) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F) :
    OnlyF x S F ∨ 10 ≤ (outside x S).ncard := by
  have W' : ForcedOne.OneNeeds 23 := fun Y _ y u h1 h2 => (by norm_num : 23 ≤ 25).trans (W Y y u h1 h2)
  have s := split (x := x) (S := S)
  rcases nine_any_order hx h o W' with e | ⟨e, ⟨-, u, hu, -, -, -, f, -⟩, -⟩ | ⟨e, e'⟩ | e
  · exact Or.inl e
  · have := forced_card hx.ks W (subset_reached hu) f; omega
  · by_cases k : 10 ≤ (outside x S).ncard
    · exact Or.inr k
    · omega
  · exact Or.inr e

theorem deg091 : ∀ a b c : Fin 23, adj091 a b = true → adj091 a c = true → adj091 b c = true →
    4 ≤ (Finset.univ.filter fun i => adj091 a i = true).card ∨ 4 ≤ (Finset.univ.filter fun i => adj091 b i = true).card ∨ 4 ≤ (Finset.univ.filter fun i => adj091 c i = true).card := by
  decide +kernel

/-- **Section 3: from ten rays outside on, every chosen ray can be selected** in `R ∪ F`. -/
theorem selectable_ten (N : NinetyOne) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (hT : (Cutting.bases x).card ≤ 14) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
    (h10 : 10 ≤ (outside x S).ncard) : Selectable (orthGraph x) S (outside x S) F (blk x S) := by
  classical
  intro s hs
  have sp := split (x := x) (S := S)
  have sc := side_card h o
  have s8 := side_eight hx h o
  set Y := reached x S ∪ Set.range F with hYdef
  have hY : s ∈ Y := Or.inl (subset_reached hs)
  have hF : ∀ i, F i ∈ Y := fun i => Or.inr ⟨i, rfl⟩
  have hc : ∃ c, ColoursOn (orthGraph x) Y c ∧ s ∈ c := by
    by_contra hno
    have adj : ∀ a b : Y, (orthGraph fun v : Y => x v).Adj a b ↔ (orthGraph x).Adj a b := fun a b =>
      ⟨fun k => ⟨fun e => k.1 (Subtype.ext e), k.2⟩, fun k => ⟨fun e => k.1 (congrArg Subtype.val e), k.2⟩⟩
    have lft : ∀ c, ColoursOn (orthGraph fun v : Y => x v) Set.univ c → ColoursOn (orthGraph x) Y (Subtype.val '' c) := by
      intro c hc
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨v, -, rfl⟩; exact v.2
      · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ a
        exact hc.indep v hv w hw ((adj _ _).2 a)
      · intro a ha b hb d hd t
        rcases hc.meets ⟨a, ha⟩ trivial ⟨b, hb⟩ trivial ⟨d, hd⟩ trivial ⟨(adj _ _).2 t.1, (adj _ _).2 t.2.1, (adj _ _).2 t.2.2⟩ with k | k | k
        exacts [Or.inl ⟨_, k, rfl⟩, Or.inr (Or.inl ⟨_, k, rfl⟩), Or.inr (Or.inr ⟨_, k, rfl⟩)]
    obtain ⟨e, -, he⟩ := N Y (fun v => x v) ⟨s, hY⟩ ⟨fun _ => hx.ks.ne_zero _, fun _ _ n => hx.ks.not_parallel _ _ fun e => n (Subtype.ext e)⟩
      (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega) (fun L hL => by
        have : L.card ≤ (inside x Y).card := by
          refine Finset.card_le_card_of_injOn (fun t => t.map (Function.Embedding.subtype _)) (fun t ht => ?_) fun _ _ _ _ e => Finset.map_injective _ e
          obtain ⟨a, b, d, ⟨k1, k2, k3⟩, rfl⟩ := base_iff.1 (hL t ht).1
          refine Finset.mem_coe.2 (mem_inside.2 ⟨base_iff.2 ⟨a, b, d, ⟨(adj _ _).1 k1, (adj _ _).1 k2, (adj _ _).1 k3⟩, by simp [Finset.map_insert]⟩, fun v hv => ?_⟩)
          obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hv
          exact w.2
        omega) fun c hc hm => hno ⟨Subtype.val '' c, lft c hc, ⟨_, hm, rfl⟩⟩
    · -- the base `F` has three rays of degree three, and 091 has no such base
      have dF : ∀ i, (Finset.univ.filter fun j => adj091 (e.symm ⟨F i, hF i⟩) j = true).card ≤ 3 := by
        intro i
        have sub : (Finset.univ.filter fun j => adj091 (e.symm ⟨F i, hF i⟩) j = true).image (fun j => (e j : V)) ⊆ insert (blk x S (F i)) ((Finset.univ.erase i).image F) := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
          have a := (he _ _).2 (Finset.mem_filter.1 hj).2
          rw [e.apply_symm_apply] at a
          have a := (adj _ _).1 a
          rcases (e j).2 with k | ⟨l, k⟩
          · exact Finset.mem_insert.2 (Or.inl (nbr o (o.axes i) k a))
          · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, Finset.mem_erase.2 ⟨fun q => a.ne ?_, Finset.mem_univ _⟩, k⟩)
            show F i = _
            rw [← k, q]
        have c1 := Finset.card_le_card sub
        rw [Finset.card_image_of_injective _ fun a b q => e.injective (Subtype.ext q)] at c1
        have c2 := Finset.card_insert_le (blk x S (F i)) ((Finset.univ.erase i).image F)
        have c3 := Finset.card_image_le (s := Finset.univ.erase i) (f := F)
        have c4 : (Finset.univ.erase i).card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; rfl
        omega
      have aF : ∀ i j, i ≠ j → adj091 (e.symm ⟨F i, hF i⟩) (e.symm ⟨F j, hF j⟩) = true := fun i j n => by
        rw [← he, e.apply_symm_apply, e.apply_symm_apply, adj]; exact h.base i j n
      have := deg091 _ _ _ (aF 0 1 (by decide)) (aF 0 2 (by decide)) (aF 1 2 (by decide))
      have := dF 0; have := dF 1; have := dF 2
      omega
  obtain ⟨c, hc, hsc⟩ := hc
  have e : (outside x S)ᶜ = reached x S := by rw [outside, compl_compl]
  refine ⟨c ∩ reached x S, e.symm ▸ hc.mono Set.subset_union_left, ⟨hsc, subset_reached hs⟩, ?_⟩
  have key : ∀ i, F i ∈ c → ∃ i, blk x S (F i) ∉ c ∩ reached x S := fun i hi => ⟨i, fun k => hc.indep _ hi _ k.1 (blk_spec o (o.axes i)).2⟩
  rcases hc.meets _ (hF 0) _ (hF 1) _ (hF 2) ⟨h.base 0 1 (by decide), h.base 0 2 (by decide), h.base 1 2 (by decide)⟩ with k | k | k
  exacts [key _ k, key _ k, key _ k]

theorem unsigned (hx : RayCritical x) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F) : Unsigned (orthGraph x) S (outside x S) F (mu x S) (blk x S) := by
  classical
  have C := sides hx h o
  have B := blocked hx h o
  refine ⟨C, four_selected hx.ks h, ?_, fun v => ?_, C.lost B, C.active B, B⟩
  · obtain ⟨A, hA, hA', -⟩ := four_interiors hx.ks h
    have d : Disjoint S (A : Set V) := Set.disjoint_right.2 fun v hv => (hA' v hv).1
    have sub : S ∪ (A : Set V) ⊆ (outside x S)ᶜ := by
      rw [outside, compl_compl]
      exact Set.union_subset subset_reached fun v hv => (hA' v hv).2.2
    have := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _), Set.ncard_coe_finset] at this
    have := four_selected hx.ks h
    omega
  · rw [mult_card, triangles_card]; exact NineRequired.through_le hx.ks v

/-- **The theorem of 107i.**  A ray-critical system of at most thirty rays and at most fourteen bases, any independent set `S` that meets all bases except `F`: `S` generates every ray, or exactly
`F` is left out, its rays are private of degree three, and their three other neighbours are different and forced to one by the rest. -/
theorem generates (H : Cited) (R : Runs) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (hT : (Cutting.bases x).card ≤ 14) (h : IsOneFailure (orthGraph x) S F) :
    reached x S = Set.univ ∨ JustF x S F := by
  rcases H.toGeneration.obstacle hx hn h with e | o
  · exact Or.inl (Set.compl_empty_iff.1 e)
  rcases through_nine H.wings hx hn h o with e | h10
  · exact Or.inr (justF hx h o e)
  exfalso
  have U := unsigned hx h o
  have sg := signs_free hx.ks h.base
  have sel := selectable_ten H.ninetyOne hx hn hT h o h10
  have tT : (triangles (orthGraph x)).ncard ≤ 14 := by rw [triangles_card]; exact hT
  have O' : Outside (orthGraph x) S (outside x S) F (mu x S) (blk x S) := ⟨U, sg, H.sixForOne V x S F hx.ks h, fun v => by have := H.tenOff V x hx.ks hn v; omega, fun a b c hb => by
      have h1 := H.eightOff V x hx hn a b c hb
      by_cases k : 14 ≤ (Cutting.bases x).card
      · have := H.nineOff V x hx hn k a b c hb; omega
      · omega, fun a b hab no => by have := H.extraPair V x hx.ks hn a b hab no; omega⟩
  have r1 := R.eleven V _ S _ F _ _ hn tT U sg sel
  have r2 := R.twelve V _ S _ F _ _ hn tT O' sel
  have r3 := R.fourteen V _ S _ F _ _ hn tT O' sel
  have r4 := R.large V _ S _ F _ _ hn tT O' sel
  omega

omit [Fintype V] in
/-- Three private rays of degree three are never reached. -/
theorem not_reached (h : IsOneFailure (orthGraph x) S F) (d : ∀ i, {w | (orthGraph x).Adj (F i) w}.ncard = 3) : ∀ i, F i ∉ reached x S := by
  have key : ∀ v, v ∈ reached x S → ∀ i, v ≠ F i := by
    intro v hv
    induction hv with
    | start v hv => exact fun i e => h.out i (e ▸ hv)
    | perp v a b ha hb ab h1 h2 iha ihb =>
      rintro i rfl
      have sub : insert a (insert b (F '' {j | j ≠ i})) ⊆ {w | (orthGraph x).Adj (F i) w} := by
        rintro w (rfl | rfl | ⟨j, hj, rfl⟩)
        exacts [h1, h2, h.base i j (Ne.symm hj)]
      have fin : {w | (orthGraph x).Adj (F i) w}.Finite := Set.finite_of_ncard_ne_zero (by rw [d i]; norm_num)
      have c := Set.ncard_le_ncard sub fin
      have f0 : (F '' {j | j ≠ i}).Finite := Set.toFinite _
      have inj : Function.Injective F := fun i j e => by by_contra hij; exact (h.base i j hij).ne e
      have c2 : (F '' {j | j ≠ i}).ncard = 2 := by
        rw [Set.ncard_image_of_injective _ inj, show ({j | j ≠ i} : Set (Fin 3)) = ((Finset.univ.erase i : Finset (Fin 3)) : Set (Fin 3)) by ext; simp, Set.ncard_coe_finset,
          Finset.card_erase_of_mem (Finset.mem_univ i)]; rfl
      rw [Set.ncard_insert_of_notMem (by
          rintro (e | ⟨j, -, e⟩)
          exacts [ab e, iha j e.symm]) (f0.insert _), Set.ncard_insert_of_notMem (by rintro ⟨j, -, e⟩; exact ihb j e.symm) f0, c2, d i] at c
      omega
  exact fun i k => key _ k i rfl

/-- **Generation fails exactly if all three missed rays are private of degree three.** -/
theorem fails_iff (H : Cited) (R : Runs) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (hT : (Cutting.bases x).card ≤ 14) (h : IsOneFailure (orthGraph x) S F) :
    reached x S ≠ Set.univ ↔ ∀ i, mult (orthGraph x) (F i) = 1 ∧ {w | (orthGraph x).Adj (F i) w}.ncard = 3 := by
  constructor
  · intro k i
    obtain ⟨-, a, b, -⟩ := (generates H R hx hn hT h).resolve_left k
    exact ⟨a i, b i⟩
  · intro k e
    exact not_reached h (fun i => (k i).2) 0 (e ▸ Set.mem_univ _)

end GeneratingClasses
