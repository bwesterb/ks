import ThreeChains.Sides
import LooseFull.Family

/-! # Section 1: every met base has a free leaf; the count -/

open scoped InnerProductSpace
open TriangleRules OneFailure AnyDeletion FieldRecovered
open TwoThreefold (bases)
open Classical

namespace ThreeChains

variable {V : Type} {x : V → E} {F : Fin 3 → V} {S : Set V}

/-- The octants of a frame (064i section 2): if every member of `S` is in exactly one coordinate plane of `e`, then the rays of `F` are on its axes. -/
theorem axes_of_frame (hx : IsKS x) (fail : IsOneFailure (orthGraph x) S F) {e : Fin 3 → E} (he : Orthonormal ℝ e) (hp : ∀ v ∈ S, ∃ i, SignField.Side (SignField.coord x e v) i) (i : Fin 3) :
    ∃ m, ∀ n, n ≠ m → ⟪e n, x (F i)⟫_ℝ = 0 := by
  obtain ⟨e', fl, nn⟩ := SignField.exists_flip x e (F i)
  by_cases ps : SignField.Pos (SignField.coord x e' (F i))
  · exfalso
    obtain ⟨p, q, r, hb, ⟨np, nq, nr⟩, ns⟩ := SignField.octant_misses hx (fl.orthonormal he)
    have out : ∀ w, (w = p ∨ w = q ∨ w = r) → w ∉ S := fun w hw hS => by
      obtain ⟨m, hm⟩ := hp w hS
      exact ns w hw m (fl.side w m hm)
    rcases fail.met p q r hb with k | k | k | k
    · exact out p (Or.inl rfl) k
    · exact out q (Or.inr (Or.inl rfl)) k
    · exact out r (Or.inr (Or.inr rfl)) k
    · rcases k i with k | k | k
      exacts [np (k ▸ ps), nq (k ▸ ps), nr (k ▸ ps)]
  · obtain ⟨m, hm⟩ := SignField.onAxis_of nn ps
    exact ⟨m, fun n hn => (fl.zero (F i) n).1 (hm n hn)⟩

/-- **No met base has both leaves blocked by further members of `S`** (064i), if `K ≠ L` and there is an interior. -/
theorem noDouble (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hr : SevenPairs.reached x S = Set.univ) (ex : (interiors x S F).Nonempty)
    (hF : CosineField.cosField x ≠ LinearRelations.partField x S) : NoDouble (orthGraph x) S := by
  intro s hs y z hb d hd e he ds es yd ze
  have m := SignField.middle_of_base hx h.indep hb hs hd he ds es yd ze
  have hE : ¬∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, SignField.t x p q r ∈ LinearRelations.partField x S := fun k => hF (by
    rw [(SignField.field_of_alone hx h hr).1]
    refine le_antisymm (Subfield.closure_le.2 ?_) fun z hz => Subfield.subset_closure (Or.inl hz)
    rintro z (hz | ⟨i, hi, j, hj, k', hk, rfl⟩)
    · exact hz
    · rw [SignField.tri_eq]; exact k i hi j hj k' hk)
  obtain ⟨f, hf, sd⟩ := SignField.three_planes (SignField.selection_of_indep hx h.indep) le_rfl m hE
  choose ax hax using axes_of_frame hx h hf sd
  have par : ∀ i (v : V), ⟪x (F i), x v⟫_ℝ = ⟪f (ax i), x (F i)⟫_ℝ * ⟪f (ax i), x v⟫_ℝ := fun i v => by
    rw [SignField.dot (x := x) hf (F i) v]
    refine (Finset.sum_eq_single (ax i) (fun n _ hn => ?_) (by simp)).trans rfl
    show ⟪f n, x (F i)⟫_ℝ * _ = 0
    rw [hax i n hn, zero_mul]
  have n0 : ∀ i, ⟪f (ax i), x (F i)⟫_ℝ ≠ 0 := fun i k => hx.ne_zero (F i) (inner_self_eq_zero.1 (by rw [par, k, zero_mul] : ⟪x (F i), x (F i)⟫_ℝ = 0))
  have inj : Function.Injective ax := fun i j k => by
    by_contra n
    have o := (h.base i j n).2
    rw [par, k] at o
    exact mul_ne_zero (k ▸ n0 i) (n0 j) o
  obtain ⟨t, ht, int⟩ := ex
  obtain ⟨i, hi, -⟩ := sd t ht
  obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 inj) i
  exact int j (by rw [par]; exact mul_eq_zero_of_right _ hi)

/-- **The count.**  `C`: bases other than `F` that have no axis and no common leaves. -/
theorem count [Fintype V] {G : SimpleGraph V} (sq : OneCut.NoSquare G) (fail : IsOneFailure G S F) (two : ∀ i, ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ G.Adj (F i) s ∧ G.Adj (F i) t) (ND : NoDouble G S)
    {S' : Finset V} (hS : ∀ s, s ∈ S' ↔ s ∈ S) {C : Finset (Finset V)} (hC : ∀ T ∈ C, T ∈ bases G) (cF : ∀ T ∈ C, ∀ i, F i ∉ T) (sep : ∀ T ∈ C, ∀ T' ∈ C, T ≠ T' → ∀ l ∈ T, l ∈ T' → l ∈ S) :
    (bases G).card + S'.card + 2 + C.card ≤ Fintype.card V := by
  let P : Finset V := Finset.univ.image F
  have inj : Function.Injective F := fun i j h => by by_contra k; exact (fail.base i j k).ne h
  have cP : P.card = 3 := by simp only [P]; rw [Finset.card_image_of_injective _ inj]; rfl
  have mP : ∀ z, z ∈ P ↔ ∃ i, F i = z := fun z => by simp [P]
  have b1 : ∀ {T}, T ∈ bases G → ∀ {u v}, u ∈ T → v ∈ T → u ≠ v → G.Adj u v := fun hT _ _ hu hv n => LooseFull.base_adj hT hu hv n
  have Pb : P ∈ bases G := by
    refine SimpleGraph.mem_cliqueFinset_iff.2 ⟨fun u hu v hv n => ?_, cP⟩
    obtain ⟨i, rfl⟩ := (mP u).1 hu; obtain ⟨j, rfl⟩ := (mP v).1 hv
    exact fail.base i j fun k => n (k ▸ rfl)
  -- the member of `S` in a met base
  have met : ∀ T ∈ bases G, T ≠ P → ∃ s ∈ S, s ∈ T ∧ ∀ u ∈ T, u ∈ S → u = s := fun T hT n => by
    obtain ⟨p, q, r, pq, pr, qr, e⟩ := Finset.card_eq_three.1 (LooseFull.base_card hT)
    have hp : p ∈ T := by rw [e]; simp
    have hq : q ∈ T := by rw [e]; simp
    have hr : r ∈ T := by rw [e]; simp
    have uq : ∀ s ∈ S, s ∈ T → ∃ s ∈ S, s ∈ T ∧ ∀ u ∈ T, u ∈ S → u = s := fun s hs sT => ⟨s, hs, sT, fun u hu uS => by by_contra k; exact fail.indep u uS s hs (b1 hT hu sT k)⟩
    rcases fail.met p q r ⟨b1 hT hp hq pq, b1 hT hp hr pr, b1 hT hq hr qr⟩ with k | k | k | k
    · exact uq p k hp
    · exact uq q k hq
    · exact uq r k hr
    · refine absurd (Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [cP, LooseFull.base_card hT])) n.symm
      obtain ⟨i, rfl⟩ := (mP z).1 hz
      rcases k i with k | k | k <;> rw [k] <;> assumption
  have leaves : ∀ T ∈ bases G, T ≠ P → (T \ S').card = 2 := fun T hT n => by
    obtain ⟨s, hs, sT, uq⟩ := met T hT n
    have : T \ S' = T.erase s := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, hS]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun k => h2 (k ▸ hs), h1⟩, fun ⟨h1, h2⟩ => ⟨h2, fun k => h1 (uq z h2 k)⟩⟩
    rw [this, Finset.card_erase_of_mem sT, LooseFull.base_card hT]
  -- a free leaf is in no other met base
  have free : ∀ T ∈ bases G, T ≠ P → ∃ l ∈ T, l ∉ S ∧ (∀ i, F i ≠ l) ∧ ∀ T' ∈ bases G, T' ≠ P → l ∈ T' → T' = T := fun T hT n => by
    obtain ⟨s, hs, sT, uq⟩ := met T hT n
    obtain ⟨y, z, yz, e⟩ := Finset.card_eq_two.1 (leaves T hT n)
    have hy : y ∈ T ∧ y ∉ S := by have : y ∈ T \ S' := by rw [e]; simp
                                  rwa [Finset.mem_sdiff, hS] at this
    have hz : z ∈ T ∧ z ∉ S := by have : z ∈ T \ S' := by rw [e]; simp
                                  rwa [Finset.mem_sdiff, hS] at this
    have sy : G.Adj s y := b1 hT sT hy.1 fun k => hy.2 (k ▸ hs)
    have sz : G.Adj s z := b1 hT sT hz.1 fun k => hz.2 (k ▸ hs)
    have al : ∀ w ∈ T, w = s ∨ w = y ∨ w = z := fun w hw => by
      by_cases k : w ∈ S
      · exact Or.inl (uq w hw k)
      · right; have : w ∈ T \ S' := Finset.mem_sdiff.2 ⟨hw, fun h => k ((hS w).1 h)⟩
        rw [e] at this; simpa using this
    -- a leaf without another neighbour in `S`
    have fin : ∀ l ∈ T, l ∉ S → G.Adj s l → (∀ d ∈ S, G.Adj l d → d = s) → ∃ l ∈ T, l ∉ S ∧ (∀ i, F i ≠ l) ∧ ∀ T' ∈ bases G, T' ≠ P → l ∈ T' → T' = T := fun l hl lS sl h => by
      refine ⟨l, hl, lS, fun i k => ?_, fun T' hT' n' hl' => ?_⟩
      · obtain ⟨u, hu, v, hv, uv, h1, h2⟩ := two i
        exact uv ((h u hu (k ▸ h1)).trans (h v hv (k ▸ h2)).symm)
      · obtain ⟨s', hs', sT', -⟩ := met T' hT' n'
        have e' : s' = s := h s' hs' (b1 hT' hl' sT' fun k => lS (k ▸ hs'))
        subst e'
        refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by rw [LooseFull.base_card hT, LooseFull.base_card hT'])
        by_cases ws : w = s'
        · rw [ws]; exact sT
        by_cases wl : w = l
        · rw [wl]; exact hl
        -- the third ray of both bases
        obtain ⟨q, hq, qs, ql⟩ : ∃ q ∈ T, q ≠ s' ∧ q ≠ l := by
          rcases al l hl with k | k | k
          · exact absurd (k ▸ hs) lS
          · exact ⟨z, hz.1, fun h => hz.2 (h ▸ hs), fun h => yz (k.symm.trans h.symm)⟩
          · exact ⟨y, hy.1, fun h => hy.2 (h ▸ hs), fun h => yz (h.trans k)⟩
        have := common sq sl.ne (b1 hT' sT' hw (Ne.symm ws)) (b1 hT' hl' hw (Ne.symm wl)) (b1 hT sT hq (Ne.symm qs)) (b1 hT hl hq (Ne.symm ql))
        rw [this]; exact hq
    by_cases k : ∀ d ∈ S, G.Adj y d → d = s
    · exact fin y hy.1 hy.2 sy k
    · push Not at k
      obtain ⟨d, hd, yd, ds⟩ := k
      refine fin z hz.1 hz.2 sz fun e he ze => ?_
      by_contra es
      exact ND s hs y z ⟨sy, sz, b1 hT hy.1 hz.1 yz⟩ d hd e he ds es yd ze
  haveI : Nonempty V := ⟨F 0⟩
  choose! φ f1 f2 f3 f4 using free
  have cP' : ∀ T ∈ C, T ≠ P := fun T hT k => cF T hT 0 (k ▸ (mP _).2 ⟨0, rfl⟩)
  let R : Finset (Finset V) := ((bases G).erase P) \ C
  have mR : ∀ T, T ∈ R ↔ T ∈ bases G ∧ T ≠ P ∧ T ∉ C := fun T => by simp only [R, Finset.mem_sdiff, Finset.mem_erase]; tauto
  have cR : R.card + C.card + 1 = (bases G).card := by
    have h1 : C ⊆ (bases G).erase P := fun T hT => Finset.mem_erase.2 ⟨cP' T hT, hC T hT⟩
    have h2 := Finset.card_sdiff_add_card_eq_card h1
    have h3 := Finset.card_erase_add_one Pb
    simp only [R]; omega
  let Z : Finset V := C.biUnion fun T => T \ S'
  have cZ : Z.card = C.card * 2 := by
    simp only [Z]
    rw [Finset.card_biUnion (fun T hT T' hT' n => Finset.disjoint_left.2 fun l h h' => ?_), Finset.sum_const_nat fun T hT => leaves T (hC T hT) (cP' T hT)]
    rw [Finset.mem_sdiff, hS] at h h'
    exact h.2 (sep T hT T' hT' n l h.1 h'.1)
  let Y : Finset V := R.image φ
  have cY : Y.card = R.card := Finset.card_image_of_injOn fun T hT T' hT' k => by
    have h := (mR T).1 hT; have h' := (mR T').1 hT'
    exact (f4 T' h'.1 h'.2.1 T h.1 h.2.1 (by rw [← show φ T = φ T' from k]; exact f1 T h.1 h.2.1))
  have d1 : Disjoint Z Y := Finset.disjoint_left.2 fun l h h' => by
    obtain ⟨T, hT, hl⟩ := Finset.mem_biUnion.1 h
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 h'
    have g := (mR T').1 hT'
    have := f4 T' g.1 g.2.1 T (hC T hT) (cP' T hT) (Finset.mem_sdiff.1 hl).1
    exact g.2.2 (this ▸ hT)
  have d2 : Disjoint P S' := Finset.disjoint_left.2 fun l h h' => by
    obtain ⟨i, rfl⟩ := (mP l).1 h; exact fail.out i ((hS _).1 h')
  have d3 : Disjoint (P ∪ S') (Z ∪ Y) := Finset.disjoint_left.2 fun l h h' => by
    have out : l ∉ S ∧ ∀ i, F i ≠ l := by
      rcases Finset.mem_union.1 h' with h' | h'
      · obtain ⟨T, hT, hl⟩ := Finset.mem_biUnion.1 h'
        rw [Finset.mem_sdiff, hS] at hl
        exact ⟨hl.2, fun i k => cF T hT i (k ▸ hl.1)⟩
      · obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 h'
        have g := (mR T').1 hT'
        exact ⟨f2 T' g.1 g.2.1, f3 T' g.1 g.2.1⟩
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨i, hi⟩ := (mP l).1 h; exact out.2 i hi
    · exact out.1 ((hS l).1 h)
  have tot := Finset.card_le_univ ((P ∪ S') ∪ (Z ∪ Y))
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, cP, cZ, cY] at tot
  omega

/-- The bases: `F`, the sides of the chains and one for each interior. -/
theorem many [Fintype V] {G : SimpleGraph V} (fail : IsOneFailure G S F) {I : Finset V} (hI : ∀ t ∈ I, t ∈ S) (used : ∀ v, ∃ p q, Base G v p q) {C : Finset (Finset V)} (hC : ∀ T ∈ C, T ∈ bases G)
    (cF : ∀ T ∈ C, ∀ i, F i ∉ T) (nI : ∀ T ∈ C, ∀ t ∈ I, t ∉ T) : 1 + C.card + I.card ≤ (bases G).card := by
  let P : Finset V := Finset.univ.image F
  have inj : Function.Injective F := fun i j h => by by_contra k; exact (fail.base i j k).ne h
  have mP : ∀ z, z ∈ P ↔ ∃ i, F i = z := fun z => by simp [P]
  have Pb : P ∈ bases G := by
    refine SimpleGraph.mem_cliqueFinset_iff.2 ⟨fun u hu v hv n => ?_, by simp only [P]; rw [Finset.card_image_of_injective _ inj]; rfl⟩
    obtain ⟨i, rfl⟩ := (mP u).1 hu; obtain ⟨j, rfl⟩ := (mP v).1 hv
    exact fail.base i j fun k => n (k ▸ rfl)
  have ex : ∀ v, ∃ T ∈ bases G, v ∈ T := fun v => by
    obtain ⟨p, q, hb⟩ := used v
    exact ⟨{v, p, q}, SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_iff.2 ⟨v, p, q, hb.1, hb.2.1, hb.2.2, rfl⟩), by simp⟩
  choose β b1 b2 using ex
  have cI : (I.image β).card = I.card := Finset.card_image_of_injOn fun t ht t' ht' k => by
    by_contra n
    exact fail.indep t (hI t ht) t' (hI t' ht') (LooseFull.base_adj (b1 t) (b2 t) (by rw [show β t = β t' from k]; exact b2 t') n)
  have d1 : Disjoint C (I.image β) := Finset.disjoint_left.2 fun T h h' => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h'; exact nI _ h t ht (b2 t)
  have d2 : P ∉ C ∪ I.image β := fun h => by
    rcases Finset.mem_union.1 h with h | h
    · exact cF P h 0 ((mP _).2 ⟨0, rfl⟩)
    · obtain ⟨t, ht, k⟩ := Finset.mem_image.1 h
      obtain ⟨i, hi⟩ := (mP t).1 (k ▸ b2 t)
      exact fail.out i (hi ▸ hI t ht)
  have := Finset.card_le_card (show insert P (C ∪ I.image β) ⊆ bases G from fun T hT => by
    rcases Finset.mem_insert.1 hT with rfl | h
    · exact Pb
    · rcases Finset.mem_union.1 h with h | h
      · exact hC T h
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h; exact b1 t)
  rw [Finset.card_insert_of_notMem d2, Finset.card_union_of_disjoint d1, cI] at this
  omega

end ThreeChains
