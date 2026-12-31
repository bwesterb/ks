import ForcedCosts.Tree

/-! # 056bl section 3 and the last part of 056bk section 4: arrows between loose bases

First for any list `F` without a colouring; then for all bases of a finite set of rays. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows Classical
open ClosedNeighbourhood (OneDegree degIn mem_basesIn basesIn)

namespace ForcedCosts

/-! ### Any directed graph -/

section graph
variable {β : Type*} {r : β → β → Prop}

theorem component_eq {A : β} {K : Set β} (hA : A ∈ K) (hK : ∀ B C, r B C → (B ∈ K ↔ C ∈ K)) (hc : ∀ B ∈ K, Relation.EqvGen r A B) : component r A = K := by
  ext B
  refine ⟨fun h => ?_, hc B⟩
  have key : ∀ {B C}, Relation.EqvGen r B C → (B ∈ K ↔ C ∈ K) := by
    intro B C h
    induction h with
    | rel _ _ h => exact hK _ _ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  exact (key h).1 hA

/-- **Components.**  No loops, at most one arrow into each point, and no path `A → B → C` with `A ≠ C`: every component is an isolated point, a mutual
pair, or a star directed outwards. -/
theorem component_star (irr : ∀ A, ¬r A A) (into : ∀ A B C, r A C → r B C → A = B) (path : ∀ A B C, r A B → r B C → A = C) (A : β) :
    IsStar r (component r A) := by
  by_cases h0 : ∃ P Q, r P Q ∧ (A = P ∨ A = Q)
  · obtain ⟨P, Q, hPQ, hA⟩ := h0
    have hne : P ≠ Q := by rintro rfl; exact irr _ hPQ
    by_cases hQP : r Q P
    · right; left
      refine ⟨P, Q, hne, component_eq (by simpa using hA) (fun B C hBC => ?_) (fun B hB => ?_), hPQ, hQP, irr P, irr Q⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr (path _ _ _ hQP hBC).symm
          · exact Or.inl (path _ _ _ hPQ hBC).symm
        · rintro (rfl | rfl)
          · exact Or.inr (into _ _ _ hBC hQP)
          · exact Or.inl (into _ _ _ hBC hPQ)
      · rcases hB with rfl | rfl <;> rcases hA with rfl | rfl
        exacts [.refl _, .rel _ _ hQP, .rel _ _ hPQ, .refl _]
    · right; right
      have noin : ∀ R, ¬r R P := fun R h => by obtain rfl := path _ _ _ h hPQ; exact hQP h
      have noout : ∀ B, r P B → ∀ C, ¬r B C := fun B hB C h => by obtain rfl := path _ _ _ hB h; exact noin _ h
      have hK : component r A = insert P {B | r P B} := by
        refine component_eq ?_ (fun B C hBC => ?_) fun B hB => ?_
        · rcases hA with rfl | rfl
          exacts [Or.inl rfl, Or.inr hPQ]
        · constructor
          · rintro (rfl | h)
            exacts [Or.inr hBC, (noout _ h _ hBC).elim]
          · rintro (rfl | h)
            exacts [(noin _ hBC).elim, Or.inl (into _ _ _ hBC h)]
        · have h1 : Relation.EqvGen r A P := by
            rcases hA with rfl | rfl
            exacts [.refl _, .symm _ _ (.rel _ _ hPQ)]
          rcases hB with rfl | h
          exacts [h1, h1.trans _ _ _ (.rel _ _ h)]
      refine ⟨P, hK, ⟨Q, hPQ⟩, ?_⟩
      rw [hK]
      rintro B (rfl | hB) C - h
      exacts [⟨rfl, by rintro rfl; exact irr _ h⟩, (noout _ hB _ h).elim]
  · push Not at h0
    left
    exact ⟨A, component_eq rfl (fun B C hBC => ⟨fun h => ((h0 B C hBC).1 h.symm).elim, fun h => ((h0 B C hBC).2 h.symm).elim⟩)
      (by rintro B rfl; exact .refl _), irr A⟩

end graph

section list
variable {V : Type} {x : V → E} {F D : Finset (Finset V)} {A B C t : Finset V} {a b c p q u v w y z : V}

theorem LooseBase.slot (h : LooseBase F A) (ha : a ∈ A) : PrivateSlot F A a := ⟨ha, h.2 a ha⟩

theorem LooseBase.disjoint (h : LooseBase F A) (hB : B ∈ F) (hne : B ≠ A) : Disjoint A B :=
  Finset.disjoint_left.2 fun a h1 h2 => hne (h.2 a h1 B hB h2)

/-- **A base with an arrow into a private slot of `B` is disjoint from `B`.** -/
theorem arrow_disjoint (h : Listed x F) (s : Source x F A a v) (hv : PrivateSlot F B v) (hB : B ∈ F) : Disjoint A B := by
  have hAB : A ≠ B := fun e => s.out (e ▸ hv.1)
  rw [Finset.disjoint_left]
  intro w h1 h2
  have n1 : a ≠ w := fun e => hAB.symm (s.only B hB (e ▸ h2))
  have n2 : v ≠ w := fun e => s.out (e ▸ h1)
  exact hAB.symm (s.only B hB (in_base h hB hv.1 h2 n2 s.adj.symm (mates_adj h s.base s.mem h1 n1).symm))

/-- Two arrows from one base into one other base are equal. -/
theorem arrows_one (h : Listed x F) (s : Source x F A a v) (s' : Source x F A b w) (hB : B ∈ F) (hv : v ∈ B) (hw : w ∈ B) : a = b := by
  by_contra hab
  by_cases e : v = w
  · subst e; exact s.out (in_base h s.base s.mem s'.mem hab s.adj s'.adj)
  · exact SevenApart.noSquare h.rays a v w b (fun k => s'.out (k ▸ s.mem)) (fun k => s.out (k ▸ s'.mem)) s.adj (mates_adj h hB hv hw e) s'.adj.symm
      (mates_adj h s.base s'.mem s.mem (Ne.symm hab))

/-- **Two bases `A`, `C` with arrows to different private slots `v`, `w` of `B`** (any number of bases).  Without `A`, `C` the other bases never have
`v`, `w` both 0; so the third ray `z` of `B` is 0 in all their colourings, lies in at most `T - 11` of them, and without `B` it still cannot be 1. -/
theorem two_into (h : Listed x F) (s : Source x F A a v) (s' : Source x F C c w) (hAC : A ≠ C) (hv : PrivateSlot F B v) (hw : PrivateSlot F B w)
    (hvw : v ≠ w) (hB : B ∈ F) (hz : z ∈ B) (hzv : z ≠ v) (hzw : z ≠ w) :
    (∀ d, Colours (orthGraph x) (F \ {A, C}) d → v ∈ d ∨ w ∈ d) ∧ Never x (F \ {A, C}) z ∧ mult F z + 11 ≤ F.card ∧ Never x (F \ {A, B, C}) z := by
  have hAB : A ≠ B := fun e => s.out (e ▸ hv.1)
  have hCB : C ≠ B := fun e => s'.out (e ▸ hw.1)
  have d1 := arrow_disjoint h s hv hB
  have d2 := arrow_disjoint h s' hw hB
  have hd : Discharged (orthGraph x) F ({v, w} : Set V) (insert C (insert A ∅)) := by
    refine (Discharged.nil.cons s.base s.mem s.only ?_ fun q k => ?_).cons s'.base s'.mem s'.only ?_ fun q k => ?_
    · rintro (k | k)
      exacts [Finset.disjoint_left.1 d1 (k ▸ s.mem) hv.1, Finset.disjoint_left.1 d1 (k ▸ s.mem) hw.1]
    · rcases s.near q k with m | rfl
      exacts [Or.inl m, Or.inr (Or.inl (by simp))]
    · rintro (k | k)
      exacts [Finset.disjoint_left.1 d2 (k ▸ s'.mem) hv.1, Finset.disjoint_left.1 d2 (k ▸ s'.mem) hw.1]
    · rcases s'.near q k with m | rfl
      exacts [Or.inl m, Or.inr (Or.inl (by simp))]
  have e : insert C (insert A ∅) = ({A, C} : Finset (Finset V)) := by rw [insert_empty_eq, Finset.pair_comm]
  rw [e] at hd
  have k1 : ∀ d, Colours (orthGraph x) (F \ {A, C}) d → v ∈ d ∨ w ∈ d := fun d hc => by
    obtain ⟨y, rfl | rfl, k⟩ := hd.one_of h.none hc
    exacts [Or.inl k, Or.inr k]
  have zv := mates_adj h hB hz hv.1 hzv
  have zw := mates_adj h hB hz hw.1 hzw
  have k2 : Never x (F \ {A, C}) z := fun d hc hzd => (k1 d hc).elim (fun k => hc.indep z hzd v k zv) fun k => hc.indep z hzd w k zw
  refine ⟨k1, k2, ?_, fun d hc hzd => k2 d ⟨hc.indep, fun t ht => ?_⟩ hzd⟩
  · have k3 := never_rest h hd.sub k2
    rw [Finset.card_pair hAC, mult_rest] at k3
    · omega
    · intro X hX k
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      exacts [Finset.disjoint_left.1 d1 k hz, Finset.disjoint_left.1 d2 k hz]
  · by_cases k : t = B
    · exact ⟨z, k ▸ hz, hzd⟩
    · refine hc.meets t ?_
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht ⊢
      exact ⟨ht.1, ht.2.1, k, ht.2.2⟩

end list

/-! ### All bases of a finite set of rays -/

variable {V : Type} [Fintype V] {x : V → E} {D P : Finset (Finset V)} {A B C : Finset V} {a b c u v w y z : V} {S : Set V}

/-- **Two loose bases are never both in one predecessor set**, twelve bases, at most 29 rays.  (Only: no colouring; not ray-critical.) -/
theorem no_two_loose (h10 : TenRays) (h : IsKS x) (hT : (bases x).card = 12)
    (hn : Fintype.card V ≤ 29) (hA : LooseBase (bases x) A) (hB : LooseBase (bases x) B) (hAB : A ≠ B) (m1 : A ∈ pred x (bases x) {y})
    (m2 : B ∈ pred x (bases x) {y}) : False := by
  have hL := listed_of h
  have c2 : 2 ≤ (pred x (bases x) {y}).card := by
    rw [← Finset.card_pair hAB]; exact Finset.card_le_card (by simp [Finset.insert_subset_iff, m1, m2])
  have c3 := pred_card hL y
  have k := pred_24 h10 h (y := y) (by omega)
  have k2 := lost (x := x) (P := pred x (bases x) {y}) (A ∪ B) (by
    rintro z hz ⟨t, ht, k⟩
    rw [Finset.mem_sdiff] at ht
    rcases Finset.mem_union.1 hz with hz | hz
    · exact ht.2 (hA.2 z hz t ht.1 k ▸ m1)
    · exact ht.2 (hB.2 z hz t ht.1 k ▸ m2))
  rw [Finset.card_union_of_disjoint (hA.disjoint hB.1 hAB.symm), (hL.base A hA.1).card_eq, (hL.base B hB.1).card_eq] at k2
  omega

/-- **056bl section 3, twelve bases**: arrows from two different bases `A`, `C` to different private slots of `B`.  Then `B` is loose, it is disjoint from
`A` and `C`, and the nine other bases have at least 21 rays. -/
theorem two_into_twelve (h0 : ZeroBases 21 10) (h : IsKS x) (hT : (bases x).card = 12) (s : Source x (bases x) A a v) (s' : Source x (bases x) C c w)
    (hAC : A ≠ C) (hv : PrivateSlot (bases x) B v) (hw : PrivateSlot (bases x) B w) (hvw : v ≠ w) (hB : B ∈ bases x) :
    LooseBase (bases x) B ∧ Disjoint A B ∧ Disjoint C B ∧ 21 ≤ (cover (bases x \ {A, B, C})).ncard := by
  have hL := listed_of h
  have hAB : A ≠ B := fun e => s.out (e ▸ hv.1)
  have hCB : C ≠ B := fun e => s'.out (e ▸ hw.1)
  obtain ⟨p, q, hp, hq, hpq, hm⟩ := triple_at (hL.base B hB) hv.1
  obtain ⟨z, hz, zv, zw, hB3⟩ : ∃ z ∈ B, z ≠ v ∧ z ≠ w ∧ ∀ r ∈ B, r = v ∨ r = w ∨ r = z := by
    rcases (hm w).1 hw.1 with rfl | rfl | rfl
    · exact absurd rfl hvw
    · exact ⟨q, (hm q).2 (by simp), hq.symm, hpq.symm, fun r => (hm r).1⟩
    · exact ⟨p, (hm p).2 (by simp), hp.symm, hpq, fun r hr => by rcases (hm r).1 hr with k | k | k <;> simp [k]⟩
  obtain ⟨-, -, k1, k2⟩ := two_into hL s s' hAC hv hw hvw hB hz zv zw
  have oz : ∀ t ∈ bases x, z ∈ t → t = B := fun t ht k => only_of_le (by omega) hB hz ht k
  refine ⟨⟨hB, fun r hr => ?_⟩, arrow_disjoint hL s hv hB, arrow_disjoint hL s' hw hB, ?_⟩
  · rcases hB3 r hr with rfl | rfl | rfl
    exacts [hv.2, hw.2, oz]
  · by_contra hlt
    -- the rays of the nine bases and `z`, on their own
    set G := bases x \ {A, B, C} with hG
    have hzG : z ∉ cover G := by
      rintro ⟨t, ht, k⟩
      rw [hG, Finset.mem_sdiff] at ht
      exact ht.2 (by simp [oz t ht.1 k])
    have hc : G.card = 9 := by
      have := card_rest (P := {A, B, C}) (F := bases x) (by simp [Finset.insert_subset_iff, s.base, s'.base, hB])
      rw [Finset.card_eq_three.2 ⟨A, B, C, hAB, hAC, hCB.symm, rfl⟩] at this
      have e : G.card = (bases x \ {A, B, C}).card := by rw [hG]
      omega
    let R : Set V := insert z (cover G)
    let y : R → E := fun r => x r
    have hr : Cutting.IsRays y := ⟨fun _ => hL.rays.ne_zero _, fun _ _ h => hL.rays.not_parallel _ _ fun e => h (Subtype.ext e)⟩
    let G' : Finset (Finset R) := G.image fun t => Finset.univ.filter fun r => r.1 ∈ t
    have lift' : ∀ t ∈ G, (Finset.univ.filter fun r : R => r.1 ∈ t).map ⟨Subtype.val, Subtype.val_injective⟩ = t := fun t ht => by
      ext w
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      exact ⟨by rintro ⟨a, h, rfl⟩; exact h, fun h => ⟨⟨w, Or.inr ⟨t, ht, h⟩⟩, h, rfl⟩⟩
    have := h0 R y ⟨z, Or.inl rfl⟩ G' hr (by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hzG cover_finite]; omega) (fun t' ht' => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
        have hb := hL.base t (Finset.mem_sdiff.1 ht).1
        refine ⟨⟨fun p hp q hq hpq => ?_, ?_⟩, fun k => hzG ⟨t, ht, by simpa using k⟩⟩
        · have k := hb.isClique (by simpa using hp) (by simpa using hq) fun e => hpq (Subtype.ext e)
          exact ⟨hpq, k.2⟩
        · rw [← hb.card_eq, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, lift' t ht]) fun d hd hzd => by
        refine k2 (Subtype.val '' d) ⟨?_, fun t ht => ?_⟩ ⟨_, hzd, rfl⟩
        · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ k
          exact hd.indep p hp q hq ⟨fun e => k.1 (congrArg Subtype.val e), k.2⟩
        · obtain ⟨r, hr, k⟩ := hd.meets _ (Finset.mem_image_of_mem _ ht)
          exact ⟨r, by simpa using hr, r, k, rfl⟩
    have hle : G'.card ≤ G.card := Finset.card_image_le
    omega

/-- **With at most 29 rays the two source bases are not both loose.** -/
theorem not_both_loose (h0 : ZeroBases 21 10) (h : IsKS x) (hT : (bases x).card = 12) (hn : Fintype.card V ≤ 29) (s : Source x (bases x) A a v)
    (s' : Source x (bases x) C c w) (hAC : A ≠ C) (hv : PrivateSlot (bases x) B v) (hw : PrivateSlot (bases x) B w) (hvw : v ≠ w) (hB : B ∈ bases x)
    (hA : LooseBase (bases x) A) (hC : LooseBase (bases x) C) : False := by
  have hL := listed_of h
  obtain ⟨hBl, d1, d2, k⟩ := two_into_twelve h0 h hT s s' hAC hv hw hvw hB
  have k2 := lost (x := x) (P := {A, B, C}) (A ∪ B ∪ C) (by
    rintro z hz ⟨t, ht, k⟩
    rw [Finset.mem_sdiff] at ht
    refine ht.2 ?_
    simp only [Finset.mem_union] at hz
    rcases hz with (hz | hz) | hz
    · rw [hA.2 z hz t ht.1 k]; simp
    · rw [hBl.2 z hz t ht.1 k]; simp
    · rw [hC.2 z hz t ht.1 k]; simp)
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint d1, (hL.base A hA.1).card_eq, (hL.base B hB).card_eq, (hL.base C hC.1).card_eq] at k2
  · omega
  · exact Finset.disjoint_union_left.2 ⟨hA.disjoint hC.1 (Ne.symm hAC), d2.symm⟩

/-- **All arrows from loose bases to private slots hit different bases**, twelve bases, at most 29 rays. -/
theorem targets_apart (h10 : TenRays) (h0 : ZeroBases 21 10) (h : IsKS x)
    (hT : (bases x).card = 12) (hn : Fintype.card V ≤ 29) (hA : LooseBase (bases x) A) (hC : LooseBase (bases x) C) (s : Source x (bases x) A a v)
    (s' : Source x (bases x) C c w) (hB : B ∈ bases x) (hv : PrivateSlot (bases x) B v) (hw : PrivateSlot (bases x) B w) : a = c := by
  have hL := listed_of h
  by_cases hAC : A = C
  · subst hAC; exact arrows_one hL s s' hB hv.1 hw.1
  exfalso
  by_cases hvw : v = w
  · subst hvw
    exact no_two_loose h10 h hT hn hA hC hAC (mem_pred.2 (.direct s rfl s.adj.1)) (mem_pred.2 (.direct s' rfl s'.adj.1))
  · exact not_both_loose h0 h hT hn s s' hAC hv hw hvw hB hA hC

theorem loose_irrefl : ¬LooseArrow x (bases x) A A := fun ⟨_, _, _, _, s, hv⟩ => s.out hv

/-- At most one arrow from a loose base enters a loose base. -/
theorem loose_into (h10 : TenRays) (h0 : ZeroBases 21 10) (h : IsKS x)
    (hT : (bases x).card = 12) (hn : Fintype.card V ≤ 29) : LooseArrow x (bases x) A C → LooseArrow x (bases x) B C → A = B := by
  rintro ⟨hA, hC, a, v, s, hv⟩ ⟨hB, -, b, w, s', hw⟩
  obtain rfl := targets_apart h10 h0 h hT hn hA hB s s' hC.1 (hC.slot hv) (hC.slot hw)
  exact s.base_unique s'

/-- No path of three different loose bases. -/
theorem loose_path (h10 : TenRays) (h : IsKS x)
    (hT : (bases x).card = 12) (hn : Fintype.card V ≤ 29) : LooseArrow x (bases x) A B → LooseArrow x (bases x) B C → A = C := by
  rintro ⟨hA, hB, a, v, s, hv⟩ ⟨-, hC, b, w, s', hw⟩
  by_contra hAC
  have hAB : A ≠ B := fun e => s.out (e ▸ hv)
  have m : Marked x (bases x) {w} B := .direct s' rfl s'.adj.1
  refine no_two_loose h10 h hT hn (y := w) hA hB hAB (mem_pred.2 (.step m s (hB.slot hv) ?_)) (mem_pred.2 m)
  rintro rfl
  exact hAC (hC.2 a hw A hA.1 s.mem)

/-- A loose base sends arrows to at most three others. -/
theorem star_size (h : IsKS x) (A : Finset V) : {B | LooseArrow x (bases x) A B}.ncard ≤ 3 := by
  by_cases hA : LooseBase (bases x) A
  swap
  · rw [Set.eq_empty_of_forall_notMem (s := {B | LooseArrow x (bases x) A B}) fun B hB => hA hB.1]; simp
  have hL := listed_of h
  obtain ⟨o, -⟩ : A.Nonempty := Finset.card_pos.1 (by rw [(hL.base A hA.1).card_eq]; norm_num)
  have : Nonempty V := ⟨o⟩
  choose! f g hf using fun B (hB : LooseArrow x (bases x) A B) => hB.2.2
  rw [← (hL.base A hA.1).card_eq, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn f (fun B hB => (hf B hB).1.mem) (fun B hB C hC e => ?_) (Finset.finite_toSet _)
  have k : g B = g C := (hf B hB).1.target_unique (e ▸ (hf C hC).1)
  exact hC.2.1.2 _ (hf C hC).2 B hB.2.1.1 (k ▸ (hf B hB).2)

/-- **056bj, introduction**: three bases that mark two targets, at twelve bases, lose at most `n - 22` rays. -/
theorem three_lost (hj : NineBases) (h : IsKS x) (hT : (bases x).card = 12) (h3 : (pred x (bases x) {y, z}).card = 3) {Z : Finset V}
    (hZ : ∀ r ∈ Z, r ∉ cover (bases x \ pred x (bases x) {y, z})) : 22 + Z.card ≤ Fintype.card V := by
  have := pair_22 hj h (y := y) (z := z) (by omega)
  have := lost (x := x) Z hZ
  omega

end ForcedCosts
