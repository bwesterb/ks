import ThreeExtraEnds.Avoid

/-!
# Minimal lists with `S` not empty

`Tight`: what minimality gives (math-model 041f, section 3, "a tight set", in a stronger form): `S` itself has only one part more than
members among its neighbours, `h` and `g` touch two different ones of these parts, `Dh` and `Dg`, and are the only edges from `S` to them
unless they lie inside.
`Tight.expose`: `S` is matched to all its parts but one, `D₀`; the parts without an edge to `S` and `D₀` are finished by 1s.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)}

/-- **The tight case.**  `Dh`, `Dg`: the parts touched by `h`, `g`. -/
structure Tight (G : SimpleGraph V) (T : Finset (Finset V)) (h g p q : V) (S : Finset (Finset V)) (P : Finset (Finset (Finset V)))
    (C : Finset (Finset V)) (Dh Dg : Finset (Finset V)) : Prop where
  min : Min G T h g p q
  strict : Strict (baseGraph V) T S P C
  mh : Dh ∈ nbh (baseGraph V) P S
  mg : Dg ∈ nbh (baseGraph V) P S
  ne : Dh ≠ Dg
  th : Touch S h Dh
  tg : Touch S g Dg
  card : (nbh (baseGraph V) P S).card = S.card + 1
  only_h : ¬Inside h Dh → ∀ A ∈ Dh, ∀ B ∈ S, ∀ v ∈ A, v ∈ B → v = h
  only_g : ¬Inside g Dg → ∀ A ∈ Dg, ∀ B ∈ S, ∀ v ∈ A, v ∈ B → v = g

theorem inside_touch {v : V} {D : Finset (Finset V)} (hi : Inside v D) : Touch S v D := by
  obtain ⟨A, hA, B, hB, n, a, b⟩ := hi
  exact ⟨A, hA, B, n, a, b, Or.inl hB⟩

theorem part_mem (hs : Strict (baseGraph V) T S P C) {D : Finset (Finset V)} (hD : D ∈ P) {A : Finset V} (hA : A ∈ D) : A ∈ T ∧ A ∉ S :=
  Finset.mem_sdiff.1 ((hs.parts.part D hD).1 hA)

theorem not_ok {c : Set V} {v : V} (hv : ¬Ok h g p q c v) : v = h ∨ v = g := by
  unfold Ok at hv; tauto

/-- **Minimality makes `S` tight.** -/
theorem Min.tight (E : Min G T h g p q) (hs : Strict (baseGraph V) T S P C) (hne : S.Nonempty) : ∃ Dh Dg, Tight G T h g p q S P C Dh Dg := by
  -- a colouring outside a nonempty part of `S`
  have key : ∀ Y ⊆ S, Y.Nonempty → ∃ c : Set V, Ind G c ∧ ∀ A ∈ T, A ∉ Y → ∃ v ∈ A, v ∈ c := fun Y hY ⟨A, hA⟩ => by
    obtain ⟨c, hc, hm⟩ := E.least (T.filter fun B => B ∉ Y) (Finset.filter_ssubset.2 ⟨A, hs.parts.sub (hY hA), fun h => h hA⟩)
    exact ⟨c, hc, fun B hB hBY => hm B (Finset.mem_filter.2 ⟨hB, hBY⟩)⟩
  obtain ⟨c, hc, hm⟩ := key S subset_rfl hne
  obtain ⟨hpc, hqc, X, hX, hXn, hXc, Dh, hDh, Dg, hDg, n, th, tg, l1, l2⟩ := E.lost E.bad hs hc hm
  have eX : X = S := by
    by_contra hXS
    have hY : (S \ X).Nonempty := Finset.sdiff_nonempty.2 fun h => hXS (hX.antisymm h)
    obtain ⟨c₁, hc1, hm1⟩ := key (S \ X) Finset.sdiff_subset hY
    set P₁ := P.filter fun D => D ∉ nbh (baseGraph V) P X with hP1
    have no : ∀ D ∈ P₁, ¬Touch S h D ∧ ¬Touch S g D := fun D hD => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hD
      exact ⟨fun t => h2 (E.touch_unique hs h1 (mem_nbh.1 hDh).1 t th ▸ hDh), fun t => h2 (E.touch_unique hs h1 (mem_nbh.1 hDg).1 t tg ▸ hDg)⟩
    have hp1 : Parts (baseGraph V) T (S \ X) P₁ := ⟨Finset.sdiff_subset.trans hs.parts.sub, fun D hD => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hD
        exact ⟨fun A hA => Finset.mem_sdiff.2 ⟨(part_mem hs h1 hA).1, fun h => (part_mem hs h1 hA).2 (Finset.mem_sdiff.1 h).1⟩, (hs.parts.part D h1).2⟩,
      fun D hD D' hD' => hs.parts.disj D (Finset.mem_filter.1 hD).1 D' (Finset.mem_filter.1 hD').1, fun D hD a ha b hb hab => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hD
        obtain ⟨hbT, hb⟩ := Finset.mem_sdiff.1 hb
        by_cases hbS : b ∈ S
        · have hbX : b ∈ X := by by_contra h; exact hb (Finset.mem_sdiff.2 ⟨hbS, h⟩)
          exact (h2 (mem_nbh.2 ⟨h1, b, hbX, a, ha, hab.symm⟩)).elim
        · exact hs.parts.closed D h1 a ha b (Finset.mem_sdiff.2 ⟨hbT, hbS⟩) hab⟩
    refine E.bad (E.cover hp1 hc1 hm1 (fun D hD A hA => matchable_use (hs.critical D (Finset.mem_filter.1 hD).1 A hA) fun v hv hi => ?_) fun Z hZ => ?_)
    · have hi' : Inside v D := by
        obtain ⟨B, hB, B', hB', r⟩ := hi; exact ⟨B, Finset.mem_of_mem_erase hB, B', Finset.mem_of_mem_erase hB', r⟩
      rcases not_ok hv with rfl | rfl
      · exact (no D hD).1 (inside_touch hi')
      · exact (no D hD).2 (inside_touch hi')
    · rcases Z.eq_empty_or_nonempty with rfl | hZn
      · simp
      have hd : Disjoint X Z := Finset.disjoint_left.2 fun a h1 h2 => (Finset.mem_sdiff.1 (hZ h2)).2 h1
      have h1 := hs.strict (X ∪ Z) (Finset.union_subset hX (hZ.trans Finset.sdiff_subset)) (hXn.mono Finset.subset_union_left)
      rw [Finset.card_union_of_disjoint hd] at h1
      have h2 : nbh (baseGraph V) P (X ∪ Z) ⊆ nbh (baseGraph V) P X ∪ nbh (Use (Ok h g p q c₁)) P₁ Z := fun D hD => by
        obtain ⟨hDP, s, hs1, a, ha, n', v, v1, v2⟩ := mem_nbh.1 hD
        by_cases hDX : D ∈ nbh (baseGraph V) P X
        · exact Finset.mem_union_left _ hDX
        have hDP1 : D ∈ P₁ := Finset.mem_filter.2 ⟨hDP, hDX⟩
        rcases Finset.mem_union.1 hs1 with hs1 | hs1
        · exact (hDX (mem_nbh.2 ⟨hDP, s, hs1, a, ha, n', v, v1, v2⟩)).elim
        refine Finset.mem_union_right _ (mem_nbh.2 ⟨hDP1, s, hs1, a, ha, n', v, by_contra fun hv => ?_, v1, v2⟩)
        have t : Touch S v D := ⟨a, ha, s, n'.symm, v2, v1, Or.inr (Finset.mem_sdiff.1 (hZ hs1)).1⟩
        rcases not_ok hv with rfl | rfl
        · exact (no D hDP1).1 t
        · exact (no D hDP1).2 t
      have := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
      omega
  subst eX
  -- the only edges
  have one : ∀ v w : V, ∀ D ∈ nbh (baseGraph V) P X, ¬Inside v D → ¬Inside w D → ¬Touch X w D →
      (∀ u, ¬Ok h g p q c u → u = v ∨ u = w) → (∃ A ∈ D, ∃ B ∈ X, ∃ u ∈ A, u ∈ B ∧ u ≠ v) →
      D ∈ nbh (Use (Ok h g p q c)) (P.filter fun D => FactorCritical (Use (Ok h g p q c)) D) X :=
    fun v w D hD i1 i2 i3 hu ⟨A, hA, B, hB, u, u1, u2, u3⟩ => by
      have hDP := (mem_nbh.1 hD).1
      refine mem_nbh.2 ⟨Finset.mem_filter.2 ⟨hDP, fun A hA => matchable_use (hs.critical D hDP A hA) fun u hu' hi => ?_⟩, B, hB, A, hA,
        fun e => (part_mem hs hDP hA).2 (e ▸ hB), u, by_contra fun hu' => ?_, u2, u1⟩
      · have hi' : Inside u D := by
          obtain ⟨B, hB, B', hB', r⟩ := hi; exact ⟨B, Finset.mem_of_mem_erase hB, B', Finset.mem_of_mem_erase hB', r⟩
        rcases hu u hu' with rfl | rfl
        · exact i1 hi'
        · exact i2 hi'
      · rcases hu u hu' with rfl | rfl
        · exact u3 rfl
        · exact i3 ⟨A, hA, B, fun e => (part_mem hs hDP hA).2 (e ▸ hB), u1, u2, Or.inr hB⟩
  refine ⟨Dh, Dg, ⟨E, hs, hDh, hDg, n, th, tg, hXc, fun hi A hA B hB u u1 u2 => ?_, fun hi A hA B hB u u1 u2 => ?_⟩⟩
  · by_contra hu
    have t : ¬Touch X g Dh := fun t => n (E.touch_unique hs (mem_nbh.1 hDh).1 (mem_nbh.1 hDg).1 t tg)
    exact l1 (one h g Dh hDh hi (fun h' => t (inside_touch h')) t (fun u => not_ok) ⟨A, hA, B, hB, u, u1, u2, hu⟩)
  · by_contra hu
    have t : ¬Touch X h Dg := fun t => n.symm (E.touch_unique hs (mem_nbh.1 hDg).1 (mem_nbh.1 hDh).1 t th)
    exact l2 (one g h Dg hDg hi (fun h' => t (inside_touch h')) t (fun u hu => (not_ok hu).symm) ⟨A, hA, B, hB, u, u1, u2, hu⟩)

variable {Dh Dg : Finset (Finset V)}

namespace Tight
variable (Q : Tight G T h g p q S P C Dh Dg)
include Q

theorem swap : Tight G T g h q p S P C Dg Dh :=
  ⟨Q.min.swap, Q.strict, Q.mg, Q.mh, Q.ne.symm, Q.tg, Q.th, Q.card, Q.only_g, Q.only_h⟩

theorem two : Two G T h g p q := Q.min.toTwo

theorem memP {D : Finset (Finset V)} (hD : D ∈ nbh (baseGraph V) P S) : D ∈ P := (mem_nbh.1 hD).1

/-- The bases outside `S`. -/
theorem rest : Strict (baseGraph V) (T \ S) ∅ P C where
  parts := ⟨by simp, fun D hD => by rw [Finset.sdiff_empty]; exact Q.strict.parts.part D hD, Q.strict.parts.disj, fun D hD => by
    rw [Finset.sdiff_empty]; exact Q.strict.parts.closed D hD⟩
  subC := by rw [Finset.sdiff_empty]; exact Q.strict.subC
  disjC := Q.strict.disjC
  cover := fun A hA _ => Q.strict.cover A (Finset.mem_sdiff.1 hA).1 (Finset.mem_sdiff.1 hA).2
  critical := Q.strict.critical
  matched := Q.strict.matched
  strict := fun X hX hn => absurd (Finset.subset_empty.1 hX) hn.ne_empty

theorem twoR : Two G (T \ S) h g p q := Q.two.mono Finset.sdiff_subset

/-- Bases of a part share rays only with the part and with `S`. -/
theorem apart {D : Finset (Finset V)} (hD : D ∈ P) {A B : Finset V} (hA : A ∈ D) (hB : B ∈ T) (hBS : B ∉ S) {v : V} (h1 : v ∈ A) (h2 : v ∈ B) :
    B ∈ D := by
  by_cases e : A = B
  · exact e ▸ hA
  · exact Q.strict.parts.closed D hD A hA B (Finset.mem_sdiff.2 ⟨hB, hBS⟩) ⟨e, v, h1, h2⟩

/-- A part without an edge to `S` shares no ray with `S`. -/
theorem free {D : Finset (Finset V)} (hD : D ∈ P) (hn : D ∉ nbh (baseGraph V) P S) {A B : Finset V} (hA : A ∈ D) (hB : B ∈ S) {v : V}
    (h1 : v ∈ A) (h2 : v ∈ B) : False :=
  hn (mem_nbh.2 ⟨hD, B, hB, A, hA, fun e => (part_mem Q.strict hD hA).2 (e ▸ hB), v, h2, h1⟩)

/-- `h` and `g` are inside no other part and not inside `C`. -/
theorem not_inside {D : Finset (Finset V)} (hD : D ∈ P) : (D ≠ Dh → ¬Inside h D) ∧ (D ≠ Dg → ¬Inside g D) :=
  ⟨fun n hi => n (Q.two.touch_unique Q.strict hD (Q.memP Q.mh) (inside_touch hi) Q.th),
    fun n hi => n (Q.two.touch_unique Q.strict hD (Q.memP Q.mg) (inside_touch hi) Q.tg)⟩

theorem not_C {v : V} {D : Finset (Finset V)} (hD : D ∈ P) (t : Touch S v D) : ¬Inside v C := fun ⟨A, hA, B, hB, n, a, b⟩ => by
  obtain ⟨A', hA', -, -, a', -⟩ := t
  have hA2 := Finset.mem_sdiff.1 (Q.strict.subC hA)
  exact Q.strict.disjC D hD A (Q.apart hD hA' hA2.1 hA2.2 a' a) hA

/-- **Exposing.**  `D₀` and the parts without an edge to `S` are finished by the 1s of `c`; `S` is matched to its other parts. -/
theorem expose {D₀ : Finset (Finset V)} (hD0 : D₀ ∈ nbh (baseGraph V) P S) {c : Set V} (hc : Ind G c)
    (h1 : p ∈ c → D₀ = Dh) (h2 : q ∈ c → D₀ = Dg)
    (h0 : ∃ M ⊆ D₀, Matchable (Use (Ok h g p q c)) M ∧ ∀ A ∈ D₀, A ∉ M → ∃ v ∈ A, v ∈ c ∧ (∀ B ∈ M, v ∉ B) ∧ ∀ B ∈ S, v ∉ B)
    (hK : ∀ K ∈ P, K ∉ nbh (baseGraph V) P S → ∃ v, IsBoundary K v ∧ v ∈ c) : False := by
  have hs := Q.strict
  set R := Ok h g p q c with hR
  set N := nbh (baseGraph V) P S with hN
  have hNP : ∀ D ∈ N, D ∈ P := fun D hD => Q.memP hD
  -- a forbidden ray touches only `D₀`
  have bad : ∀ v, ¬R v → ∀ D ∈ P, Touch S v D → D = D₀ := fun v hv D hD t => by
    simp only [hR, Ok, not_and_or, not_imp, not_not] at hv
    rcases hv with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (Q.two.touch_unique hs hD (Q.memP Q.mh) t Q.th).trans (h1 a).symm
    · exact (Q.two.touch_unique hs hD (Q.memP Q.mg) t Q.tg).trans (h2 a).symm
  have crit : ∀ D ∈ P, D ≠ D₀ → FactorCritical (Use R) D := fun D hD n A hA => matchable_use (hs.critical D hD A hA)
    fun v hv ⟨B, hB, B', hB', r⟩ => n (bad v hv D hD (inside_touch ⟨B, Finset.mem_of_mem_erase hB, B', Finset.mem_of_mem_erase hB', r⟩))
  -- `S` and its other parts
  have dc : Decomposition (Use R) (S ∪ (N.erase D₀).biUnion id) S (N.erase D₀) :=
    { sub := Finset.subset_union_left
      part := fun D hD => ⟨fun A hA => Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, hD, hA⟩),
        (part_mem hs (hNP D (Finset.mem_of_mem_erase hD)) hA).2⟩, (hs.parts.part D (hNP D (Finset.mem_of_mem_erase hD))).2⟩
      disj := fun D hD D' hD' => hs.parts.disj D (hNP D (Finset.mem_of_mem_erase hD)) D' (hNP D' (Finset.mem_of_mem_erase hD'))
      closed := fun D hD A hA B hB hab => by
        obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hB
        obtain ⟨D', hD', hB'⟩ := Finset.mem_biUnion.1 ((Finset.mem_union.1 b1).resolve_left b2)
        exact hs.parts.closed D (hNP D (Finset.mem_of_mem_erase hD)) A hA B
          ((hs.parts.part D' (hNP D' (Finset.mem_of_mem_erase hD'))).1 hB') (use_le hab)
      cover := fun A hA hAS => by
        obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 ((Finset.mem_union.1 hA).resolve_left hAS)
        exact ⟨D, hD, h⟩
      critical := fun D hD => crit D (hNP D (Finset.mem_of_mem_erase hD)) (Finset.mem_erase.1 hD).1
      hall := fun X hX => by
        rcases X.eq_empty_or_nonempty with rfl | hXn
        · simp
        have k1 := hs.strict X hX hXn
        have k2 : (nbh (baseGraph V) P X).erase D₀ ⊆ (N.erase D₀).filter fun D => ∃ s ∈ X, ∃ a ∈ D, (Use R).Adj s a := fun D hD => by
          obtain ⟨n, hD⟩ := Finset.mem_erase.1 hD
          obtain ⟨hDP, s, hs1, a, ha, n', v, v1, v2⟩ := mem_nbh.1 hD
          refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨n, mem_nbh.2 ⟨hDP, s, hX hs1, a, ha, n', v, v1, v2⟩⟩, s, hs1, a, ha, n', v,
            by_contra fun hv => n (bad v hv D hDP ⟨a, ha, s, n'.symm, v2, v1, Or.inr (hX hs1)⟩), v1, v2⟩
        have k3 := Finset.card_le_card k2
        have k4 := Finset.pred_card_le_card_erase (s := nbh (baseGraph V) P X) (a := D₀)
        omega }
  have hM1 := dc.matchable (by have k : N.card = S.card + 1 := Q.card; rw [Finset.card_erase_of_mem hD0]; omega)
  obtain ⟨M, hMD, hM, hr⟩ := h0
  have hC : Matchable (Use R) C := matchable_use hs.matched fun v hv hi => by
    simp only [hR, Ok, not_and_or, not_imp, not_not] at hv
    rcases hv with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Q.not_C (Q.memP Q.mh) Q.th hi
    · exact Q.not_C (Q.memP Q.mg) Q.tg hi
  have hex : ∀ K, ∃ A v, K ∈ P → K ∉ N → A ∈ K ∧ v ∈ A ∧ IsBoundary K v ∧ v ∈ c := fun K => by
    by_cases hk : K ∈ P ∧ K ∉ N
    · obtain ⟨v, hv, hvc⟩ := hK K hk.1 hk.2
      obtain ⟨A, hA, hvA⟩ := hv.1
      exact ⟨A, v, fun _ _ => ⟨hA, hvA, hv, hvc⟩⟩
    · exact ⟨∅, h, fun a b => absurd ⟨a, b⟩ hk⟩
  choose a w haw using hex
  have hKP : ∀ K ∈ P \ N, K ∈ P ∧ K ∉ N := fun K hK => Finset.mem_sdiff.1 hK
  have hM2 : Matchable (Use R) ((P \ N).biUnion fun K => K.erase (a K)) := matchable_biUnion (fun K hK K' hK' A h1 h2 =>
    hs.parts.disj K (hKP K hK).1 K' (hKP K' hK').1 A (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)) fun K hK =>
      crit K (hKP K hK).1 (fun e => (hKP K hK).2 (e ▸ hD0)) _ (haw K (hKP K hK).1 (hKP K hK).2).1
  have part : ∀ D ∈ P, ∀ D' ∈ P, D ≠ D' → Disjoint D D' := fun D hD D' hD' n => Finset.disjoint_left.2 fun A h1 h2 => n (hs.parts.disj D hD D' hD' A h1 h2)
  -- all bases that are matched
  set U := (S ∪ (N.erase D₀).biUnion id) ∪ (M ∪ (((P \ N).biUnion fun K => K.erase (a K)) ∪ C)) with hU
  have m3 : ∀ {A}, A ∈ (P \ N).biUnion (fun K => K.erase (a K)) → ∃ K ∈ P, K ∉ N ∧ A ∈ K ∧ A ≠ a K := fun hA => by
    obtain ⟨K, hK, h⟩ := Finset.mem_biUnion.1 hA
    exact ⟨K, (hKP K hK).1, (hKP K hK).2, Finset.mem_of_mem_erase h, (Finset.mem_erase.1 h).1⟩
  have m1 : ∀ {A}, A ∈ S ∪ (N.erase D₀).biUnion id → A ∈ S ∨ ∃ D ∈ N, D ≠ D₀ ∧ A ∈ D := fun hA => by
    rcases Finset.mem_union.1 hA with h | h
    · exact Or.inl h
    · obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 h
      exact Or.inr ⟨D, Finset.mem_of_mem_erase hD, (Finset.mem_erase.1 hD).1, h⟩
  have hMU : Matchable (Use R) U := by
    refine munion hM1 (munion hM (munion hM2 hC ?_) ?_) ?_
    · refine Finset.disjoint_left.2 fun A h1 h2 => ?_
      obtain ⟨K, k1, -, k3, -⟩ := m3 h1
      exact hs.disjC K k1 A k3 h2
    · refine Finset.disjoint_left.2 fun A h1 h2 => ?_
      rcases Finset.mem_union.1 h2 with h2 | h2
      · obtain ⟨K, k1, k2, k3, -⟩ := m3 h2
        exact k2 (hs.parts.disj D₀ (hNP _ hD0) K k1 A (hMD h1) k3 ▸ hD0)
      · exact hs.disjC D₀ (hNP _ hD0) A (hMD h1) h2
    · refine Finset.disjoint_left.2 fun A h1 h2 => ?_
      rcases m1 h1 with h1 | ⟨D, d1, d2, d3⟩ <;> rcases Finset.mem_union.1 h2 with h2 | h2
      · exact (part_mem hs (hNP _ hD0) (hMD h2)).2 h1
      · rcases Finset.mem_union.1 h2 with h2 | h2
        · obtain ⟨K, k1, k2, k3, -⟩ := m3 h2
          exact (part_mem hs k1 k3).2 h1
        · exact (Finset.mem_sdiff.1 (hs.subC h2)).2 h1
      · exact d2 (hs.parts.disj D (hNP _ d1) D₀ (hNP _ hD0) A d3 (hMD h2))
      · rcases Finset.mem_union.1 h2 with h2 | h2
        · obtain ⟨K, k1, k2, k3, -⟩ := m3 h2
          exact k2 (hs.parts.disj D (hNP _ d1) K k1 A d3 k3 ▸ d1)
        · exact hs.disjC D (hNP _ d1) A d3 h2
  have hUT : U ⊆ T := fun A hA => by
    rcases Finset.mem_union.1 hA with h | h
    · rcases m1 h with h | ⟨D, d1, -, d3⟩
      · exact hs.parts.sub h
      · exact (part_mem hs (hNP _ d1) d3).1
    · rcases Finset.mem_union.1 h with h | h
      · exact (part_mem hs (hNP _ hD0) (hMD h)).1
      · rcases Finset.mem_union.1 h with h | h
        · obtain ⟨K, k1, k2, k3, -⟩ := m3 h; exact (part_mem hs k1 k3).1
        · exact (Finset.mem_sdiff.1 (hs.subC h)).1
  refine Q.min.bad (Q.two.mend hUT hc hMU fun A hA hAU => ?_)
  -- a base that is not matched
  have hAS : A ∉ S := fun h => hAU (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have away : ∀ D ∈ P, A ∈ D → ∀ v ∈ A, (∀ B ∈ U, B ∈ D → v ∉ B) → (∀ B ∈ S, v ∉ B) → ∀ B ∈ U, v ∉ B := fun D hD hAD v hv h1 h2 B hB hvB => by
    by_cases hBS : B ∈ S
    · exact h2 B hBS hvB
    · exact h1 B hB (Q.apart hD hAD (hUT hB) hBS hv hvB) hvB
  rcases hs.cover A hA hAS with ⟨D, hD, hAD⟩ | hAC
  · by_cases e : D = D₀
    · subst e
      have hAM : A ∉ M := fun h => hAU (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      obtain ⟨v, v1, v2, v3, v4⟩ := hr A hAD hAM
      refine ⟨v, v1, v2, away D hD hAD v v1 (fun B hB hBD => v3 B ?_) v4⟩
      rcases Finset.mem_union.1 hB with h | h
      · rcases m1 h with h | ⟨D', d1, d2, d3⟩
        · exact absurd h (part_mem hs hD hBD).2
        · exact absurd (hs.parts.disj D' (hNP _ d1) D hD B d3 hBD) d2
      · rcases Finset.mem_union.1 h with h | h
        · exact h
        · rcases Finset.mem_union.1 h with h | h
          · obtain ⟨K, k1, k2, k3, -⟩ := m3 h
            exact absurd (hs.parts.disj K k1 D hD B k3 hBD ▸ hD0) k2
          · exact absurd h (hs.disjC D hD B hBD)
    · by_cases hDN : D ∈ N
      · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, Finset.mem_erase.2 ⟨e, hDN⟩, hAD⟩))) hAU
      · obtain ⟨w1, w2, w3, w4⟩ := haw D hD hDN
        have eA : A = a D := by
          by_contra n
          exact hAU (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.2 ⟨D, Finset.mem_sdiff.2 ⟨hD, hDN⟩, Finset.mem_erase.2 ⟨n, hAD⟩⟩))))
        refine ⟨w D, eA ▸ w2, w4, away D hD hAD _ (eA ▸ w2) (fun B hB hBD hvB => ?_) fun B hB hvB => Q.free hD hDN hAD hB (eA ▸ w2) hvB⟩
        have eB : B = a D := w3.2 B hBD _ w1 hvB w2
        subst eB
        rcases Finset.mem_union.1 hB with h | h
        · rcases m1 h with h | ⟨D', d1, d2, d3⟩
          · exact (part_mem hs hD hBD).2 h
          · exact hDN (hs.parts.disj D' (hNP _ d1) D hD _ d3 hBD ▸ d1)
        · rcases Finset.mem_union.1 h with h | h
          · exact e (hs.parts.disj D hD D₀ (hNP _ hD0) _ hBD (hMD h))
          · rcases Finset.mem_union.1 h with h | h
            · obtain ⟨K, k1, k2, k3, k4⟩ := m3 h
              exact k4 (by rw [hs.parts.disj K k1 D hD _ k3 hBD])
            · exact hs.disjC D hD _ hBD h
  · exact absurd (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hAC))) hAU

end Tight

end ThreeExtraEnds
