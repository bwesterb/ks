import ForcedCosts.Twenty

/-! # 056bi section 4: the degree of a forced zero, and a forced one in a single base -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows Classical
open ClosedNeighbourhood (OneDegree degIn)
open TwoZeros (twenty)

namespace ForcedCosts

variable {Y : Type} [Fintype Y] {y : Y → E} {R S c : Set Y} {a b p q u v w z : Y} {t : Finset Y}

/-- On at most twenty rays (a part `R` of the rays `y`) every set of at most two rays is all 0 in some colouring. More exactly: if a set `N` of at most
two rays of `R` is never all 0, then `N` has exactly two rays and they are the one exceptional pair. -/
theorem two_of_forbid (h23 : ForcedOne.OneNeeds 23) (hy : BowTies.IsRays y) (hR : R.ncard ≤ 20) {N : Finset Y} (hN : ∀ z ∈ N, z ∈ R)
    (h2 : N.card ≤ 2) (h : ∀ c, BowTies.IsColouring y R c → ∃ z ∈ N, z ∈ c) :
    ∃ p q : R, p ≠ q ∧ N = {p.1, q.1} ∧ OneCut.ForbidsZeroZero (fun v : R => y v) p q := by
  have cR : Fintype.card R = R.ncard := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h' : ∀ d, BowTies.IsColouring (fun v : R => y v) Set.univ d → ∃ z : R, z.1 ∈ N ∧ z ∈ d := fun d hd => by
    obtain ⟨z, hz, w, hw, rfl⟩ := h _ (OneCut.isColouring_image hd); exact ⟨w, hz, hw⟩
  have one : ∀ r : R, (∀ z ∈ N, z = r.1) → False := fun r hr => by
    have := h23 R _ r (OneCut.isRays_sub hy) fun d hd => by
      obtain ⟨z, hz, k⟩ := h' d hd
      rwa [← Subtype.ext (hr z.1 hz)]
    omega
  by_cases hc : N.card = 2
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hc
    refine ⟨⟨p, hN p (by simp)⟩, ⟨q, hN q (by simp)⟩, fun e => hpq (congrArg Subtype.val e), rfl, fun d hd => ?_⟩
    obtain ⟨z, hz, k⟩ := h' d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with e | e
    · left; rwa [← Subtype.ext (a1 := z) (a2 := ⟨p, _⟩) e]
    · right; rwa [← Subtype.ext (a1 := z) (a2 := ⟨q, _⟩) e]
  · exfalso
    by_cases h0 : N = ∅
    · subst h0
      by_cases hne : Nonempty R
      · exact one hne.some (by simp)
      · obtain ⟨z, hz, -⟩ := h' ∅ ⟨fun _ _ => trivial, by simp, fun T _ _ => (hne ⟨T 0⟩).elim⟩
        simp at hz
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 h0
      have h1 : N.card ≤ 1 := by omega
      exact one ⟨p, hN p hp⟩ fun z hz => Finset.card_le_one.1 h1 z hz p hp

/-- The neighbours of `v` that are in `R`. -/
noncomputable def nbIn (y : Y → E) (R : Set Y) (v : Y) : Finset Y := Finset.univ.filter fun w => w ∈ R ∧ (orthGraph y).Adj v w

theorem mem_nbIn : w ∈ nbIn y R v ↔ w ∈ R ∧ (orthGraph y).Adj v w := by simp [nbIn]

/-- **056bi section 4, degree of a forced zero.**  On at most 21 rays a ray that is 0 in every colouring has at least three neighbours. -/
theorem zero_degree (hU : UniqueTwenty) (h23 : ForcedOne.OneNeeds 23) (hy : BowTies.IsRays y) (hn : Fintype.card Y ≤ 21)
    (hv : ∀ c, BowTies.IsColouring y Set.univ c → v ∉ c) : 3 ≤ deg y v := by
  by_contra hlt
  have hR : ({v}ᶜ : Set Y).ncard ≤ 20 := by
    have := Set.ncard_add_ncard_compl ({v} : Set Y)
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at this; omega
  have e : (nbIn y {v}ᶜ v).card = deg y v := by
    unfold deg; rw [← Set.ncard_coe_finset]; congr 1; ext w
    simp only [Finset.mem_coe, mem_nbIn, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.2, fun (h : (orthGraph y).Adj v w) => ⟨fun k => h.ne k.symm, h⟩⟩
  obtain ⟨p, q, hpq, hN, hf⟩ := two_of_forbid h23 hy hR (N := nbIn y {v}ᶜ v) (fun z hz => (mem_nbIn.1 hz).1) (by omega) fun c hc => by
    by_contra hno
    push Not at hno
    -- otherwise `v` can be selected
    have hno' : ∀ w ∈ c, ¬BowTies.Orth y v w := fun w hw o =>
      hno w (mem_nbIn.2 ⟨hc.subset hw, fun k => hc.subset hw k.symm, o⟩) hw
    refine hv (insert v c) ⟨fun _ _ => trivial, ?_, fun T hT _ => ?_⟩ (Or.inl rfl)
    · rintro a (rfl | ha) b (rfl | hb) hab o
      exacts [hab rfl, hno' b hb o, hno' a ha (by unfold BowTies.Orth at *; rwa [real_inner_comm]), hc.not_orth a ha b hb hab o]
    · by_cases k : ∃ i, T i = v
      · obtain ⟨i, rfl⟩ := k; exact ⟨i, Or.inl rfl⟩
      · push Not at k
        obtain ⟨i, hi⟩ := hc.meets T hT k; exact ⟨i, Or.inr hi⟩
  -- the common perpendicular of the two rays is also perpendicular to a third ray
  obtain ⟨L, l, hl, hlab⟩ := hU _ _ p q (OneCut.isRays_sub hy) hpq hf (by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  have o : ∀ i, (l i).1 = p.1 ∨ (l i).1 = q.1 → ⟪L.symm (y v), twenty i⟫_ℝ = 0 := fun i hi => by
    have k : (l i).1 ∈ nbIn y {v}ᶜ v := by rw [hN]; simpa using hi
    have k := (mem_nbIn.1 k).2.2
    obtain ⟨r, hr, e⟩ := hl i
    rw [e, real_inner_smul_right] at k
    rw [← L.inner_map_map, L.apply_symm_apply]
    exact (mul_eq_zero.1 k).resolve_left hr
  have o17 := o 17 (by rcases hlab with ⟨e, -⟩ | ⟨-, e⟩ <;> simp [e])
  have o18 := o 18 (by rcases hlab with ⟨-, e⟩ | ⟨e, -⟩ <;> simp [e])
  have o19 : ⟪L.symm (y v), twenty 19⟫_ℝ = 0 := by
    have : (3 : ℝ) • twenty 19 = twenty 18 - twenty 17 := by
      ext i; fin_cases i <;> simp [twenty, TwoZeros.vec20, TwoZeros.coords, TwoZeros.Zr.val]
    have k : (3 : ℝ) * ⟪L.symm (y v), twenty 19⟫_ℝ = 0 := by rw [← real_inner_smul_right, this, inner_sub_right, o17, o18, sub_zero]
    linarith
  have k : (l 19).1 ∈ nbIn y {v}ᶜ v := by
    refine mem_nbIn.2 ⟨(l 19).2, fun e => (l 19).2 e.symm, ?_⟩
    obtain ⟨r, hr, e⟩ := hl 19
    change ⟪y v, y (l 19)⟫_ℝ = 0
    rw [e, real_inner_smul_right, ← L.symm.inner_map_map, L.symm_apply_apply, o19, mul_zero]
  rw [hN] at k
  have n1 : ∀ i : Fin 20, i ≠ 19 → l 19 ≠ l i := fun i hi e => hi (l.injective e).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at k
  rcases hlab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k with k | k
  exacts [n1 17 (by decide) (Subtype.ext k), n1 18 (by decide) (Subtype.ext k), n1 18 (by decide) (Subtype.ext k), n1 17 (by decide) (Subtype.ext k)]

/-- **056bi section 4, a single base at a forced one.**  On at most 23 rays `u` is 1 in every colouring and lies in only one base `t`.  Then each of the
two other rays of `t` lies in a second base.  (Any number of bases.) -/
theorem single_base (hU : UniqueTwenty) (h19 : OneDegree 19) (h23 : ForcedOne.OneNeeds 23) (hy : BowTies.IsRays y) (hn : Fintype.card Y ≤ 23)
    (hu : ∀ c, BowTies.IsColouring y Set.univ c → u ∈ c) (ht : t ∈ bases y) (hut : u ∈ t) (only : ∀ s ∈ bases y, u ∈ s → s = t) :
    ∀ a ∈ t, a ≠ u → ∃ s ∈ bases y, s ≠ t ∧ a ∈ s := by
  have hx : Cutting.IsRays y := ⟨hy.ne_zero, hy.not_parallel⟩
  have hb := Cutting.mem_bases.1 ht
  by_contra hno
  push Not at hno
  obtain ⟨b, hbt, hbu, hbo⟩ := hno
  -- `a` is the other mate, `b` has no second base
  obtain ⟨a, hat, hau, hab, hm⟩ : ∃ a ∈ t, a ≠ u ∧ a ≠ b ∧ ∀ w ∈ t, w = u ∨ w = a ∨ w = b := by
    obtain ⟨p, q, hp, hq, hpq, hm⟩ := triple_at hb hut
    rcases (hm b).1 hbt with rfl | rfl | rfl
    · exact absurd rfl hbu
    · exact ⟨q, (hm q).2 (by simp), hq.symm, hpq.symm, fun w hw => by rcases (hm w).1 hw with k | k | k <;> simp [k]⟩
    · exact ⟨p, (hm p).2 (by simp), hp.symm, hpq, fun w hw => by rcases (hm w).1 hw with k | k | k <;> simp [k]⟩
  obtain ⟨R, hRdef⟩ : ∃ R : Set Y, R = (↑t : Set Y)ᶜ := ⟨_, rfl⟩
  have mR : ∀ w, w ∈ R ↔ w ∉ t := fun w => by rw [hRdef]; simp
  have hR : R.ncard ≤ 20 := by
    rw [hRdef]
    have := Set.ncard_add_ncard_compl (↑t : Set Y)
    rw [Set.ncard_coe_finset, hb.card_eq, Nat.card_eq_fintype_card] at this; omega
  have ua := adj_in hb hut hat hau.symm
  have ub := adj_in hb hut hbt hbu.symm
  have ab := adj_in hb hat hbt hab
  -- each mate has at most two neighbours outside the base
  have small : ∀ a ∈ t, a ≠ u → (nbIn y R a).card ≤ 2 := fun a hat hau => by
    have k := h19 Y y u a hy hu (adj_in hb hut hat hau.symm).2
    have k2 : (nbIn y R a ∪ t.erase a).card ≤ (OneSide.horizontal y a).ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun z hz => ?_) (Set.toFinite _)
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hz) with hz | hz
      · exact (mem_nbIn.1 hz).2.2
      · rw [Finset.mem_erase] at hz; exact (adj_in hb hat hz.2 hz.1.symm).2
    rw [Finset.card_union_of_disjoint, Finset.card_erase_of_mem hat, hb.card_eq] at k2
    · omega
    · rw [Finset.disjoint_left]; intro z h1 h2; exact (mR _).1 (mem_nbIn.1 h1).1 (Finset.mem_of_mem_erase h2)
  -- selecting a mate `a` that is free, in a colouring of the rest
  have select : ∀ c, BowTies.IsColouring y R c → ∀ a ∈ t, a ≠ u → (∀ z ∈ nbIn y R a, z ∉ c) →
      (∀ s ∈ bases y, s ≠ t → a ∉ s → (∃ w ∈ s, w ∈ t) → ∃ w ∈ s, w ∈ c) → False := by
    intro c hc a hat hau h0 hs
    have h0' : ∀ w ∈ c, ¬BowTies.Orth y a w := fun w hw o => h0 w (mem_nbIn.2 ⟨hc.subset hw, fun e => (mR _).1 (hc.subset hw) (e ▸ hat), o⟩) hw
    have hcol : BowTies.IsColouring y Set.univ (insert a c) := by
      refine ⟨fun _ _ => trivial, ?_, fun T hT _ => ?_⟩
      · rintro p (rfl | hp) q (rfl | hq) hpq o
        exacts [hpq rfl, h0' q hq o, h0' p hp (by unfold BowTies.Orth at *; rwa [real_inner_comm]), hc.not_orth p hp q hq hpq o]
      · by_cases k : ∀ i, T i ∈ R
        · obtain ⟨i, hi⟩ := hc.meets T hT k; exact ⟨i, Or.inr hi⟩
        · push Not at k
          obtain ⟨i, hi⟩ := k
          have hi : T i ∈ t := by by_contra n; exact hi ((mR _).2 n)
          have hsb : IsBase y {T 0, T 1, T 2} := ClosedNeighbourhood.isBase_triple hy (hT 0 1 (by decide)) (hT 0 2 (by decide)) (hT 1 2 (by decide))
          have mem : ∀ w, w ∈ ({T 0, T 1, T 2} : Finset Y) ↔ ∃ i, T i = w := fun w => by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
            · rintro ⟨i, rfl⟩; fin_cases i <;> simp
          by_cases ha : a ∈ ({T 0, T 1, T 2} : Finset Y)
          · obtain ⟨j, e⟩ := (mem a).1 ha; exact ⟨j, Or.inl e⟩
          · obtain ⟨w, hw, hwc⟩ := hs _ (Cutting.mem_bases.2 hsb) (fun e => ha (e ▸ hat)) ha ⟨T i, (mem _).2 ⟨i, rfl⟩, hi⟩
            obtain ⟨j, e⟩ := (mem w).1 hw; exact ⟨j, Or.inr (e ▸ hwc)⟩
    rcases hu _ hcol with e | e
    · exact hau e.symm
    · exact (mR _).1 (hc.subset e) hut
  -- a colouring of the rest hits the neighbours of `a`, because `b` lies in no second base
  have hitA : ∀ c, BowTies.IsColouring y R c → ∃ z ∈ nbIn y R a, z ∈ c := fun c hc => by
    by_contra hno
    push Not at hno
    refine select c hc a hat hau hno fun s hs hne has ⟨w, hw, hwt⟩ => ?_
    rcases hm w hwt with rfl | rfl | rfl
    exacts [absurd (only s hs hw) hne, absurd hw has, absurd hw (hbo s hs hne)]
  -- it hits the neighbours of `b`, because the second base of `a` has been hit already
  have hitB : ∀ c, BowTies.IsColouring y R c → ∃ z ∈ nbIn y R b, z ∈ c := fun c hc => by
    by_contra hno
    push Not at hno
    refine select c hc b hbt hbu hno fun s hs hne has ⟨w, hw, hwt⟩ => ?_
    rcases hm w hwt with rfl | rfl | rfl
    · exact absurd (only s hs hw) hne
    · have hsb := Cutting.mem_bases.1 hs
      have hus : u ∉ s := fun k => hne (only s hs k)
      have hsub : s.erase w ⊆ nbIn y R w := fun z hz => by
        rw [Finset.mem_erase] at hz
        refine mem_nbIn.2 ⟨(mR _).2 fun hzt => ?_, adj_in hsb hw hz.2 hz.1.symm⟩
        rcases hm z hzt with rfl | rfl | rfl
        exacts [hus hz.2, hz.1 rfl, has hz.2]
      have e := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hw, hsb.card_eq]; exact small w hat hau)
      obtain ⟨z, hz, k⟩ := hitA c hc
      rw [← e] at hz
      exact ⟨z, Finset.mem_of_mem_erase hz, k⟩
    · exact absurd hw has
  obtain ⟨p, q, hpq, e1, f1⟩ := two_of_forbid h23 hy hR (fun z hz => (mem_nbIn.1 hz).1) (small a hat hau) hitA
  obtain ⟨p', q', hpq', e2, f2⟩ := two_of_forbid h23 hy hR (fun z hz => (mem_nbIn.1 hz).1) (small b hbt hbu) hitB
  have cR : Fintype.card R ≤ 20 := by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hp : p'.1 = p.1 ∨ p'.1 = q.1 := (unique_pair hU (OneCut.isRays_sub hy) cR hpq hpq' f1 f2).imp (fun k => congrArg _ k.1) fun k => congrArg _ k.1
  have h1 := (mem_nbIn.1 (show p'.1 ∈ nbIn y R a by rw [e1]; simpa using hp)).2
  have h2 := mem_nbIn.1 (show p'.1 ∈ nbIn y R b by rw [e2]; simp)
  exact (mR _).1 h2.1 (common_unique (ns hx) hab ua.symm ub.symm h1 h2.2 ▸ hut)

end ForcedCosts
