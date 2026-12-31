import SeparatedTargets.Three

/-! # Section 3 of 055e: the three inequalities -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts Classical

namespace SeparatedTargets

variable {V : Type} [Fintype V] {x : V → E} {F : Finset (Finset V)} {A B D t : Finset V} {a b u v w f g : V}

theorem mem_sources : a ∈ sources x F ↔ ∃ A v, Source x F A a v := by simp [sources]
theorem mem_targets : v ∈ targets x F ↔ IsTarget x F v := by simp [targets]

/-- As many targets as sources. -/
theorem card_targets (h : Listed x F) (hT : F.card ≤ 11) : (targets x F).card = numSources x F := by
  symm
  refine Finset.card_bij (fun a ha => (mem_sources.1 ha).choose_spec.choose) (fun a ha => ?_) (fun a ha b hb e => ?_) fun v hv => ?_
  · exact mem_targets.2 ⟨_, a, (mem_sources.1 ha).choose_spec.choose_spec⟩
  · have s := (mem_sources.1 ha).choose_spec.choose_spec
    have s' := (mem_sources.1 hb).choose_spec.choose_spec
    rw [← e] at s'
    exact targets_distinct h hT s s'
  · obtain ⟨A, a, s⟩ := mem_targets.1 hv
    have ha : a ∈ sources x F := mem_sources.2 ⟨A, v, s⟩
    exact ⟨a, ha, (mem_sources.1 ha).choose_spec.choose_spec.target_unique s⟩

omit [Fintype V] in
/-- Private rays and centres are all possibilities, for covered rays in eleven bases. -/
theorem one_or_two (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (v : V) : mult F v = 1 ∨ mult F v = 2 := by
  have := h.mult_le v; have := mult_pos.2 (hC v); omega

theorem split_targets (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) :
    ((targets x F).filter fun v => mult F v = 1).card + numCentreTargets x F = numSources x F := by
  rw [← card_targets h hT, ← Finset.card_filter_add_card_filter_not (s := targets x F) fun v => mult F v = 1]
  congr 1
  unfold numCentreTargets
  congr 1
  refine Finset.filter_congr fun v _ => ?_
  have := one_or_two h hC hT v; omega

/-- **First inequality**: `d - t ≤ L`. -/
theorem count_one (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) : numSources x F ≤ numLoose F + numCentreTargets x F := by
  rw [← split_targets h hC hT]
  refine Nat.add_le_add_right ?_ _
  choose B hB hvB using hC
  refine Finset.card_le_card_of_injOn B (fun v hv => ?_) fun v hv w hw e => ?_
  · obtain ⟨hv, h1⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
    obtain ⟨A, a, s⟩ := mem_targets.1 hv
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hB v, fun w hw => ?_⟩)
    by_cases k : w = v
    · rw [k, h1]
    · have := target_private h hT s (mates_adj h (hB v) (hvB v) hw (Ne.symm k))
      have := mult_pos.2 ⟨B v, hB v, hw⟩
      omega
  · obtain ⟨A, a, s⟩ := mem_targets.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).1
    obtain ⟨D, b, s'⟩ := mem_targets.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).1
    by_contra hvw
    exact no_common_base h (fun v => ⟨B v, hB v, hvB v⟩) hT s s' (fun e => hvw (by subst e; exact s.target_unique s')) (hB v) (hvB v)
      (e ▸ hvB w)

/-- The sources that belong to a mutual pair. -/
noncomputable def mutualSources (x : V → E) (F : Finset (Finset V)) : Finset V := {a | ∃ v, (∃ A, Source x F A a v) ∧ ∃ B, Source x F B v a}

theorem mutual_le : (mutualSources x F).card ≤ 2 * numMutual x F := by
  have h1 : mutualSources x F ⊆ (({p | ∃ a v, p = s(a, v) ∧ (∃ A, Source x F A a v) ∧ ∃ B, Source x F B v a} : Finset (Sym2 V))).biUnion
      fun p => p.toFinset := by
    intro a ha
    obtain ⟨v, h1, h2⟩ := (Finset.mem_filter.1 ha).2
    exact Finset.mem_biUnion.2 ⟨s(a, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, a, v, rfl, h1, h2⟩, by simp⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  unfold numMutual
  rw [mul_comm]
  exact Finset.sum_le_card_nsmul _ _ 2 fun p _ => by
    induction p with | _ a b => rw [Sym2.toFinset_mk_eq]; exact Finset.card_le_two

/-- **Second inequality**, with the exceptional sources: `2 d - b + t - 2 μ ≤ T + e`. -/
theorem count_two (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (h2 : AtMostTwo x F) :
    2 * numSources x F + numCentreTargets x F ≤ F.card + numDouble x F + 2 * numMutual x F + numExceptional x F := by
  let bs : V → Finset V := fun a => (hC a).choose
  have bs1 : ∀ a, bs a ∈ F := fun a => (hC a).choose_spec.1
  have bs2 : ∀ a, a ∈ bs a := fun a => (hC a).choose_spec.2
  have bsS : ∀ {A a v}, Source x F A a v → bs a = A := fun {A a v} s => s.only _ (bs1 a) (bs2 a)
  let SB := (sources x F).image bs
  let TB := (targets x F).biUnion fun v => F.filter fun t => v ∈ t
  -- the source bases
  have hS : numSources x F ≤ SB.card + numDouble x F := by
    unfold numSources
    rw [Finset.card_eq_sum_card_image bs (sources x F)]
    have h3 : ∀ A ∈ SB, ((sources x F).filter fun a => bs a = A).card ≤
        1 + if ∃ a b v w, a ≠ b ∧ Source x F A a v ∧ Source x F A b w then 1 else 0 := by
      intro A _
      have cl : ∀ a ∈ (sources x F).filter fun a => bs a = A, ∃ v, Source x F A a v := fun a ha => by
        obtain ⟨k1, k2⟩ := Finset.mem_filter.1 ha
        obtain ⟨B, v, s⟩ := mem_sources.1 k1
        have e := bsS s; exact ⟨v, by rw [← k2, e]; exact s⟩
      split_ifs with k
      · by_contra hlt
        obtain ⟨a, ha, b, hb, g, hg, n1, n2, n3⟩ := Finset.two_lt_card.1 (by omega : 2 < ((sources x F).filter fun a => bs a = A).card)
        obtain ⟨v1, s1⟩ := cl a ha; obtain ⟨v2, s2⟩ := cl b hb; obtain ⟨v3, s3⟩ := cl g hg
        rcases h2 A a b g _ _ _ s1 s2 s3 with e | e | e
        exacts [n1 e, n2 e, n3 e]
      · rw [add_zero, Finset.card_le_one]
        intro a ha b hb
        by_contra hab
        obtain ⟨v1, s1⟩ := cl a ha; obtain ⟨v2, s2⟩ := cl b hb
        exact k ⟨a, b, v1, v2, hab, s1, s2⟩
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
    refine Nat.add_le_add_left (Finset.card_le_card fun A hA => ?_) _
    obtain ⟨-, a, b, v, w, hab, s, s'⟩ := Finset.mem_filter.1 hA
    exact Finset.mem_filter.2 ⟨s.base, a, b, v, w, hab, s, s'⟩
  -- the target bases
  have hTB : TB.card = numSources x F + numCentreTargets x F := by
    show Finset.card (Finset.biUnion _ _) = _
    rw [Finset.card_biUnion]
    · have e : ∀ v ∈ targets x F, (F.filter fun t => v ∈ t).card = 1 + if mult F v = 2 then 1 else 0 := fun v _ => by
        have := one_or_two h hC hT v
        change mult F v = _
        split_ifs <;> omega
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter, card_targets h hT]
      rfl
    · intro v hv w hw hvw
      obtain ⟨A, a, s⟩ := mem_targets.1 hv
      obtain ⟨D, b, s'⟩ := mem_targets.1 hw
      refine Finset.disjoint_left.2 fun t k1 k2 => ?_
      rw [Finset.mem_filter] at k1 k2
      exact no_common_base h hC hT s s' (fun e => hvw (by subst e; exact s.target_unique s')) k1.1 k1.2 k2.2
  -- the coincidences
  have hI : (SB ∩ TB).card ≤ 2 * numMutual x F + numExceptional x F := by
    have h3 : SB ∩ TB ⊆ (mutualSources x F ∪ (sources x F).filter fun a => Exceptional x F a).image bs := by
      intro t ht
      obtain ⟨k1, k2⟩ := Finset.mem_inter.1 ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 k1
      obtain ⟨w, hw, k3⟩ := Finset.mem_biUnion.1 k2
      obtain ⟨k4, k5⟩ := Finset.mem_filter.1 k3
      obtain ⟨A, v, s⟩ := mem_sources.1 ha
      obtain ⟨D, b, r⟩ := mem_targets.1 hw
      refine Finset.mem_image.2 ⟨a, Finset.mem_union.2 ?_, rfl⟩
      by_cases hwa : w = a
      · subst hwa
        have k := cubic_points_back h hT r s.base s.mem (source_deg h s).le
        obtain rfl := k.target_unique s
        exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, ⟨A, k⟩, D, r⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨ha, exceptional_of h hT s r (bsS s ▸ k5) hwa⟩)
    have := (Finset.card_le_card h3).trans (Finset.card_image_le.trans (Finset.card_union_le _ _))
    have := mutual_le (x := x) (F := F)
    unfold numExceptional
    omega
  have hU : (SB ∪ TB).card ≤ F.card := Finset.card_le_card fun t ht => by
    rcases Finset.mem_union.1 ht with k | k
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 k; exact bs1 a
    · obtain ⟨w, -, k3⟩ := Finset.mem_biUnion.1 k; exact (Finset.mem_filter.1 k3).1
  have := Finset.card_union_add_card_inter SB TB
  omega

/-- The degrees of the targets. -/
theorem degrees (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) :
    4 * numSources x F + 2 * numCentreTargets x F ≤ ∑ v ∈ targets x F, deg x v + 2 * numMutual x F := by
  have h1 : ∀ v ∈ targets x F, 4 + (if mult F v = 2 then 2 else 0) ≤ deg x v + if v ∈ mutualSources x F then 1 else 0 := by
    intro v hv
    obtain ⟨A, a, s⟩ := mem_targets.1 hv
    split_ifs with k1 k2 k2
    · have := centre_deg h hT s k1.ge; omega
    · have := centre_deg h hT s k1.ge; omega
    · obtain ⟨w, ⟨B, r⟩, -⟩ := (Finset.mem_filter.1 k2).2
      have := source_deg h r; omega
    · by_contra hlt
      obtain ⟨B, hB, hvB⟩ := hC v
      have r := cubic_points_back h hT s hB hvB (by omega)
      exact k2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ⟨B, r⟩, A, s⟩)
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_targets h hT, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, ← Finset.card_filter] at h2
  have h3 : ((targets x F).filter fun v => v ∈ mutualSources x F).card ≤ (mutualSources x F).card :=
    Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2
  have h4 := mutual_le (x := x) (F := F)
  have h5 : ((targets x F).filter fun v => mult F v = 2).card = numCentreTargets x F := rfl
  omega

/-- **Third inequality**, with the exceptional sources: `4 d + 2 t - 2 μ - b ≤ P + e`. -/
theorem count_three (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (h2 : AtMostTwo x F) :
    4 * numSources x F + 2 * numCentreTargets x F ≤ numPrivate F + numDouble x F + 2 * numMutual x F + numExceptional x F := by
  have h0 := degrees h hC hT
  let n : V → ℕ := fun u => ((targets x F).filter fun v => (orthGraph x).Adj v u).card
  let Q : V → Prop := fun u => ∃ A a b v w, a ≠ b ∧ Source x F A a v ∧ Source x F A b w ∧ (orthGraph x).Adj v u ∧ (orthGraph x).Adj w u
  have hd : ∑ v ∈ targets x F, deg x v = ∑ u, n u := by
    have : ∀ v, deg x v = ((Finset.univ : Finset V).filter fun u => (orthGraph x).Adj v u).card := fun v => by
      unfold deg; rw [← Set.ncard_coe_finset]; congr 1; ext; simp
    simp only [this, n]
    exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have tgt : ∀ {A D : Finset V} {a b v w : V}, Source x F A a v → Source x F D b w → v ≠ w → A = D → a ≠ b := by
    rintro A D a b v w s s' hvw rfl rfl; exact hvw (s.target_unique s')
  -- two targets at `u`
  have pair : ∀ {A D : Finset V} {a b v w u : V}, Source x F A a v → Source x F D b w → v ≠ w → (orthGraph x).Adj v u → (orthGraph x).Adj w u →
      A = D ∨ Exceptional x F u ∧ u ∈ sources x F := by
    intro A D a b v w u s s' _ k1 k2
    by_cases hAD : A = D
    · exact Or.inl hAD
    rcases common_neighbour h hC hT s s' hAD k1 k2 with ⟨rfl, k3, k4⟩ | ⟨rfl, k3, k4⟩
    · exact Or.inr ⟨⟨A, v, w, s, k3, ⟨D, b, s'⟩, k4⟩, mem_sources.2 ⟨A, v, s⟩⟩
    · exact Or.inr ⟨⟨D, w, v, s', k3, ⟨A, a, s⟩, k4⟩, mem_sources.2 ⟨D, w, s'⟩⟩
  have hn : ∀ u, n u ≤ (if mult F u = 1 then 1 else 0) + (if u ∈ sources x F ∧ Exceptional x F u then 1 else 0) + if Q u then 1 else 0 := by
    intro u
    by_cases h00 : n u = 0
    · omega
    have h1 : mult F u = 1 := by
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h00)
      obtain ⟨hv, k⟩ := Finset.mem_filter.1 hv
      obtain ⟨A, a, s⟩ := mem_targets.1 hv
      have := target_private h hT s k; have := one_or_two h hC hT u; omega
    rw [ite_eq_left h1]
    have two : n u ≤ 2 := by
      by_contra hlt
      obtain ⟨p, hp, q, hq, r, hr, n1, n2, n3⟩ := Finset.two_lt_card.1 (by omega : 2 < n u)
      obtain ⟨hp, kp⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq, kq⟩ := Finset.mem_filter.1 hq
      obtain ⟨hr, kr⟩ := Finset.mem_filter.1 hr
      obtain ⟨A, a, s1⟩ := mem_targets.1 hp
      obtain ⟨B, b, s2⟩ := mem_targets.1 hq
      obtain ⟨D, g, s3⟩ := mem_targets.1 hr
      by_cases hu : u ∈ sources x F
      · obtain ⟨C, z, s⟩ := mem_sources.1 hu
        -- two of the three are mates of `u`
        have key : ∀ {A B : Finset V} {a b p q : V}, Source x F A a p → Source x F B b q → p ≠ q → p ∈ C → q ∈ C → False :=
          fun {A B a b p q} s1 s2 n1 k1 k2 =>
            no_common_base h hC hT s1 s2 (fun e => n1 (by subst e; exact s1.target_unique s2)) s.base k1 k2
        rcases s.near p kp.symm with m1 | m1 <;> rcases s.near q kq.symm with m2 | m2 <;> rcases s.near r kr.symm with m3 | m3
        exacts [key s1 s2 n1 m1 m2, key s1 s2 n1 m1 m2, key s1 s3 n2 m1 m3, n3 (m2.trans m3.symm), key s2 s3 n3 m2 m3, n2 (m1.trans m3.symm),
          n1 (m1.trans m2.symm), n1 (m1.trans m2.symm)]
      · have e1 := (pair s1 s2 n1 kp kq).resolve_right fun k => hu k.2
        have e2 := (pair s1 s3 n2 kp kr).resolve_right fun k => hu k.2
        subst e1 e2
        rcases h2 _ a b g _ _ _ s1 s2 s3 with e | e | e
        exacts [tgt s1 s2 n1 rfl e, tgt s1 s3 n2 rfl e, tgt s2 s3 n3 rfl e]
    by_cases h3 : n u = 2
    · obtain ⟨p, q, n1, e⟩ := Finset.card_eq_two.1 h3
      have hp : p ∈ (targets x F).filter fun v => (orthGraph x).Adj v u := by rw [e]; simp
      have hq : q ∈ (targets x F).filter fun v => (orthGraph x).Adj v u := by rw [e]; simp
      obtain ⟨hp, kp⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq, kq⟩ := Finset.mem_filter.1 hq
      obtain ⟨A, a, s1⟩ := mem_targets.1 hp
      obtain ⟨B, b, s2⟩ := mem_targets.1 hq
      rcases pair s1 s2 n1 kp kq with k | k
      · have : Q u := ⟨A, a, b, p, q, tgt s1 s2 n1 k, s1, k ▸ s2, kp, kq⟩
        rw [ite_eq_left this]; omega
      · rw [ite_eq_left (show u ∈ sources x F ∧ Exceptional x F u from ⟨k.2, k.1⟩)]; omega
    · omega
  -- the common neighbours of targets from one source base are counted by the bases with two sources
  have hQ : ((Finset.univ : Finset V).filter Q).card ≤ numDouble x F := by
    choose! f hf using fun u (hu : Q u) => hu
    refine Finset.card_le_card_of_injOn f (fun u hu => ?_) fun u hu u' hu' e => ?_
    · obtain ⟨a, b, v, w, hab, s, s', -⟩ := hf u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨s.base, a, b, v, w, hab, s, s'⟩)
    · obtain ⟨a, b, v, w, hab, s1, s2, k1, k2⟩ := hf u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
      obtain ⟨a', b', v', w', hab', s3, s4, k3, k4⟩ := hf u' (Finset.mem_filter.1 (Finset.mem_coe.1 hu')).2
      rw [← e] at s3 s4
      have hvw : v ≠ w := by rintro rfl; exact hab (targets_distinct h hT s1 s2)
      have e1 := h2 _ a b a' _ _ _ s1 s2 s3
      have e2 := h2 _ a b b' _ _ _ s1 s2 s4
      rcases e1.resolve_left hab with rfl | rfl <;> rcases e2.resolve_left hab with rfl | rfl
      · exact (hab' rfl).elim
      · obtain rfl := s1.target_unique s3; obtain rfl := s2.target_unique s4
        exact common h hvw k1 k2 k3 k4
      · obtain rfl := s2.target_unique s3; obtain rfl := s1.target_unique s4
        exact common h hvw k1 k2 k4 k3
      · exact (hab' rfl).elim
  have h5 := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset V)) => hn u
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter] at h5
  have h6 : ((Finset.univ : Finset V).filter fun u => u ∈ sources x F ∧ Exceptional x F u).card = numExceptional x F := by
    unfold numExceptional; congr 1; ext u; simp
  have h7 : ((Finset.univ : Finset V).filter fun u => mult F u = 1).card = numPrivate F := rfl
  rw [h6, h7] at h5
  have h8 := h5.trans (Nat.add_le_add_left (le_trans (le_of_eq (by congr)) hQ) _)
  omega

/-- No exceptional source if no target is a centre. -/
theorem no_exceptional (h0 : numCentreTargets x F = 0) : numExceptional x F = 0 := by
  unfold numExceptional
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro a - ⟨A, v, w, -, -, hw, h2⟩
  unfold numCentreTargets at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 (mem_targets.2 hw) h2

end SeparatedTargets
