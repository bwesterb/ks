import SecondSphere.Cover

/-! # Seven untouched bases (052h, sections 4 to 6): two groups of one base and one of two; three groups of one -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace SecondSphere
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {B : Finset V}

lemma One.ne_mark (H : Sys G) (K : Spec G x B) {y y' : V} {t t' : Finset V} {R R' : V} (O : One G x B y t R) (O' : One G x B y' t' R') (ne : y ≠ y') : R ≠ R' :=
  fun e => ne (H.uniq K (K.nB O.mR O.tB) O.adj (e ▸ O'.adj) O.yB O'.yB)

/-- **Groups of one, one and two bases, two remaining bases** (sections 4 and 6): at least 32 vertices. -/
theorem Sys.seven_two (H : Sys G) (K : Spec G x B) {y1 y2 b0 : V} (hB : B = {y1, y2, b0}) (h12 : y1 ≠ y2) (h13 : y1 ≠ b0) (h23 : y2 ≠ b0)
    {t1 t2 : Finset V} {R1 R2 : V} (O1 : One G x B y1 t1 R1) (O2 : One G x B y2 t2 R2) (g0 : (grp G x B b0).card = 2) (hr : (Rem G x B).card = 2)
    (hD : (unt G x).card = 7) : 32 ≤ Fintype.card V ∧ 9 ≤ (nb G x).card + k G x := by
  have m0 : b0 ∈ B := by simp [hB]
  obtain ⟨sA, A, sC, C, P⟩ := rem_two_of K hr
  have nAC := H.noAC K O1 P
  have AC := nAC.ne H P.mA
  have R12 := O1.ne_mark H K O2 h12
  have fam : ∀ t ∈ unt G x \ grp G x B b0, Nice G x B sA sC t := fun t ht => by
    obtain ⟨ut, ng⟩ := Finset.mem_sdiff.1 ht
    by_cases e : t = B
    · exact .inl e
    by_cases r : t ∈ Rem G x B
    · exact .inr (.inr (P.all t r))
    · rw [mem_Rem] at r; push Not at r
      obtain ⟨m, hm, b, bB, a⟩ := r ut e
      rw [hB] at bB; simp only [Finset.mem_insert, Finset.mem_singleton] at bB
      rcases bB with rfl | rfl | rfl
      · obtain rfl := O1.only t m hm e a; exact .inr (.inl ⟨_, _, O1⟩)
      · obtain rfl := O2.only t m hm e a; exact .inr (.inl ⟨_, _, O2⟩)
      · exact absurd (mem_grp.2 ⟨ut, e, m, hm, a⟩) ng
  have five : (unt G x \ grp G x B b0).card = 5 := by
    rw [Finset.card_sdiff_of_subset (fun t ht => (mem_grp.1 ht).1), hD, g0]
  have Bfam : B ∈ unt G x \ grp G x B b0 := Finset.mem_sdiff.2 ⟨K.un, fun h => (mem_grp.1 h).2.1 rfl⟩
  have dis : ∀ s ∈ unt G x \ grp G x B b0, ∀ t ∈ unt G x \ grp G x B b0, s ≠ t → Dis G x s t := fun s hs t ht ne => H.nice K O1 P (fam s hs) (fam t ht) ne
  -- only marks of the double group obstruct
  have obs : ∀ {sA A sC C}, RemTwo G x B sA A sC C → ∀ w ∈ sA, w ≠ A → Obs G x B A w → ∃ M T, T ∈ grp G x B b0 ∧ Mark G x M T ∧ G.Adj M b0 ∧ G.Adj M w := by
    intro sA A sC C P w ws wA h
    obtain ⟨b, bB, no, M, T, hM, TB, a, Mw⟩ := H.obs_grp K O1 P ws wA h
    rw [hB] at bB; simp only [Finset.mem_insert, Finset.mem_singleton] at bB
    rcases bB with rfl | rfl | rfl
    · exact absurd O1 (no _ _)
    · exact absurd O2 (no _ _)
    · exact ⟨M, T, mem_grp.2 ⟨hM.un, TB, M, hM, a⟩, hM, a, Mw⟩
  have YB : ∀ y ∈ ({y1, y2} : Finset V), y ∈ B ∧ y ∈ fr G x := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl; exacts [⟨O1.yB, O1.yf⟩, ⟨O2.yB, O2.yf⟩]
  have RA : R1 ≠ A ∧ R1 ≠ C ∧ R2 ≠ A ∧ R2 ≠ C := ⟨(rem_ne O1 P.rA P.mA).symm, (rem_ne O1 P.rC P.mC).symm, (rem_ne O2 P.rA P.mA).symm, (rem_ne O2 P.rC P.mC).symm⟩
  obtain ⟨T2, M2, hM2, T2B, a2, b2⟩ : ∃ t R, Mark G x R t ∧ t ≠ B ∧ G.Adj R b0 ∧ (b0 ∈ fr G x → b0 ∉ t) := by
    by_cases f : b0 ∈ fr G x
    · obtain ⟨t, R, h1, h2, h3, h4⟩ := H.grp_pos K m0 f; exact ⟨t, R, h1, h2, h3, fun _ => h4⟩
    · obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < (grp G x B b0).card by omega)
      obtain ⟨h1, h2, m, h3, h4⟩ := mem_grp.1 ht
      exact ⟨t, m, h3, h2, h4, fun h => absurd h f⟩
  have gT2 : T2 ∈ grp G x B b0 := mem_grp.2 ⟨hM2.un, T2B, M2, hM2, a2⟩
  have notRem : ∀ {s A}, s ∈ Rem G x B → Mark G x A s → ¬G.Adj A b0 := fun hs hA a => (mem_Rem.1 hs).2.2 _ hA b0 m0 a
  have RM : ∀ M, G.Adj M b0 → M ∉ B → R1 ≠ M ∧ R2 ≠ M ∧ M ≠ A ∧ M ≠ C := fun M a nB =>
    ⟨fun e => h13 (H.uniq K nB (e ▸ O1.adj) a O1.yB m0), fun e => h23 (H.uniq K nB (e ▸ O2.adj) a O2.yB m0), fun e => notRem P.rA P.mA (e ▸ a), fun e => notRem P.rC P.mC (e ▸ a)⟩
  have kk := H.q_le_k K.un YB
  rw [Finset.sum_pair h12] at kk
  by_cases one : ∀ t ∈ grp G x B b0, Mark G x M2 t
  · -- one mark: nothing obstructs at `A`
    have q : ∀ {y t R}, One G x B y t R → 2 ≤ (qs G x y).card := fun O => two_free H P.mA fun w ws wA => (H.next K O P ws wA).resolve_left fun h => by
      obtain ⟨M, T, gT, hM, a, Mw⟩ := obs P w ws wA h
      obtain rfl := H.mark hM (one T gT)
      refine H.cover K (C := C) m0 a one (RM M a (K.nB hM2 T2B)).2.2.2.symm (notRem P.rC P.mC) fun T hT m hm => ?_
      rcases P.all T hT with rfl | rfl
      · obtain rfl := H.mark hm P.mA; exact .inl ⟨w, ws, wA, Mw⟩
      · exact .inr (H.mark hm P.mC)
    have q1 := q O1
    have q2 := q O2
    obtain ⟨r1, r2, r3, r4⟩ := RM M2 a2 (K.nB hM2 T2B)
    have cM : ({R1, R2, M2, A, C} : Finset V).card = 5 := by simp [Finset.card_insert_of_notMem, R12, RA, AC, r1, r2, r3, r4]
    have hM' : ∀ m ∈ ({R1, R2, M2, A, C} : Finset V), ∃ t, Mark G x m t := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl | rfl | rfl); exacts [⟨_, O1.mR⟩, ⟨_, O2.mR⟩, ⟨_, hM2⟩, ⟨_, P.mA⟩, ⟨_, P.mC⟩]
    have fc := H.fr_card (B := B) _ (Finset.sdiff_subset) dis
    rcases s_or_f K.un m0 with hs | hf
    · -- case 2: `b0 = h'`
      have mb : Mark G x b0 B := ⟨K.un, hs, m0⟩
      have nb : ∀ {M t}, Mark G x M t → t ≠ B → M ≠ b0 := fun h tB e => K.nB h tB (e ▸ m0)
      have tot := H.total K.un YB {R1, R2, b0} (insert b0 {R1, R2, M2, A, C})
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl)
            exacts [⟨_, O1.yB, O1.yf, O1.adj⟩, ⟨_, O2.yB, O2.yf, O2.adj⟩, ⟨y1, O1.yB, O1.yf, unt_adj K.un m0 O1.yB h13.symm⟩])
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl); exacts [⟨_, O1.mR⟩, ⟨_, O2.mR⟩, ⟨_, mb⟩])
        (fun m hm => by rcases Finset.mem_insert.1 hm with rfl | hm; exacts [⟨_, mb⟩, hM' m hm])
      have c6 : (insert b0 ({R1, R2, M2, A, C} : Finset V)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by
          simp [(nb O1.mR O1.tB).symm, (nb O2.mR O2.tB).symm, (nb hM2 T2B).symm, (nb P.mA (mem_Rem.1 P.rA).2.1).symm, (nb P.mC (mem_Rem.1 P.rC).2.1).symm]), cM]
      rw [c6, show ({R1, R2, b0} : Finset V).card = 3 by simp [Finset.card_insert_of_notMem, R12, nb O1.mR O1.tB, nb O2.mR O2.tB], Finset.sum_pair h12] at tot
      constructor <;> omega
    · have fB : ∀ b ∈ B, b ∈ fr G x := by
        rw [hB]; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro b (rfl | rfl | rfl); exacts [O1.yf, O2.yf, hf]
      have tot := H.total K.un YB {R1, R2, M2} {R1, R2, M2, A, C}
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl)
            exacts [⟨_, O1.yB, O1.yf, O1.adj⟩, ⟨_, O2.yB, O2.yf, O2.adj⟩, ⟨b0, m0, hf, a2⟩])
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl); exacts [⟨_, O1.mR⟩, ⟨_, O2.mR⟩, ⟨_, hM2⟩]) hM'
      rw [cM, show ({R1, R2, M2} : Finset V).card = 3 by simp [Finset.card_insert_of_notMem, R12, r1, r2], Finset.sum_pair h12] at tot
      have := fc.2 Bfam fB
      constructor <;> omega
  · -- two marks
    push Not at one
    obtain ⟨T1, gT1, nM⟩ := one
    obtain ⟨uT1, T1B, M1, hM1, a1⟩ := mem_grp.1 gT1
    have MM : M1 ≠ M2 := fun e => nM (e ▸ hM1)
    have hf : b0 ∈ fr G x := (s_or_f K.un m0).resolve_left fun hs => MM (matching H.h4 H.nr hs hM1.s hM2.s a1.symm a2.symm)
    have b2 := b2 hf
    have TT : T1 ≠ T2 := fun e => MM (H.mark hM1 (e ▸ hM2))
    have gE : ∀ T ∈ grp G x B b0, T = T1 ∨ T = T2 := fun T hT => by
      have := Finset.eq_of_subset_of_card_le (show {T1, T2} ⊆ grp G x B b0 by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by rw [Finset.card_pair TT]; omega)
      rw [← this] at hT; simpa using hT
    have fB : ∀ b ∈ B, b ∈ fr G x := by
      rw [hB]; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro b (rfl | rfl | rfl); exacts [O1.yf, O2.yf, hf]
    -- one alternative of `A` and one of `C` can only be blocked by free edges
    have free : ∀ {sA A sC C}, RemTwo G x B sA A sC C → ∃ w ∈ sA, w ≠ A ∧ Touch G x y1 w ∧ Touch G x y2 w := by
      intro sA A sC C P
      obtain ⟨w, ws, wA, no⟩ := H.unobstructed (B := B) (c := b0) P.mA fun w ws wA h => by
        obtain ⟨M, T, gT, hM, a, Mw⟩ := obs P w ws wA h
        exact ⟨M, hM.s, fun e => (mem_Rem.1 P.rA).2.2 A P.mA b0 m0 (e ▸ a), a.symm, Mw⟩
      exact ⟨w, ws, wA, (H.next K O1 P ws wA).resolve_left no, (H.next K O2 P ws wA).resolve_left no⟩
    obtain ⟨w, ws, wA, w1, w2⟩ := free P
    obtain ⟨w', ws', wA', w1', w2'⟩ := free P.symm
    have q3 := H.q_three K.un O1.yB O2.yB h12 (fun e => by subst e; exact nAC w (H.rest P.mA ws wA).2.symm (H.rest P.mC ws' wA').2.symm) w1 w1' w2 w2'
    obtain ⟨r1, r2, r3, r4⟩ := RM M2 a2 (K.nB hM2 T2B)
    obtain ⟨r1', r2', r3', r4'⟩ := RM M1 a1 (K.nB hM1 T1B)
    -- one more farther vertex
    obtain ⟨e, ef, eT, en⟩ : ∃ e ∈ fr G x, (e ∈ T1 ∨ e ∈ T2) ∧ ∀ t ∈ unt G x \ grp G x B b0, e ∉ t := by
      by_contra hn
      push Not at hn
      have loc : ∀ {M T}, Mark G x M T → T ≠ B → G.Adj M b0 → ∀ z ∈ T, z ≠ M → (∃ t ∈ unt G x \ grp G x B b0, z ∈ t) → z = b0 ∨ z ∈ sA ∨ z ∈ sC := by
        rintro M T hM TB a z zT zM ⟨t, ht, zt⟩
        have hz := H.rest hM zT zM
        rcases fam t ht with rfl | ⟨y, R, O⟩ | rfl | rfl
        · exact .inl (H.uniq K (K.nB hM TB) hz.2 a zt m0)
        · by_cases e : y = b0
          · subst e; exact absurd (mem_grp.2 ⟨O.mR.un, O.tB, R, O.mR, O.adj⟩) (Finset.mem_sdiff.1 ht).2
          · exact (H.dis_grp K hM O.mR TB O.tB m0 O.yB (Ne.symm e) a O.adj z hz.1 zT zt).elim
        · exact .inr (.inl zt)
        · exact .inr (.inr zt)
      -- a remaining base meets at most one of the two, and in at most one vertex
      have meet : ∀ {s A}, s ∈ Rem G x B → Mark G x A s → ∀ z z', z ∈ T1 → z ≠ M1 → z' ∈ T2 → z' ≠ M2 → z ∈ s → z' ∈ s → False := by
        intro s A hs hA z z' zT zM zT' zM' zs zs'
        have hz := H.rest hM1 zT zM
        have hz' := H.rest hM2 zT' zM'
        have two : ∀ {M T}, Mark G x M T → G.Adj M b0 → ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj M u → G.Adj M v → False := fun hM a u us v vs uv h h' =>
          (mem_Rem.1 hs).2.2 A hA b0 m0 (H.mark ⟨hA.un, hM.s, H.two hA.un us vs uv h h'⟩ hA ▸ a)
        by_cases e : z = z'
        · subst e
          exact b2 (H.sq hz.2 hz'.2 a1 a2 MM ▸ zT')
        · exact H.path3 hM1.s hM2.s hz.1 hz'.1 MM hz.2 (unt_adj hA.un zs zs' e) hz'.2.symm (fun h => two hM1 a1 z zs z' zs' e hz.2 h)
            (fun h => two hM2 a2 z zs z' zs' e h hz'.2) a1.symm a2.symm
      have once : ∀ {s A}, s ∈ Rem G x B → Mark G x A s → ∀ {T M}, T ∈ grp G x B b0 → Mark G x M T → ∀ z z', z ∈ T → z' ∈ T → z ≠ z' → z ∈ s → z' ∈ s → False := by
        intro s A hs hA T M hT hM z z' zT zT' ne zs zs'
        obtain rfl := H.same hM.un hA.un ne zT zT' zs zs'
        obtain ⟨-, -, m, hm, a⟩ := mem_grp.1 hT
        exact (mem_Rem.1 hs).2.2 m hm b0 m0 a
      obtain ⟨u, v, uv, uT, vT, uM, vM, -⟩ := hM2.others
      have lu := (loc hM2 T2B a2 u uT uM (hn u (H.rest hM2 uT uM).1 (.inr uT))).resolve_left fun e => b2 (e ▸ uT)
      have lv := (loc hM2 T2B a2 v vT vM (hn v (H.rest hM2 vT vM).1 (.inr vT))).resolve_left fun e => b2 (e ▸ vT)
      obtain ⟨p, p', pp, pT, pT', pM, pM', -⟩ := hM1.others
      obtain ⟨z, zT, zM, zb⟩ : ∃ z ∈ T1, z ≠ M1 ∧ z ≠ b0 := by
        by_cases e : p = b0
        · exact ⟨p', pT', pM', fun e' => pp (e.trans e'.symm)⟩
        · exact ⟨p, pT, pM, e⟩
      have lz := (loc hM1 T1B a1 z zT zM (hn z (H.rest hM1 zT zM).1 (.inl zT))).resolve_left zb
      rcases lu with hu | hu <;> rcases lv with hv | hv
      · exact once P.rA P.mA gT2 hM2 u v uT vT uv hu hv
      · rcases lz with h | h
        · exact meet P.rA P.mA z u zT zM uT uM h hu
        · exact meet P.rC P.mC z v zT zM vT vM h hv
      · rcases lz with h | h
        · exact meet P.rA P.mA z v zT zM vT vM h hv
        · exact meet P.rC P.mC z u zT zM uT uM h hu
      · exact once P.rC P.mC gT2 hM2 u v uT vT uv hu hv
    have fc := (H.fr_card' (B := B) _ (Finset.sdiff_subset) dis {e} (by simpa using ef) (by simpa using en)).2 Bfam fB
    have tot := H.total K.un YB {R1, R2, M1, M2} {R1, R2, M1, M2, A, C}
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl | rfl)
          exacts [⟨_, O1.yB, O1.yf, O1.adj⟩, ⟨_, O2.yB, O2.yf, O2.adj⟩, ⟨b0, m0, hf, a1⟩, ⟨b0, m0, hf, a2⟩])
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl | rfl); exacts [⟨_, O1.mR⟩, ⟨_, O2.mR⟩, ⟨_, hM1⟩, ⟨_, hM2⟩])
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl | rfl | rfl | rfl)
          exacts [⟨_, O1.mR⟩, ⟨_, O2.mR⟩, ⟨_, hM1⟩, ⟨_, hM2⟩, ⟨_, P.mA⟩, ⟨_, P.mC⟩])
    rw [show ({R1, R2, M1, M2, A, C} : Finset V).card = 6 by simp [Finset.card_insert_of_notMem, R12, RA, AC, r1, r2, r3, r4, r1', r2', r3', r4', MM],
      show ({R1, R2, M1, M2} : Finset V).card = 4 by simp [Finset.card_insert_of_notMem, R12, r1, r2, r1', r2', MM], Finset.sum_pair h12] at tot
    rw [five, Finset.card_singleton] at fc
    constructor <;> omega

end SecondSphere
