import SecondSphere.Seven

/-! # Seven untouched bases, three choices, three groups of one base (052h, section 6, `N = 3`) -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace SecondSphere
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {B : Finset V}

section
variable (H : Sys G) (K : Spec G x B) (fB : ∀ b ∈ B, b ∈ fr G x) (ones : ∀ y ∈ B, ∃ t R, One G x B y t R)
include H K fB ones

/-- **A mark that blocks at every group, without a common neighbour with the other remaining marks**: two free edges at each choice. -/
lemma Sys.lone_six {sA : Finset V} {A : V} (rA : sA ∈ Rem G x B) (mA : Mark G x A sA) (n : ∀ s ∈ Rem G x B, ∀ C, Mark G x C s → s ≠ sA → NoCN G A C)
    (bl : ∀ y t R, One G x B y t R → Blk G A sA R t) : 6 ≤ ∑ y ∈ B, (qs G x y).card := by
  have := Finset.card_nsmul_le_sum B (fun y => (qs G x y).card) 2 fun y hy => by
    obtain ⟨t, R, O⟩ := ones y hy
    refine two_free H mA fun w ws wA => H.lone K O rA mA n (bl y t R O) ws wA fun h => ?_
    obtain ⟨b, bB, M, T, hM, TB, a, -, -, no⟩ := H.lone_obs K rA mA n ws wA h
    obtain ⟨t', R', O'⟩ := ones b bB
    obtain rfl := O'.only T M hM TB a
    exact no R' O' (bl b T R' O')
  rwa [(mem_bases.1 (mem_unt.1 K.un).1).card_eq] at this

/-- The count (5): five free edges give at least 33 vertices. -/
lemma Sys.count_five {A C : V} {sA sC : Finset V} (rA : sA ∈ Rem G x B) (mA : Mark G x A sA) (rC : sC ∈ Rem G x B) (mC : Mark G x C sC) (AC : A ≠ C)
    (hr : (Rem G x B).card = 3) (hD : (unt G x).card = 7) (q : 5 ≤ ∑ y ∈ B, (qs G x y).card) : 33 ≤ Fintype.card V ∧ 9 ≤ (nb G x).card + k G x := by
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < B.card by rw [(mem_bases.1 (mem_unt.1 K.un).1).card_eq]; norm_num)
  obtain ⟨b1, b2, hB, h12, h13, h23⟩ := triple K.un hb
  have m1 : b1 ∈ B := by simp [hB]
  have m2 : b2 ∈ B := by simp [hB]
  obtain ⟨t1, R1, O1⟩ := ones b1 m1
  obtain ⟨t2, R2, O2⟩ := ones b2 m2
  obtain ⟨t3, R3, O3⟩ := ones b hb
  have R12 := O1.ne_mark H K O2 h12
  have R13 := O1.ne_mark H K O3 h13
  have R23 := O2.ne_mark H K O3 h23
  have cls : ∀ t ∈ unt G x \ Rem G x B, t = B ∨ ∃ y R, One G x B y t R := fun t ht => by
    obtain ⟨ut, ng⟩ := Finset.mem_sdiff.1 ht
    by_cases e : t = B
    · exact .inl e
    rw [mem_Rem] at ng; push Not at ng
    obtain ⟨m, hm, b, bB, a⟩ := ng ut e
    obtain ⟨t', R', O'⟩ := ones b bB
    obtain rfl := O'.only t m hm e a
    exact .inr ⟨b, R', O'⟩
  have fc := (H.fr_card (B := B) (unt G x \ Rem G x B) Finset.sdiff_subset fun s hs t ht ne => by
    rcases cls s hs with rfl | ⟨y, R, O⟩ <;> rcases cls t ht with rfl | ⟨y', R', O'⟩
    · exact absurd rfl ne
    · exact H.dis_B K O'
    · exact (H.dis_B K O).symm
    · refine H.dis_grp K O.mR O'.mR O.tB O'.tB O.yB O'.yB (fun e => ne ?_) O.adj O'.adj
      subst e; exact O'.only s R O.mR O.tB O.adj).2 (Finset.mem_sdiff.2 ⟨K.un, fun h => (mem_Rem.1 h).2.1 rfl⟩) fB
  rw [Finset.card_sdiff_of_subset (fun t ht => (mem_Rem.1 ht).1), hD, hr] at fc
  have cM : ({R1, R2, R3, A, C} : Finset V).card = 5 := by
    simp [Finset.card_insert_of_notMem, R12, R13, R23, AC, (rem_ne O1 rA mA).symm, (rem_ne O1 rC mC).symm, (rem_ne O2 rA mA).symm, (rem_ne O2 rC mC).symm,
      (rem_ne O3 rA mA).symm, (rem_ne O3 rC mC).symm]
  have cG : ({R1, R2, R3} : Finset V).card = 3 := by simp [Finset.card_insert_of_notMem, R12, R13, R23]
  have tot := H.total K.un (Y := B) (fun y hy => ⟨hy, fB y hy⟩) {R1, R2, R3} {R1, R2, R3, A, C}
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl); exacts [⟨_, m1, fB _ m1, O1.adj⟩, ⟨_, m2, fB _ m2, O2.adj⟩, ⟨_, hb, fB _ hb, O3.adj⟩])
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl); exacts [⟨_, O1.mR⟩, ⟨_, O2.mR⟩, ⟨_, O3.mR⟩])
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl | rfl | rfl); exacts [⟨_, O1.mR⟩, ⟨_, O2.mR⟩, ⟨_, O3.mR⟩, ⟨_, mA⟩, ⟨_, mC⟩])
  have kk := H.q_le_k K.un (Y := B) (fun y hy => ⟨hy, fB y hy⟩)
  rw [cM, cG] at tot
  constructor <;> omega

/-- **One repeated pair**: `A`, `C` block opposite alternatives in all three groups, the third remaining mark `E` has common neighbours with both. -/
lemma Sys.repeated {sA sC sE : Finset V} {A C E : V} (rA : sA ∈ Rem G x B) (mA : Mark G x A sA) (rC : sC ∈ Rem G x B) (mC : Mark G x C sC) (mE : Mark G x E sE)
    (all : ∀ s ∈ Rem G x B, s = sA ∨ s = sC ∨ s = sE) (n : NoCN G A C) (nA : ¬NoCN G E A) (nC : ¬NoCN G E C)
    (bl : ∀ y t R, One G x B y t R → Blk G A sA R t ∧ Blk G C sC R t) : 5 ≤ ∑ y ∈ B, (qs G x y).card := by
  -- the same for `A` and for `C`
  have side : ∀ {sA sC A C}, sA ∈ Rem G x B → Mark G x A sA → sC ∈ Rem G x B → Mark G x C sC → (∀ s ∈ Rem G x B, s = sA ∨ s = sC ∨ s = sE) → NoCN G A C → ¬NoCN G E A → ¬NoCN G E C →
      (∀ y t R, One G x B y t R → Blk G A sA R t ∧ Blk G C sC R t) → ∃ w ∈ sA, w ≠ A ∧ ∀ y ∈ B, Touch G x y w := by
    intro sA sC A C rA mA rC mC all n nA nC bl
    have EA : E ≠ A := fun e => nC (e ▸ n)
    obtain ⟨c, cE⟩ : ∃ c, G.Adj c E := by obtain ⟨u, v, -, ut, -, uE, -⟩ := mE.others; exact ⟨u, (H.rest mE ut uE).2.symm⟩
    -- only `E` obstructs
    have ob : ∀ w ∈ sA, w ≠ A → Obs G x B A w → G.Adj E w := by
      rintro w ws wA ⟨M, T, hM, TB, MA, Mw⟩
      have Aw := (H.rest mA ws wA).2
      by_cases r : T ∈ Rem G x B
      · rcases all T r with rfl | rfl | rfl
        · exact absurd (H.mark hM mA) MA
        · obtain rfl := H.mark hM mC; exact (n w Aw.symm Mw.symm).elim
        · exact H.mark hM mE ▸ Mw
      · rw [mem_Rem] at r; push Not at r
        obtain ⟨m, hm, b, bB, a⟩ := r hM.un TB
        obtain rfl := H.mark hm hM
        obtain ⟨t', R', O'⟩ := ones b bB
        obtain rfl := O'.only T m hM TB a
        obtain rfl := H.mark hM O'.mR
        exact (H.blk_eq O' rA mA (bl b T m O').1 Mw Aw ws).elim
    obtain ⟨w, ws, wA, no⟩ := H.unobstructed (B := B) (c := c) mA fun w ws wA h => ⟨E, mE.s, EA, cE, ob w ws wA h⟩
    refine ⟨w, ws, wA, fun y hy => ?_⟩
    obtain ⟨t, R, O⟩ := ones y hy
    obtain ⟨⟨u, ut, uR, a, us⟩, ⟨v, vt, vR, b, vs⟩⟩ := bl y t R O
    have uv : u ≠ v := fun e => n u a.symm (e ▸ b.symm)
    refine (H.step2 K O ut uR rA mA a us (fun s' A' hs' hA' a' us' => ?_) ws wA).resolve_left no
    rcases all s' hs' with rfl | rfl | rfl
    · rfl
    · obtain rfl := H.mark hA' mC; exact (n u a.symm a'.symm).elim
    · obtain rfl := H.mark hA' mE
      exact (nC fun c h h' => H.opp O hs' mE rC mC ut vt uR vR uv a' b h h').elim
  obtain ⟨w, ws, wA, tw⟩ := side rA mA rC mC all n nA nC bl
  obtain ⟨w', ws', wC, tw'⟩ := side rC mC rA mA (fun s h => by have := all s h; tauto) n.symm nC nA fun y t R O => (bl y t R O).symm
  have ww : w ≠ w' := by rintro rfl; exact n w (H.rest mA ws wA).2.symm (H.rest mC ws' wC).2.symm
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < B.card by rw [(mem_bases.1 (mem_unt.1 K.un).1).card_eq]; norm_num)
  obtain ⟨b1, b2, hB, h12, h13, h23⟩ := triple K.un hb
  have m1 : b1 ∈ B := by simp [hB]
  have m2 : b2 ∈ B := by simp [hB]
  have q12 := H.q_three K.un m1 m2 h12 ww (tw _ m1) (tw' _ m1) (tw _ m2) (tw' _ m2)
  have q13 := H.q_three K.un m1 hb h13 ww (tw _ m1) (tw' _ m1) (tw _ hb) (tw' _ hb)
  have q23 := H.q_three K.un m2 hb h23 ww (tw _ m2) (tw' _ m2) (tw _ hb) (tw' _ hb)
  rw [hB, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  omega

/-- **Three different pairs**: at least 34 vertices (stated with 33). -/
lemma Sys.different {s1 s2 s3 : Finset V} {A1 A2 A3 : V} (r1 : s1 ∈ Rem G x B) (h1 : Mark G x A1 s1) (r2 : s2 ∈ Rem G x B) (h2 : Mark G x A2 s2) (r3 : s3 ∈ Rem G x B)
    (h3 : Mark G x A3 s3) (all : ∀ s ∈ Rem G x B, s = s1 ∨ s = s2 ∨ s = s3) (n12 : NoCN G A1 A2) (n13 : NoCN G A1 A3) (n23 : NoCN G A2 A3) (hD : (unt G x).card = 7)
    (two : ∀ y t R, One G x B y t R → ∃ s ∈ Rem G x B, ∃ A, Mark G x A s ∧ Blk G A s R t ∧ ∃ c, ∀ y' t' R', One G x B y' t' R' → ¬Blk G A s R' t' → G.Adj c R') :
    33 ≤ Fintype.card V ∧ 9 ≤ (nb G x).card + k G x := by
  -- no two of the marks have a common neighbour
  have nn : ∀ s ∈ Rem G x B, ∀ s' ∈ Rem G x B, ∀ A C, Mark G x A s → Mark G x C s' → s ≠ s' → NoCN G A C := by
    intro s hs s' hs' A C hA hC ne
    rcases all s hs with rfl | rfl | rfl <;> rcases all s' hs' with rfl | rfl | rfl
    · exact absurd rfl ne
    · rw [H.mark hA h1, H.mark hC h2]; exact n12
    · rw [H.mark hA h1, H.mark hC h3]; exact n13
    · rw [H.mark hA h2, H.mark hC h1]; exact n12.symm
    · exact absurd rfl ne
    · rw [H.mark hA h2, H.mark hC h3]; exact n23
    · rw [H.mark hA h3, H.mark hC h1]; exact n13.symm
    · rw [H.mark hA h3, H.mark hC h2]; exact n23.symm
    · exact absurd rfl ne
  have q1 : ∀ y ∈ B, 1 ≤ (qs G x y).card := fun y hy => by
    obtain ⟨t, R, O⟩ := ones y hy
    obtain ⟨s, hs, A, hA, bl, c, hc⟩ := two y t R O
    have n := fun s' hs' C hC (e : s' ≠ s) => nn s hs s' hs' A C hA hC e.symm
    obtain ⟨w, ws, wA, no⟩ := H.unobstructed (B := B) (c := c) hA fun w ws wA h => by
      obtain ⟨b, bB, M, T, hM, TB, a, Mw, MA, no⟩ := H.lone_obs K hs hA n ws wA h
      obtain ⟨t', R', O'⟩ := ones b bB
      obtain rfl := O'.only T M hM TB a
      obtain rfl := H.mark hM O'.mR
      exact ⟨M, hM.s, MA, hc b T M O' (no M O'), Mw⟩
    exact (H.lone K O hs hA n bl ws wA no).pos
  have q3 : 3 ≤ ∑ y ∈ B, (qs G x y).card := by
    have := Finset.card_nsmul_le_sum B (fun y => (qs G x y).card) 1 q1
    rwa [(mem_bases.1 (mem_unt.1 K.un).1).card_eq] at this
  have cls : ∀ t ∈ unt G x, t = B ∨ (∃ y R, One G x B y t R) ∨ t ∈ Rem G x B := fun t ut => by
    by_cases e : t = B
    · exact .inl e
    by_cases r : t ∈ Rem G x B
    · exact .inr (.inr r)
    rw [mem_Rem] at r; push Not at r
    obtain ⟨m, hm, b, bB, a⟩ := r ut e
    obtain ⟨t', R', O'⟩ := ones b bB
    obtain rfl := O'.only t m hm e a
    exact .inr (.inl ⟨b, R', O'⟩)
  -- a remaining base meets no single base: another mark blocks at the common vertex
  have dr : ∀ {y t R s}, One G x B y t R → s ∈ Rem G x B → Dis G x t s := by
    intro y t R s O hs z zf zt zs
    obtain ⟨A, hA⟩ := K.mkd s (mem_Rem.1 hs).1 (mem_Rem.1 hs).2.1
    obtain ⟨s', C, hs', hC, a, zs'⟩ := H.blocker K O zt (sf O.mR.s zf).symm
    exact nn s hs s' hs' A C hA hC (fun e => zs' (e ▸ zs)) z (H.rest hA zs (sf hA.s zf).symm).2.symm a.symm
  have fc := (H.fr_card (B := B) (unt G x) (fun _ h => h) fun s hs t ht ne => by
    rcases cls s hs with rfl | ⟨y, R, O⟩ | r <;> rcases cls t ht with rfl | ⟨y', R', O'⟩ | r'
    · exact absurd rfl ne
    · exact H.dis_B K O'
    · obtain ⟨A, hA⟩ := K.mkd t ht ne.symm; exact H.dis_rem r' hA
    · exact (H.dis_B K O).symm
    · refine H.dis_grp K O.mR O'.mR O.tB O'.tB O.yB O'.yB (fun e => ne ?_) O.adj O'.adj
      subst e; exact O'.only s R O.mR O.tB O.adj
    · exact dr O r'
    · obtain ⟨A, hA⟩ := K.mkd s hs ne; exact (H.dis_rem r hA).symm
    · exact (dr O' r).symm
    · obtain ⟨A, hA⟩ := K.mkd s hs (mem_Rem.1 r).2.1
      obtain ⟨C, hC⟩ := K.mkd t ht (mem_Rem.1 r').2.1
      exact H.dis_no hA hC (nn s r t r' A C hA hC ne)).2 K.un fB
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < B.card by rw [(mem_bases.1 (mem_unt.1 K.un).1).card_eq]; norm_num)
  obtain ⟨b1, b2, hB, h12, h13, h23⟩ := triple K.un hb
  have m1 : b1 ∈ B := by simp [hB]
  have m2 : b2 ∈ B := by simp [hB]
  obtain ⟨t1, R1, O1⟩ := ones b1 m1
  obtain ⟨t2, R2, O2⟩ := ones b2 m2
  obtain ⟨t3, R3, O3⟩ := ones b hb
  have R12 := O1.ne_mark H K O2 h12
  have R13 := O1.ne_mark H K O3 h13
  have R23 := O2.ne_mark H K O3 h23
  have cM : ({R1, R2, R3, A1, A2, A3} : Finset V).card = 6 := by
    simp [Finset.card_insert_of_notMem, R12, R13, R23, n12.ne H h1, n13.ne H h1, n23.ne H h2, (rem_ne O1 r1 h1).symm, (rem_ne O1 r2 h2).symm, (rem_ne O1 r3 h3).symm,
      (rem_ne O2 r1 h1).symm, (rem_ne O2 r2 h2).symm, (rem_ne O2 r3 h3).symm, (rem_ne O3 r1 h1).symm, (rem_ne O3 r2 h2).symm, (rem_ne O3 r3 h3).symm]
  have cG : ({R1, R2, R3} : Finset V).card = 3 := by simp [Finset.card_insert_of_notMem, R12, R13, R23]
  have tot := H.total K.un (Y := B) (fun y hy => ⟨hy, fB y hy⟩) {R1, R2, R3} {R1, R2, R3, A1, A2, A3}
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl); exacts [⟨_, m1, fB _ m1, O1.adj⟩, ⟨_, m2, fB _ m2, O2.adj⟩, ⟨_, hb, fB _ hb, O3.adj⟩])
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl); exacts [⟨_, O1.mR⟩, ⟨_, O2.mR⟩, ⟨_, O3.mR⟩])
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl | rfl | rfl | rfl)
        exacts [⟨_, O1.mR⟩, ⟨_, O2.mR⟩, ⟨_, O3.mR⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩])
  have kk := H.q_le_k K.un (Y := B) (fun y hy => ⟨hy, fB y hy⟩)
  rw [cM, cG] at tot
  constructor <;> omega

/-- **Three groups of one base, three remaining bases** (section 6, `N = 3`): at least 33 vertices. -/
theorem Sys.seven_three (hr : (Rem G x B).card = 3) (hD : (unt G x).card = 7) : 33 ≤ Fintype.card V ∧ 9 ≤ (nb G x).card + k G x := by
  obtain ⟨s1, s2, s3, e12, e13, e23, eR⟩ := Finset.card_eq_three.1 hr
  have all : ∀ s ∈ Rem G x B, s = s1 ∨ s = s2 ∨ s = s3 := fun s hs => by rw [eR] at hs; simpa using hs
  have r1 : s1 ∈ Rem G x B := by simp [eR]
  have r2 : s2 ∈ Rem G x B := by simp [eR]
  have r3 : s3 ∈ Rem G x B := by simp [eR]
  obtain ⟨A1, h1⟩ := K.mkd s1 (mem_Rem.1 r1).1 (mem_Rem.1 r1).2.1
  obtain ⟨A2, h2⟩ := K.mkd s2 (mem_Rem.1 r2).1 (mem_Rem.1 r2).2.1
  obtain ⟨A3, h3⟩ := K.mkd s3 (mem_Rem.1 r3).1 (mem_Rem.1 r3).2.1
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < B.card by rw [(mem_bases.1 (mem_unt.1 K.un).1).card_eq]; norm_num)
  obtain ⟨b1, b2, hB, h12, h13, h23⟩ := triple K.un hb
  have m1 : b1 ∈ B := by simp [hB]
  have m2 : b2 ∈ B := by simp [hB]
  obtain ⟨t1, R1, O1⟩ := ones b1 m1
  obtain ⟨t2, R2, O2⟩ := ones b2 m2
  obtain ⟨t3, R3, O3⟩ := ones b hb
  -- every single base is one of the three
  have each : ∀ (P : V → Finset V → Prop), P R1 t1 → P R2 t2 → P R3 t3 → ∀ y t R, One G x B y t R → P R t := by
    intro P p1 p2 p3 y t R O
    have hy := O.yB
    rw [hB] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · obtain rfl := O1.only t R O.mR O.tB O.adj; exact H.mark O1.mR O.mR ▸ p1
    · obtain rfl := O2.only t R O.mR O.tB O.adj; exact H.mark O2.mR O.mR ▸ p2
    · obtain rfl := O3.only t R O.mR O.tB O.adj; exact H.mark O3.mR O.mR ▸ p3
  -- a lone blocker `A` of `s`; `s'`, `s''` the other two
  have L : ∀ {s s' s'' A C E}, s ∈ Rem G x B → Mark G x A s → s' ∈ Rem G x B → Mark G x C s' → Mark G x E s'' → (∀ z ∈ Rem G x B, z = s ∨ z = s' ∨ z = s'') → NoCN G A C → NoCN G A E →
      Blk G A s R1 t1 → Blk G A s R2 t2 → Blk G A s R3 t3 → 33 ≤ Fintype.card V ∧ 9 ≤ (nb G x).card + k G x := by
    intro s s' s'' A C E hs hA hs' hC hE all n n' p1 p2 p3
    refine H.count_five K fB ones hs hA hs' hC (n.ne H hA) hr hD (le_trans (by norm_num) (H.lone_six K fB ones hs hA (fun z hz D hD e => ?_) (each _ p1 p2 p3)))
    rcases all z hz with rfl | rfl | rfl
    · exact absurd rfl e
    · exact H.mark hC hD ▸ n
    · exact H.mark hE hD ▸ n'
  -- the same pair everywhere
  have P : ∀ {s s' s'' A C E}, s ∈ Rem G x B → Mark G x A s → s' ∈ Rem G x B → Mark G x C s' → Mark G x E s'' → (∀ z ∈ Rem G x B, z = s ∨ z = s' ∨ z = s'') → NoCN G A C →
      (Blk G A s R1 t1 ∧ Blk G C s' R1 t1) → (Blk G A s R2 t2 ∧ Blk G C s' R2 t2) → (Blk G A s R3 t3 ∧ Blk G C s' R3 t3) → 33 ≤ Fintype.card V ∧ 9 ≤ (nb G x).card + k G x := by
    intro s s' s'' A C E hs hA hs' hC hE all n p1 p2 p3
    by_cases nA : NoCN G E A
    · exact L hs hA hs' hC hE all n nA.symm p1.1 p2.1 p3.1
    by_cases nC : NoCN G E C
    · exact L hs' hC hs hA hE (fun z hz => by have := all z hz; tauto) n.symm nC.symm p1.2 p2.2 p3.2
    exact H.count_five K fB ones hs hA hs' hC (n.ne H hA) hr hD (H.repeated K fB ones hs hA hs' hC hE all n nA nC
      (each (fun R t => Blk G A s R t ∧ Blk G C s' R t) p1 p2 p3))
  -- three different pairs: each mark misses at most one group
  have D : NoCN G A1 A2 → NoCN G A1 A3 → NoCN G A2 A3 →
      (∀ y t R, One G x B y t R → ∃ s ∈ Rem G x B, ∃ A, Mark G x A s ∧ Blk G A s R t ∧ ∃ c, ∀ y' t' R', One G x B y' t' R' → ¬Blk G A s R' t' → G.Adj c R') → 33 ≤ Fintype.card V ∧ 9 ≤ (nb G x).card + k G x :=
    fun n12 n13 n23 two => (H.different K fB ones r1 h1 r2 h2 r3 h3 all n12 n13 n23 hD two)
  have all' : ∀ z ∈ Rem G x B, z = s1 ∨ z = s3 ∨ z = s2 := fun z hz => by have := all z hz; tauto
  have all2 : ∀ z ∈ Rem G x B, z = s2 ∨ z = s1 ∨ z = s3 := fun z hz => by have := all z hz; tauto
  have all3 : ∀ z ∈ Rem G x B, z = s3 ∨ z = s1 ∨ z = s2 := fun z hz => by have := all z hz; tauto
  have all4 : ∀ z ∈ Rem G x B, z = s2 ∨ z = s3 ∨ z = s1 := fun z hz => by have := all z hz; tauto
  -- in the last pattern: a mark that blocks at two of the groups misses only the third
  have miss : ∀ {s A Ra ta Rb tb Rc tc c}, (∀ (P : V → Finset V → Prop), P Ra ta → P Rb tb → P Rc tc → ∀ y t R, One G x B y t R → P R t) → Blk G A s Ra ta → Blk G A s Rb tb → G.Adj c Rc →
      ∀ y' t' R', One G x B y' t' R' → ¬Blk G A s R' t' → G.Adj c R' := fun ea p q a =>
    ea (fun R t => ¬Blk G _ _ R t → G.Adj _ R) (fun h => absurd p h) (fun h => absurd q h) (fun _ => a)
  have e132 : ∀ (P : V → Finset V → Prop), P R1 t1 → P R3 t3 → P R2 t2 → ∀ y t R, One G x B y t R → P R t := fun P a b c => each P a c b
  have e231 : ∀ (P : V → Finset V → Prop), P R2 t2 → P R3 t3 → P R1 t1 → ∀ y t R, One G x B y t R → P R t := fun P a b c => each P c a b
  -- given which marks block at two groups: `s` at groups 1 and 2, `s'` at 1 and 3
  have D' : NoCN G A1 A2 → NoCN G A1 A3 → NoCN G A2 A3 → ∀ {s s' A C}, s ∈ Rem G x B → Mark G x A s → s' ∈ Rem G x B → Mark G x C s' →
      Blk G A s R1 t1 → Blk G A s R2 t2 → Blk G C s' R1 t1 → Blk G C s' R3 t3 → 33 ≤ Fintype.card V ∧ 9 ≤ (nb G x).card + k G x := fun n12 n13 n23 {s s' A C} hs hA hs' hC p1 p2 q1 q3 =>
    D n12 n13 n23 (each (fun R t => ∃ s ∈ Rem G x B, ∃ A, Mark G x A s ∧ Blk G A s R t ∧ ∃ c, ∀ y' t' R', One G x B y' t' R' → ¬Blk G A s R' t' → G.Adj c R')
      ⟨s, hs, A, hA, p1, b, miss each p1 p2 O3.adj.symm⟩ ⟨s, hs, A, hA, p2, b, miss each p1 p2 O3.adj.symm⟩ ⟨s', hs', C, hC, q3, b2, miss e132 q1 q3 O2.adj.symm⟩)
  rcases H.three K O1 h1 h2 h3 all with ⟨a, a', n⟩ | ⟨a, a', n⟩ | ⟨a, a', n⟩ <;> rcases H.three K O2 h1 h2 h3 all with ⟨b, b', m⟩ | ⟨b, b', m⟩ | ⟨b, b', m⟩ <;>
    rcases H.three K O3 h1 h2 h3 all with ⟨c, c', l⟩ | ⟨c, c', l⟩ | ⟨c, c', l⟩
  -- groups 1, 2, 3 have the pairs ...
  · exact P r1 h1 r2 h2 h3 all n ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩ -- 12 12 12
  · exact L r1 h1 r2 h2 h3 all n l.symm a b c -- 12 12 13
  · exact L r2 h2 r1 h1 h3 all2 n.symm l.symm a' b' c -- 12 12 23
  · exact L r1 h1 r2 h2 h3 all n m.symm a b c -- 12 13 12
  · exact L r1 h1 r2 h2 h3 all n m.symm a b c -- 12 13 13
  · exact D' n m.symm l.symm r1 h1 r2 h2 a b a' c -- 12 13 23
  · exact L r2 h2 r1 h1 h3 all2 n.symm m.symm a' b c' -- 12 23 12
  · exact D' n l.symm m.symm r2 h2 r1 h1 a' b a c -- 12 23 13
  · exact L r2 h2 r1 h1 h3 all2 n.symm m.symm a' b c -- 12 23 23
  · exact L r1 h1 r2 h2 h3 all m n.symm a b c -- 13 12 12
  · exact L r1 h1 r2 h2 h3 all m n.symm a b c -- 13 12 13
  · exact D' m n.symm l.symm r1 h1 r3 h3 a b a' c' -- 13 12 23
  · exact L r1 h1 r2 h2 h3 all l n.symm a b c -- 13 13 12
  · exact P r1 h1 r3 h3 h2 all' n.symm ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩ -- 13 13 13
  · exact L r3 h3 r1 h1 h2 all3 n l a' b' c' -- 13 13 23
  · exact D' l n.symm m.symm r3 h3 r1 h1 a' b' a c -- 13 23 12
  · exact L r3 h3 r1 h1 h2 all3 n m a' b' c' -- 13 23 13
  · exact L r3 h3 r1 h1 h2 all3 n m a' b' c' -- 13 23 23
  · exact L r2 h2 r1 h1 h3 all2 m.symm n.symm a b' c' -- 23 12 12
  · exact D' m l.symm n.symm r2 h2 r3 h3 a b' a' c' -- 23 12 13
  · exact L r2 h2 r1 h1 h3 all2 m.symm n.symm a b' c -- 23 12 23
  · exact D' l m.symm n.symm r3 h3 r2 h2 a' b' a c' -- 23 13 12
  · exact L r3 h3 r1 h1 h2 all3 m n a' b' c' -- 23 13 13
  · exact L r3 h3 r1 h1 h2 all3 m n a' b' c' -- 23 13 23
  · exact L r2 h2 r1 h1 h3 all2 l.symm n.symm a b c' -- 23 23 12
  · exact L r3 h3 r1 h1 h2 all3 l n a' b' c' -- 23 23 13
  · exact P r2 h2 r3 h3 h1 all4 n.symm ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩ -- 23 23 23

end

end SecondSphere
