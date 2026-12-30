import ThreeExtraEnds.Five

/-!
# One shared ray with at most two extra neighbours (math-model 041g)

`h = g`.  By minimality the set `S` of the decomposition is empty; if `h` is inside a part, `C` is empty too.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h p q : V}
variable {P : Finset (Finset (Finset V))}

namespace Min
variable (E : Min G T h h p q) (hs : Strict (baseGraph V) T ∅ P ∅) {F : Finset (Finset V)} (hF : F ∈ P) (hh : Inside h F)
include E hs hF hh

/-- **From a set with a safe ray to a colouring.** -/
theorem pick_safe {v : V} (hv : Two.Safe h F v) {c : Set V} (hc : Ind G c) (hvc : v ∈ c) (hm : ∀ D ∈ P, D ≠ F → ∃ v, IsBoundary D v ∧ v ∈ c) : False := by
  refine E.bad (E.close hs hc (fun D hD => ?_) (Done.full (by simp)))
  by_cases e : D = F
  · subst e; exact E.done_safe hs hD hv hvc fun _ => Or.inl rfl
  · obtain ⟨w, h1, h2⟩ := hm D hD e
    have hn : ¬Inside h D := fun h3 => e (E.inside_unique hs hD hF h3 hh)
    exact E.done_of hs hD h1 h2 (fun _ => hn) fun _ => hn

/-- **Two parts of five bases and three single bases** (041g, section 3 with section 2; shorter). -/
theorem five_five {J : Finset (Finset V)} (hJ : J ∈ P) (hFJ : F ≠ J) (hF5 : F.card = 5 ∧ (bd F).card = 5)
    (hJ5 : J.card = 5 ∧ (bd J).card = 5) (hO : ∀ D ∈ P, D ≠ F → D ≠ J → D.card = 1) (h3 : ((P.erase F).erase J).card = 3) : False := by
  have hT := Two.subD hs hF
  obtain ⟨X, B, hXi, hX, hbB, hPX, conf⟩ := E.config hs hF hJ hFJ hF5 hJ5 hO h3
  -- an extra neighbour in `J`
  have inJ : ∀ z, G.Adj h z → IsBoundary J z → False := fun z hhz hz => by
    by_cases hall : ∀ A ∈ F, Matchable (Use (· ≠ h)) (F.erase A)
    · obtain ⟨u, hu, v, hv, huv, hsol⟩ := conf.exists_choice
      obtain ⟨c, hc, huc, hvc, -, hBc⟩ := Two.of_solved huv hsol
      obtain ⟨A, hA, huA⟩ := (mem_bd.1 hu).1
      refine E.pick_safe hs hF hh ⟨mem_bd.1 hu, A, hA, huA, hall A hA⟩ hc huc fun D hD n => ?_
      rcases hPX D hD with e | rfl | ⟨i, rfl⟩
      · exact absurd e n
      · exact ⟨v, mem_bd.1 hv, hvc⟩
      · obtain ⟨a, ha, hac⟩ := hBc i; exact ⟨a, hbB i a ha, hac⟩
    · push Not at hall
      obtain ⟨U, hUF, hU⟩ := hall
      obtain ⟨A₀, hA0, hzA⟩ := hz.1
      have hcard : (Finset.univ.image B).card ≤ 3 := Finset.card_image_le.trans (by simp)
      obtain ⟨c, hc, hzc, hm⟩ := E.fixed (F.erase U ∪ Finset.univ.image B) (fun A hA => by
        rcases Finset.mem_union.1 hA with hA | hA
        · exact hT (Finset.mem_of_mem_erase hA)
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hA; exact (hX i).2.2.2.2) z (fun A hA hzA' => by
        rcases Finset.mem_union.1 hA with hA | hA
        · exact hFJ (E.disj hs hF hJ (Finset.mem_of_mem_erase hA) hA0 hzA' hzA)
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hA
          exact (hX i).2.2.1 (E.disj hs (hX i).1 hJ (by rw [(hX i).2.2.2.1]; simp) hA0 hzA' hzA)) ((Finset.card_union_le _ _).trans (by
        rw [Finset.card_erase_of_mem hUF, hF5.1]; omega))
      obtain ⟨u, huc, hu⟩ := E.safe_in hs hF hF5.1 hh hU hc (fun hhc => hc h hhc z hzc hhz) fun A hA => hm A (Finset.mem_union_left _ hA)
      refine E.pick_safe hs hF hh hu hc huc fun D hD n => ?_
      rcases hPX D hD with e | rfl | ⟨i, rfl⟩
      · exact absurd e n
      · exact ⟨z, hz, hzc⟩
      · obtain ⟨a, ha, hac⟩ := hm (B i) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, by simp, rfl⟩)); exact ⟨a, hbB i a ha, hac⟩
  -- an extra neighbour in a single base
  have inB : ∀ z, G.Adj h z → (∀ A ∈ T, h ∈ A → z ∉ A) → ∀ i, z ∉ B i := fun z hhz away i hz => by
    obtain ⟨A₁, hA1, A₂, hA2, n, k1, k2⟩ := id hh
    obtain ⟨u₀, hu0, hb0⟩ := E.one_each hs hF hF5 A₁ hA1
    obtain ⟨u₁, hu1, hb1⟩ := E.one_each hs hF hF5 A₂ hA2
    obtain ⟨u, hu, v, hv, huv, hsol⟩ := exists_choice_two conf (p₀ := u₀) (p₁ := u₁)
      (fun e => n (hb0.2 _ hA1 _ hA2 hu0 (e ▸ hu1))) (mem_bd.2 hb0) (mem_bd.2 hb1) (i₀ := i)
      (E.far hs hF hh hhz away (hX i).2.2.2.2 hz hA1 k1 hu0 hb0) (E.far hs hF hh hhz away (hX i).2.2.2.2 hz hA2 k2 hu1 hb1)
    obtain ⟨c, hc, huc, hvc, -, hBc⟩ := Two.of_solved huv hsol
    have hS : Two.Safe h F u := by
      rcases hu with rfl | rfl
      · exact ⟨hb0, A₁, hA1, hu0, E.safe_end hs hF hA1 k1⟩
      · exact ⟨hb1, A₂, hA2, hu1, E.safe_end hs hF hA2 k2⟩
    refine E.pick_safe hs hF hh hS hc huc fun D hD n => ?_
    rcases hPX D hD with e | rfl | ⟨i, rfl⟩
    · exact absurd e n
    · exact ⟨v, mem_bd.1 hv, hvc⟩
    · obtain ⟨a, ha, hac⟩ := hBc i; exact ⟨a, hbB i a ha, hac⟩
  -- otherwise any choice will do
  obtain ⟨u, hu, v, hv, huv, hsol⟩ := conf.exists_choice
  obtain ⟨c, hc, huc, hvc, hcc, hBc⟩ := Two.of_solved huv hsol
  have hm : ∀ D ∈ P, ∃ v, IsBoundary D v ∧ v ∈ c := fun D hD => by
    rcases hPX D hD with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨u, mem_bd.1 hu, huc⟩
    · exact ⟨v, mem_bd.1 hv, hvc⟩
    · obtain ⟨a, ha, hac⟩ := hBc i; exact ⟨a, hbB i a ha, hac⟩
  have fin : ∀ z, G.Adj h z → (∀ A ∈ T, h ∈ A → z ∉ A) → z ∉ c := fun z hhz away hz => by
    rcases hcc z hz with rfl | rfl | ⟨i, h1⟩
    · exact E.pick_safe hs hF hh (E.safe_z hs hF hF5.1 hhz away (mem_bd.1 hu)) hc hz fun D hD _ => hm D hD
    · exact inJ z hhz (mem_bd.1 hv)
    · exact inB z hhz away i h1
  exact E.bad (E.close_avoid hs hc (fin p E.adj_h E.away_h) (fin q E.adj_g E.away_g) hm)

/-- **`h` inside a part is impossible** (041g, section 3). -/
theorem inside : False := by
  obtain ⟨u, hu⟩ := E.exists_safe hs hF hh
  obtain ⟨O, N, mO, mN, h30, hsum, hT⟩ := E.sums hs
  rw [Finset.card_empty] at hT
  have hFN : F ∈ N := (mN F).2 ⟨hF, Two.inside_ne hh⟩
  have hN := fun D (hD : D ∈ N) => E.table hs ((mN D).1 hD).1 ((mN D).1 hD).2
  have hNP := fun D (hD : D ∈ N) => ((mN D).1 hD).1
  have way : ∀ D ∈ N, O.card + ∑ D ∈ N, D.card ≤ 7 + D.card → False := fun D hD h7 => by
    have hDP := hNP D hD
    by_cases e : D = F
    · subst e
      obtain ⟨hb, A, hA, huA, m, hm⟩ := hu
      refine E.bad (E.all_but hs hDP hA huA hb (by omega) fun c hc hvc => ⟨m, fun B hB => ?_⟩)
      obtain ⟨h3, ⟨h4, w, h5, h6⟩, h8⟩ := hm B hB
      exact ⟨h3, ⟨h4, w, ⟨fun _ => h5, fun _ => h5⟩, h6⟩, h8⟩
    · obtain ⟨w, hb⟩ := E.exists_bd hs hDP
      obtain ⟨A, hA, hwA⟩ := hb.1
      refine E.bad (E.all_but hs hDP hA hwA hb (by omega) fun c hc hvc => matchable_use (hs.critical D hDP A hA) fun x hx ⟨B, hB, B', hB', r⟩ => ?_)
      have hi : Inside x D := ⟨B, Finset.mem_of_mem_erase hB, B', Finset.mem_of_mem_erase hB', r⟩
      have : x ≠ h := fun e' => e (E.inside_unique hs hDP hF (e' ▸ hi) hh)
      exact hx ⟨fun _ => this, fun _ => this⟩
  have tF := hN F hFN
  have hcard := Finset.card_erase_add_one hFN
  have r1 := Finset.add_sum_erase N (fun D => D.card) hFN
  have r2 := Finset.add_sum_erase N (fun D => (D.biUnion id).card) hFN
  have hN3 : N.card ≤ 3 := by
    have := Finset.card_nsmul_le_sum N (fun D => (D.biUnion id).card) 10 fun D hD => by have := hN D hD; omega
    rw [smul_eq_mul] at this
    omega
  have wF := way F hFN
  have rest : ∀ D ∈ P, D ∉ N → D ∈ O := fun D hD h1 => (mO D).2 ⟨hD, by by_contra h2; exact h1 ((mN D).2 ⟨hD, h2⟩)⟩
  have left : ∀ D ∈ N, D ≠ F → (bd D).card = ((bd D).filter fun w => G.Adj u w).card + ((bd D).filter fun w => ¬G.Adj u w).card ∧
      2 * ((bd D).filter fun w => G.Adj u w).card + 1 ≤ D.card := fun D hD n =>
    ⟨(Finset.card_filter_add_card_filter_not _).symm, E.hits hs hF (hNP D hD) n.symm ((mN D).1 hD).2 hu.1⟩
  have hcases : (N.erase F).card = 0 ∨ (N.erase F).card = 1 ∨ (N.erase F).card = 2 := by omega
  rcases hcases with e | e | e
  · have e' := Finset.card_eq_zero.1 e
    rw [e', Finset.sum_empty] at r1 r2
    exact wF (by omega)
  · obtain ⟨J, e'⟩ := Finset.card_eq_one.1 e
    rw [e', Finset.sum_singleton] at r1 r2
    have hJ : J ∈ N.erase F := by rw [e']; simp
    obtain ⟨nJ, hJ⟩ := Finset.mem_erase.1 hJ
    have tJ := hN J hJ
    have wJ := way J hJ
    have hJP := hNP J hJ
    have two : ∀ D ∈ P, D ∉ O → D = F ∨ D = J := fun D hD h1 => by
      by_cases n : D = F
      · exact Or.inl n
      · have : D ∈ N.erase F := Finset.mem_erase.2 ⟨n, by by_contra h2; exact h1 (rest D hD h2)⟩
        rw [e', Finset.mem_singleton] at this
        exact Or.inr this
    by_cases c1 : O.card + (F.card + J.card) ≤ 7 + F.card
    · exact wF (by omega)
    by_cases c2 : O.card + (F.card + J.card) ≤ 7 + J.card
    · exact wJ (by omega)
    by_cases c3 : O.card = 0
    · -- two safe rays in `F`
      obtain ⟨u', nu, hu'⟩ := E.exists_safe_ne hs hF hh (by omega) u
      obtain ⟨v, hv, w, hw, hvw⟩ := free_pair E.square (X := {u', u}) (Y := bd J) (by rw [Finset.card_pair nu]) (by omega)
      have hv' : Two.Safe h F v := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      refine E.pick_safe hs hF hh hv' (c := {v, w}) ?_ (by simp) fun D hD n => ?_
      · rintro a (rfl | rfl) b (rfl | rfl) hab <;> first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
      · obtain rfl := (two D hD (by rw [Finset.card_eq_zero.1 c3]; simp)).resolve_left n
        exact ⟨w, mem_bd.1 hw, by simp⟩
    by_cases c4 : O.card = 1
    · obtain ⟨X, hX⟩ := Finset.card_eq_one.1 c4
      have hXO : X ∈ O := by rw [hX]; simp
      obtain ⟨hXP, hX1⟩ := (mO X).1 hXO
      obtain ⟨B, hB, hBT, hB3, hBb⟩ := E.single hs hXP hX1
      obtain ⟨l1, l2⟩ := left J hJ nJ
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < ((bd J).filter fun w => ¬G.Adj u w).card)
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hw
      have nXF : X ≠ F := fun e => (mN F).1 hFN |>.2 (e ▸ hX1)
      have nXJ : X ≠ J := fun e => (mN J).1 hJ |>.2 (e ▸ hX1)
      have one : ∀ D ∈ P, D ≠ X → ∀ r, IsBoundary D r → ((B.filter fun a => G.Adj r a)).card ≤ 1 := fun D hD n r hr =>
        Finset.card_le_one.2 fun u hu v hv => E.hit_eq hBT
          (fun hrB => E.bd_out hs hD hXP n hr (mem_biU.2 ⟨B, by rw [hB]; simp, hrB⟩))
          (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2
      obtain ⟨a, ha, a1, a2⟩ : ∃ a ∈ B, ¬G.Adj u a ∧ ¬G.Adj w a := by
        by_contra! hcon
        have h1 : B ⊆ (B.filter fun a => G.Adj u a) ∪ (B.filter fun a => G.Adj w a) := fun a ha => by
          by_cases g : G.Adj u a
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, g⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, hcon a ha g⟩)
        have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        have := one F hF nXF.symm u hu.1
        have := one J hJP nXJ.symm w (mem_bd.1 q1)
        omega
      refine E.pick_safe hs hF hh hu (c := {u, w, a}) ?_ (by simp) fun D hD n => ?_
      · rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) hab <;>
          first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
      · by_cases g : D ∈ O
        · rw [hX, Finset.mem_singleton] at g
          subst g; exact ⟨a, hBb a ha, by simp⟩
        · rcases two D hD g with g | rfl
          · exact absurd g n
          · exact ⟨w, mem_bd.1 q1, by simp⟩
    · refine E.five_five hs hF hh hJP nJ.symm ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (fun D hD n1 n2 => ?_) ?_
      · by_contra g
        rcases two D hD (fun g' => g ((mO D).1 g').2) with g' | g'
        · exact n1 g'
        · exact n2 g'
      · have : (P.erase F).erase J = O := by
          ext D
          simp only [Finset.mem_erase]
          refine ⟨fun ⟨n2, n1, hD⟩ => ?_, fun hD => ⟨?_, ?_, ((mO D).1 hD).1⟩⟩
          · by_contra g
            rcases two D hD g with g' | g'
            · exact n1 g'
            · exact n2 g'
          · rintro rfl; exact ((mN D).1 hJ).2 ((mO D).1 hD).2
          · rintro rfl; exact ((mN D).1 hFN).2 ((mO D).1 hD).2
        rw [this]; omega
  · obtain ⟨J, K, nJK, e'⟩ := Finset.card_eq_two.1 e
    rw [e', Finset.sum_pair nJK] at r1 r2
    have hJ : J ∈ N.erase F := by rw [e']; simp
    have hK : K ∈ N.erase F := by rw [e']; simp
    obtain ⟨nJ, hJ⟩ := Finset.mem_erase.1 hJ
    obtain ⟨nK, hK⟩ := Finset.mem_erase.1 hK
    have tJ := hN J hJ
    have tK := hN K hK
    have hO : O = ∅ := Finset.card_eq_zero.1 (by omega)
    obtain ⟨l1, l2⟩ := left J hJ nJ
    obtain ⟨m1, m2⟩ := left K hK nK
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < ((bd J).filter fun w => ¬G.Adj u w).card)
    obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hw
    have h1 := E.hits hs (hNP J hJ) (hNP K hK) nJK ((mN K).1 hK).2 (mem_bd.1 q1)
    obtain ⟨r, hr, r3, r4⟩ : ∃ r ∈ bd K, ¬G.Adj u r ∧ ¬G.Adj w r := by
      by_contra! hcon
      have h2 : bd K ⊆ ((bd K).filter fun x => G.Adj u x) ∪ ((bd K).filter fun x => G.Adj w x) := fun x hx => by
        by_cases g : G.Adj u x
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, g⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hcon x hx g⟩)
      have := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
      omega
    refine E.pick_safe hs hF hh hu (c := {u, w, r}) ?_ (by simp) fun D hD n => ?_
    · rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) hab <;>
        first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
    · have : D ∈ N.erase F := Finset.mem_erase.2 ⟨n, by by_contra g; have := rest D hD g; rw [hO] at this; simp at this⟩
      rw [e'] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨w, mem_bd.1 q1, by simp⟩
      · exact ⟨r, mem_bd.1 hr, by simp⟩

end Min

/-- Without a shared `h` and `g` this is math-model 041. -/
theorem Two.shared {g : V} (E : Two G T h g p q) (h1 : ¬IsShared T h) (h2 : ¬IsShared T g) : Colourable G T := by
  have : Nonempty V := ⟨h⟩
  have S : Setting G T := ⟨E.square, E.three, E.clique, E.two, fun A hA B hB n v v1 v2 C hC w hw e => by
    rcases E.only A hA B hB n v v1 v2 C hC w hw e with h3 | h3 | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl h3
    · exact Or.inr h3
    · exact absurd ⟨A, hA, B, hB, n, v1, v2⟩ h1
    · exact absurd ⟨A, hA, B, hB, n, v1, v2⟩ h2⟩
  obtain ⟨S', P, hP⟩ := exists_decomposition (baseGraph V) T
  exact S.colourable hP (n := 30) (by norm_num) E.card (fun F hF _ h3 => E.ten F hF (by omega)) E.fixed

/-- **Math-model 041g for graphs.** -/
theorem no_min_one : ¬Min G T h h p q := fun E => by
  obtain ⟨S, P, C, hs⟩ := exists_strict (baseGraph V) T
  obtain rfl := E.empty hs
  by_cases hsh : IsShared T h
  · rcases E.inside_or hs hsh with ⟨F, hF, hh⟩ | hC
    · have hn := Two.inside_C hs hF hh
      obtain rfl := E.empty_C hs hn hn
      exact E.inside hs hF hh
    · exact E.outside hs hC
  · exact E.bad (E.shared hsh hsh)

theorem one_ray (E : Two G T h h p q) : Colourable G T := Two.colourable_of (fun _ => no_min_one) _ T rfl E

end ThreeExtraEnds
