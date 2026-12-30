import SharedDegree.Matching

/-!
# The reduction to one ray per odd part (math-model 041, section 2)
-/

open Classical

namespace SharedDegree

variable {V : Type*} {G : SimpleGraph V} {T : Finset (Finset V)}

theorem even_of_matchable {W : Type*} [DecidableEq W] {H : SimpleGraph W} {U : Finset W} (h : Matchable H U) : Even U.card := by
  obtain ⟨m, hm⟩ := h
  have : (∑ _a ∈ U, (1 : ZMod 2)) = 0 :=
    Finset.sum_involution (fun a _ => m a) (fun a _ => by decide) (fun a ha _ => (hm a ha).2.1.ne') (fun a ha => (hm a ha).1)
      fun a ha => (hm a ha).2.2
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff_even).1 this

/-- **Necessity.**  A colouring has a 1 on a boundary ray of every odd set of bases. -/
theorem boundary_of_colouring (hT : Plain G T) {D : Finset (Finset V)} (hD : D ⊆ T) (ho : Odd D.card) {c : Set V}
    (hc : ∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) (hm : ∀ t ∈ D, ∃ a ∈ t, a ∈ c) : ∃ v, IsBoundary D v ∧ v ∈ c := by
  by_contra! hno
  obtain ⟨A₀, hA₀⟩ := Finset.card_pos.1 ho.pos
  have : Nonempty V := ⟨(hm A₀ hA₀).choose⟩
  choose! r hr hrc using hm
  have uniq : ∀ A ∈ D, ∀ a ∈ A, a ∈ c → a = r A := fun A hA a ha hac => by
    by_contra hne
    exact hc a hac _ (hrc A hA) (hT.clique A (hD hA) a ha _ (hr A hA) hne)
  have h2 : ∀ A ∈ D, ∃ B ∈ D, B ≠ A ∧ r A ∈ B := fun A hA => by
    by_contra! hcon
    refine hno (r A) ⟨⟨A, hA, hr A hA⟩, fun X hX Y hY h1 h2 => ?_⟩ (hrc A hA)
    have e1 : X = A := by by_contra h; exact hcon X hX h h1
    have e2 : Y = A := by by_contra h; exact hcon Y hY h h2
    rw [e1, e2]
  choose! m hmD hne hrm using h2
  have e : ∀ A ∈ D, r (m A) = r A := fun A hA => (uniq _ (hmD A hA) _ (hrm A hA) (hrc A hA)).symm
  refine (Nat.not_even_iff_odd.2 ho) (even_of_matchable (H := baseGraph V) ⟨m, fun A hA => ⟨hmD A hA, ⟨(hne A hA).symm, r A,
    hr A hA, hrm A hA⟩, ?_⟩⟩)
  have h3 := hrm (m A) (hmD A hA)
  rw [e A hA] at h3
  rcases hT.two _ (hD (hmD _ (hmD A hA))) _ (hD hA) _ (hD (hmD A hA)) (r A) h3 (hr A hA) (hrm A hA) with h | h | h
  · exact h
  · exact absurd h (hne _ (hmD A hA))
  · exact absurd h.symm (hne A hA)

theorem choice_of_colourable [Nonempty V] {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} (hT : Plain G T)
    (hP : Parts (baseGraph V) T S P) (h : Colourable G T) : HasChoice G P := by
  obtain ⟨c, hc, hm⟩ := h
  have : ∀ D ∈ P, ∃ v, IsBoundary D v ∧ v ∈ c := fun D hD => by
    have hsub : D ⊆ T := (hP.part D hD).1.trans Finset.sdiff_subset
    exact boundary_of_colouring hT hsub (hP.part D hD).2 hc fun t ht => hm t (hsub ht)
  choose! b hb hbc using this
  exact ⟨b, hb, fun D hD D' hD' _ => hc _ (hbc D hD) _ (hbc D' hD')⟩

/-- **Sufficiency.** -/
theorem colourable_of_choice {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} (hT : Plain G T)
    (hP : Decomposition (baseGraph V) T S P) (h : HasChoice G P) : Colourable G T := by
  obtain ⟨b, hb, hind⟩ := h
  have inT : ∀ D ∈ P, ∀ A ∈ D, A ∈ T := fun D hD A hA => (Finset.mem_sdiff.1 ((hP.part D hD).1 hA)).1
  have notS : ∀ D ∈ P, ∀ A ∈ D, A ∉ S := fun D hD A hA => (Finset.mem_sdiff.1 ((hP.part D hD).1 hA)).2
  have hex : ∀ D ∈ P, ∃ A ∈ D, b D ∈ A := fun D hD => (hb D hD).1
  choose! hole hhole hbh using hex
  obtain ⟨f, hf, hfa⟩ := hP.exists_matching
  -- the chosen rays shared with `S` match some parts into `S`
  let C : Set P := {D | ∃ s ∈ S, b D ∈ s}
  have hg : ∀ D : C, ∃ s : S, b D ∈ (s : Finset V) := fun ⟨D, s, hs, h⟩ => ⟨⟨s, hs⟩, h⟩
  choose g hg using hg
  have ne_of_S : ∀ D ∈ P, ∀ A ∈ D, ∀ s ∈ S, A ≠ s := fun D hD A hA s hs e => notS D hD A hA (e ▸ hs)
  obtain ⟨h, hinj, hadj, hcov⟩ := swap (fun (s : S) (D : P) => ∃ a ∈ (D : Finset (Finset V)), (baseGraph V).Adj s a) C f hf hfa g
    (fun ⟨D, hD⟩ ⟨D', hD'⟩ e => by
      have h1 := hg ⟨D, hD⟩
      have h2 := hg ⟨D', hD'⟩
      rw [← e] at h2
      set s := g ⟨D, hD⟩
      by_contra hne
      have hne' : (D : Finset (Finset V)) ≠ D' := fun e => hne (Subtype.ext (Subtype.ext e))
      by_cases ev : b D = b D'
      · have h3 := hbh _ D'.2
        rw [← ev] at h3
        rcases hT.two _ (inT _ D.2 _ (hhole _ D.2)) _ (inT _ D'.2 _ (hhole _ D'.2)) _ (hP.sub s.2) _ (hbh _ D.2) h3 h1 with h | h | h
        · exact hne' (hP.disj _ D.2 _ D'.2 _ (hhole _ D.2) (h ▸ hhole _ D'.2))
        · exact ne_of_S _ D.2 _ (hhole _ D.2) _ s.2 h
        · exact ne_of_S _ D'.2 _ (hhole _ D'.2) _ s.2 h
      · exact hind _ D.2 _ D'.2 hne' (hT.clique _ (hP.sub s.2) _ h1 _ h2 ev))
    (fun D => ⟨hole D, hhole _ D.1.2, (ne_of_S _ D.1.2 _ (hhole _ D.1.2) _ (g D).2).symm, b D, hg D, hbh _ D.1.2⟩)
  let k : Finset V → Finset (Finset V) := fun s => if hs : s ∈ S then h ⟨s, hs⟩ else ∅
  have hk : ∀ s (hs : s ∈ S), k s = h ⟨s, hs⟩ := fun s hs => dite_eq_left hs
  obtain ⟨m, hm⟩ := glue hP.toParts hP.cover hP.critical (h := k) (hole := hole)
    (fun s hs s' hs' e => by
      rw [hk s hs, hk s' hs'] at e
      exact congrArg Subtype.val (hinj (Subtype.ext e)))
    (fun s hs => by rw [hk s hs]; exact ⟨(h ⟨s, hs⟩).2, hadj ⟨s, hs⟩⟩) hhole
  set U := T.filter fun a => ∀ D ∈ P, (∀ s ∈ S, k s ≠ D) → a ≠ hole D with hU
  have UT : ∀ A ∈ U, A ∈ T := fun A hA => (Finset.mem_filter.1 hA).1
  -- the ray shared by two bases
  have he : ∀ X : Finset V, ∃ v, X.Nonempty → v ∈ X := fun X => by
    by_cases hX : X.Nonempty
    · exact ⟨hX.choose, fun _ => hX.choose_spec⟩
    · exact ⟨b ∅, fun h => absurd h hX⟩
  choose e he using he
  have eU : ∀ A ∈ U, e (A ∩ m A) ∈ A ∧ e (A ∩ m A) ∈ m A ∧ m A ∈ U ∧ m A ≠ A ∧ e (m A ∩ m (m A)) = e (A ∩ m A) := fun A hA => by
    obtain ⟨h1, ⟨h2, v, h3, h4⟩, h5⟩ := hm A hA
    have h6 := Finset.mem_inter.1 (he (A ∩ m A) ⟨v, Finset.mem_inter.2 ⟨h3, h4⟩⟩)
    exact ⟨h6.1, h6.2, h1, h2.symm, by rw [h5, Finset.inter_comm]⟩
  -- the ray `b D` of a part that is not matched into `S` lies in no other base
  have priv : ∀ D ∈ P, (∀ s ∈ S, k s ≠ D) → ∀ X ∈ T, b D ∈ X → X = hole D := fun D hD hno X hX hbX => by
    by_cases hXS : X ∈ S
    · obtain ⟨s, hs⟩ := hcov ⟨D, hD⟩ ⟨X, hXS, hbX⟩
      exact absurd (by rw [hk s s.2, Subtype.coe_eta, hs]) (hno s s.2)
    · by_contra hne
      have := hP.closed D hD _ (hhole D hD) X (Finset.mem_sdiff.2 ⟨hX, hXS⟩) ⟨Ne.symm hne, b D, hbh D hD, hbX⟩
      exact hne ((hb D hD).2 X this _ (hhole D hD) hbX (hbh D hD))
  have notU : ∀ D ∈ P, (∀ s ∈ S, k s ≠ D) → hole D ∉ U := fun D hD hno h => (Finset.mem_filter.1 h).2 D hD hno rfl
  -- two matched bases
  have mm : ∀ A ∈ U, ∀ B ∈ U, e (B ∩ m B) ∈ A → e (B ∩ m B) = e (A ∩ m A) := fun A hA B hB h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := eU B hB
    rcases hT.two A (UT A hA) B (UT B hB) _ (UT _ h3) _ h h1 h2 with e1 | e1 | e1
    · rw [e1]
    · rw [e1, h5]
    · exact absurd e1.symm h4
  have mb : ∀ A ∈ U, ∀ D ∈ P, (∀ s ∈ S, k s ≠ D) → ¬G.Adj (e (A ∩ m A)) (b D) := fun A hA D hD hno hadj => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := eU A hA
    rcases hT.only A (UT A hA) _ (UT _ h3) h4.symm _ h1 h2 _ (inT D hD _ (hhole D hD)) _ (hbh D hD) hadj with h | h
    · exact notU D hD hno (priv D hD hno A (UT A hA) h ▸ hA)
    · exact notU D hD hno (priv D hD hno _ (UT _ h3) h ▸ h3)
  refine ⟨{v | (∃ A ∈ U, v = e (A ∩ m A)) ∨ ∃ D ∈ P, (∀ s ∈ S, k s ≠ D) ∧ v = b D}, ?_, fun A hA => ?_⟩
  · rintro _ (⟨A, hA, rfl⟩ | ⟨D, hD, hno, rfl⟩) _ (⟨B, hB, rfl⟩ | ⟨D', hD', hno', rfl⟩) hadj
    · obtain ⟨h1, h2, h3, h4, h5⟩ := eU A hA
      rcases hT.only A (UT A hA) _ (UT _ h3) h4.symm _ h1 h2 _ (UT B hB) _ (eU B hB).1 hadj with h | h
      · exact hadj.ne (mm A hA B hB h).symm
      · exact hadj.ne ((mm _ h3 B hB h).trans h5).symm
    · exact mb A hA D' hD' hno' hadj
    · exact mb B hB D hD hno hadj.symm
    · by_cases h : D = D'
      · subst h; exact hadj.ne rfl
      · exact hind D hD D' hD' h hadj
  · by_cases hAU : A ∈ U
    · exact ⟨_, (eU A hAU).1, Or.inl ⟨A, hAU, rfl⟩⟩
    · have : ∃ D ∈ P, (∀ s ∈ S, k s ≠ D) ∧ A = hole D := by
        by_contra! hcon
        exact hAU (Finset.mem_filter.2 ⟨hA, hcon⟩)
      obtain ⟨D, hD, hno, rfl⟩ := this
      exact ⟨b D, hbh D hD, Or.inr ⟨D, hD, hno, rfl⟩⟩

theorem colourable_iff [Nonempty V] {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} (hT : Plain G T)
    (hP : Decomposition (baseGraph V) T S P) : Colourable G T ↔ HasChoice G P :=
  ⟨choice_of_colourable hT hP.toParts, colourable_of_choice hT hP⟩

end SharedDegree
