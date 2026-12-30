import TwoExtraEnds.Hits

/-!
# `h` inside `C` (math-model 041e, section 5)

Shorter than the text: whenever at most seven bases remain outside one part, *including those of `C`*, 025b colours them all.
So neither the finite check of section 6 nor minimality of the list is needed.
-/

open Classical
open SharedDegree

namespace TwoExtraEnds.Exc
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h z : V}

/-- **Section 5.** -/
theorem outside (E : Exc G T h z) {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)}
    (hs : Strict (baseGraph V) T S P C) (hC : ¬Matchable (Use (· ≠ h)) C) : False := by
  have hin : Inside h C := by by_contra hn; exact hC (matchable_avoid hs.matched hn)
  have hno : ∀ D ∈ P, ¬Inside h D := fun D hD h1 => E.inside_C hs hD h1 hin
  obtain ⟨D₀, hD0, hz⟩ := E.z_boundary hs
  obtain ⟨O, N, mO, mN, h30, hsum⟩ := E.sums hs
  obtain ⟨c2, c4, c6, c8⟩ := cost E.setting (D := C) fun A hA => (Finset.mem_sdiff.1 (hs.subC hA)).1
  have cev := even_of_matchable hs.matched
  have c0 : C.card ≠ 0 := fun e => by
    obtain ⟨A, hA, -⟩ := hin
    rw [Finset.card_eq_zero.1 e] at hA; simp at hA
  obtain ⟨k, hk⟩ := cev
  -- two ways to finish
  have way1 : ∀ F ∈ P, O.card + ∑ D ∈ N, D.card + C.card ≤ 7 + F.card → False := fun F hF h7 => by
    obtain ⟨p, hp⟩ := E.exists_bd hs hF
    have := hsum F hF
    exact E.all_but_seven hs hF (E.safe_of hs hF (hno F hF) hp) (Or.inr (by omega))
  have way2 : 2 ≤ (bd D₀).card → O.card + ∑ D ∈ N, D.card ≤ 7 + D₀.card → False := fun h2 h7 => by
    obtain ⟨p, hp, hpz⟩ := Finset.exists_mem_ne (by omega : 1 < (bd D₀).card) z
    have := hsum D₀ hD0
    exact E.other_ray hs hD0 hz (mem_bd.1 hp) hpz (by omega)
  have single2 : D₀.card = 1 → 2 ≤ (bd D₀).card := fun h1 => by
    obtain ⟨B, -, -, h3, h4⟩ := E.single hs hD0 h1
    have : B ⊆ bd D₀ := fun v hv => mem_bd.2 (h4 v hv)
    have := Finset.card_le_card this
    omega
  have hN := fun D (hD : D ∈ N) => E.table hs ((mN D).1 hD).1 ((mN D).1 hD).2
  have hD0' : D₀.card = 1 ∨ D₀ ∈ N := by
    by_cases e : D₀.card = 1
    · exact Or.inl e
    · exact Or.inr ((mN _).2 ⟨hD0, e⟩)
  have hN3 : N.card ≤ 2 := by
    have := Finset.card_nsmul_le_sum N (fun D => (D.biUnion id).card) 10 fun D hD => by have := hN D hD; omega
    rw [smul_eq_mul] at this
    omega
  have hcases : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 := by omega
  rcases hcases with e | e | e
  · have e' := Finset.card_eq_zero.1 e
    have s1 : ∑ D ∈ N, D.card = 0 := by rw [e']; simp
    have h1 : D₀.card = 1 := hD0'.resolve_right (by rw [e']; simp)
    exact way2 (single2 h1) (by omega)
  · obtain ⟨F, e'⟩ := Finset.card_eq_one.1 e
    have hFN : F ∈ N := by rw [e']; simp
    have t := hN F hFN
    have w1 := way1 F ((mN F).1 hFN).1
    have s1 : ∑ D ∈ N, D.card = F.card := by rw [e']; simp
    have s2 : ∑ D ∈ N, (D.biUnion id).card = (F.biUnion id).card := by rw [e']; simp
    rw [s1] at w1 way2
    rw [s2] at h30
    rw [e', Finset.mem_singleton] at hD0'
    rcases hD0' with h1 | rfl
    · by_contra
      have w2 := way2 (single2 h1)
      have := Finset.card_pos.2 ⟨D₀, (mO D₀).2 ⟨hD0, h1⟩⟩
      rw [h1] at w2
      by_cases c : O.card + F.card + C.card ≤ 7 + F.card
      · exact w1 c
      by_cases c' : O.card + F.card ≤ 7 + 1
      · exact w2 c'
      omega
    · by_cases c : 2 ≤ (bd D₀).card
      · exact way2 c (by omega)
      · exact w1 (by omega)
  · obtain ⟨F, J, hFJ, e'⟩ := Finset.card_eq_two.1 e
    have hFN : F ∈ N := by rw [e']; simp
    have hJN : J ∈ N := by rw [e']; simp
    have tF := hN F hFN
    have tJ := hN J hJN
    have mF := ((mN F).1 hFN).1
    have mJ := ((mN J).1 hJN).1
    have s1 : ∑ D ∈ N, D.card = F.card + J.card := by rw [e', Finset.sum_pair hFJ]
    have s2 : ∑ D ∈ N, (D.biUnion id).card = (F.biUnion id).card + (J.biUnion id).card := by rw [e', Finset.sum_pair hFJ]
    rw [s1] at way2
    rw [s2] at h30
    rw [e'] at hD0'
    have hD : ∀ D ∈ P, D ∉ O → D = F ∨ D = J := fun D hD hO => by
      have := (mN D).2 ⟨hD, fun h1 => hO ((mO D).2 ⟨hD, h1⟩)⟩
      rw [e'] at this; simpa using this
    by_cases h0 : O.card = 0
    · exact E.two_free hs (F := F) (J := J) (by omega) (by omega) fun D hD' => hD D hD' (by rw [Finset.card_eq_zero.1 h0]; simp)
    -- two rings of five and one single base
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD0'
    rcases hD0' with h1 | rfl | rfl
    · obtain ⟨B, hB, hBT, hB3, hBb⟩ := E.single hs hD0 h1
      have hzB : z ∈ B := by
        obtain ⟨A, hA, hzA⟩ := hz.1
        rw [hB, Finset.mem_singleton] at hA
        exact hA ▸ hzA
      obtain ⟨e, he, hez⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) z
      have nF : D₀ ≠ F := fun e => by rw [e] at h1; omega
      have nJ : D₀ ≠ J := fun e => by rw [e] at h1; omega
      have left : ∀ D ∈ P, D₀ ≠ D → D.card = 5 → (bd D).card = 5 → 2 ≤ ((bd D).filter fun u => ¬(cut G h z).Adj e u).card := fun D hD n h5 hb5 => by
        have h2 := E.hits hs hD0 hD n (by omega) (hBb e he)
        have h3 := Finset.card_filter_add_card_filter_not (s := bd D) (fun u => (cut G h z).Adj e u)
        omega
      obtain ⟨p, hp, q, hq, hpq⟩ := free_pair E.setting.square (left F mF nF (by omega) (by omega)) (left J mJ nJ (by omega) (by omega))
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
      have hzn : ∀ D ∈ P, D₀ ≠ D → ∀ v ∈ bd D, v ≠ z := fun D hD n v hv e =>
        E.bd_out hs hD0 hD n hz (e ▸ mem_biU.2 (mem_bd.1 hv).1)
      refine E.pick_avoid hs (c := {e, p, q}) ?_ ?_ fun D hD' => ?_
      · rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab <;>
          first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
      · rintro (h | h | h)
        · exact hez h.symm
        · exact hzn F mF nF p p1 h.symm
        · exact hzn J mJ nJ q q1 h.symm
      · by_cases hO : D ∈ O
        · have : D = D₀ := Finset.card_le_one.1 (by omega : O.card ≤ 1) D hO D₀ ((mO _).2 ⟨hD0, h1⟩)
          subst this
          exact ⟨e, hBb e he, by simp⟩
        · rcases hD D hD' hO with rfl | rfl
          · exact ⟨p, mem_bd.1 p1, by simp⟩
          · exact ⟨q, mem_bd.1 q1, by simp⟩
    · exact way2 (by omega) (by omega)
    · exact way2 (by omega) (by omega)

end TwoExtraEnds.Exc
