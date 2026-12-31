import MarkedComparisons.Total

/-!
# The pairs of bases that see nothing of each other, for rays in any number of bases

`TurnsHarmonic.contacts_at` and `untouched_eq` without the hypotheses "eleven bases, no ray in three bases".
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeStars

open TurnsHarmonic hiding contacts_at untouched_eq
open Turns hiding mates
open SharedWinner (basesAt Shared)
open EndPrices

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- **The number of contacts at `v`**, `r` the numbers of bases:
`r(v) ∑ r(u)` over the extra neighbours, and `(r(v) - 1) ∑ (r(u) - 1)` over the mates. -/
theorem contacts_at (hx : BowTies.IsRays x) (v : V) : conG x (bases 𝔾) (fun _ _ _ => 1) v =
    numBases 𝔾 v * ∑ u ∈ partners 𝔾 v, (numBases 𝔾 u : ℝ)
      + ((numBases 𝔾 v : ℝ) - 1) * ∑ u ∈ mates 𝔾 v, ((numBases 𝔾 u : ℝ) - 1) := by
  have hr : ((basesAt (bases 𝔾) v).card : ℝ) = numBases 𝔾 v := rfl
  rw [conG_eq hx.ne_zero]
  simp only [mul_one, sum_adj]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := basesAt (bases 𝔾) v) (t := mates 𝔾 v)]
  congr 1
  · rw [Finset.sum_congr rfl (g := fun _ => ∑ u ∈ partners 𝔾 v, (numBases 𝔾 u : ℝ)), Finset.sum_const, nsmul_eq_mul, hr]
    intro B hB
    obtain ⟨b1, b2⟩ := mem_basesAt.1 hB
    exact Finset.sum_congr rfl fun u hu => by rw [free_partner hx (mem_par.1 hu) b1 b2]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨huv, A, hA, hvA, huA⟩ := mate_base hu
    have hAm : A ∈ basesAt (bases 𝔾) v := mem_basesAt.2 ⟨hA, hvA⟩
    have h3 : ∀ B ∈ (basesAt (bases 𝔾) v).erase A, (free x B u : ℝ) = (numBases 𝔾 u : ℝ) - 1 := by
      intro B hB
      obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hB
      obtain ⟨b3, b4⟩ := mem_basesAt.1 b2
      have := free_mate hx hA b3 hvA b4 b1.symm huA huv
      rw [← this]; push_cast; ring
    rw [← Finset.add_sum_erase _ _ hAm, free_self huA, Finset.sum_congr rfl h3, Finset.sum_const,
      Finset.card_erase_of_mem hAm, nsmul_eq_mul, Nat.cast_zero, zero_add,
      Nat.cast_sub (Finset.card_pos.2 ⟨A, hAm⟩), hr, Nat.cast_one]

/-- **The untouched pairs of bases**: all pairs, without those with a common ray and those with a contact. -/
theorem untouched_eq (hx : BowTies.IsRays x) : (untouched x (bases 𝔾) : ℝ) =
    ((bases 𝔾).card.choose 2 : ℝ) - ∑ v, ((numBases 𝔾 v).choose 2 : ℝ)
      - (∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v) / 2 := by
  have hT : Bases x (bases 𝔾) := bases_ok
  have h55 : ∑ P ∈ (bases 𝔾).powersetCard 2, (1 : ℝ) = ((bases 𝔾).card.choose 2 : ℝ) := by
    rw [Finset.sum_const, Finset.card_powersetCard]; simp
  have hsh : ∑ P ∈ (bases 𝔾).powersetCard 2, (if ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C then (0 : ℝ) else 1) =
      ∑ v, ((numBases 𝔾 v).choose 2 : ℝ) := by
    have h1 : ∑ v, ((numBases 𝔾 v).choose 2 : ℝ) =
        ∑ v, ∑ P ∈ (bases 𝔾).powersetCard 2, if ∀ B ∈ P, v ∈ B then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have h2 : ∑ P ∈ (bases 𝔾).powersetCard 2, (if ∀ B ∈ P, v ∈ B then (1 : ℝ) else 0) =
          (((basesAt (bases 𝔾) v).powersetCard 2).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext P
        simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff, mem_basesAt]
        constructor
        · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨fun B hB => ⟨h2 hB, h4 B hB⟩, h3⟩
        · rintro ⟨h2, h3⟩; exact ⟨⟨fun B hB => (h2 hB).1, h3⟩, fun B hB => (h2 hB).2⟩
      rw [h2, Finset.card_powersetCard]; rfl
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨hPT, hP2⟩ := Finset.mem_powersetCard.1 hP
    obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 hP2
    have hB := hT B (hPT (by simp))
    have hC := hT C (hPT (by simp))
    have e : ∀ v, (∀ D ∈ ({B, C} : Finset (Finset V)), v ∈ D) ↔ v ∈ B ∩ C := by intro v; simp
    simp only [e]
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hi := inter_le hx hB hC hBC
    split_ifs with h
    · have : B ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.1 (h B (by simp) C (by simp) hBC)
      rw [this]; simp
    · have : (B ∩ C).card ≠ 0 := by
        intro h0
        refine h fun D hD F hF hDF => ?_
        have hd := Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 h0)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD hF
        rcases hD with rfl | rfl <;> rcases hF with rfl | rfl
        exacts [absurd rfl hDF, hd, hd.symm, absurd rfl hDF]
      rw [show (B ∩ C).card = 1 by omega]; simp
  -- pairs with a contact
  have hco : ∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v = ∑ P ∈ (bases 𝔾).powersetCard 2,
      (if ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C then (if P ∈ pairsU x (bases 𝔾) then (0 : ℝ) else 2) else 0) := by
    rw [sum_conG, Finset.sum_filter, sum_offDiag]
    refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨hPT, hP2⟩ := Finset.mem_powersetCard.1 hP
    obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 hP2
    have hB := hT B (hPT (by simp))
    have hC := hT C (hPT (by simp))
    rw [offDiag_pair hBC]
    have hiff : (∀ D ∈ ({B, C} : Finset (Finset V)), ∀ F ∈ ({B, C} : Finset (Finset V)), D ≠ F → Disjoint D F) ↔
        Disjoint B C := by
      constructor
      · exact fun h => h B (by simp) C (by simp) hBC
      · intro h D hD F hF hDF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD hF
        rcases hD with rfl | rfl <;> rcases hF with rfl | rfl
        exacts [absurd rfl hDF, h, h.symm, absurd rfl hDF]
    simp only [hiff, disjoint_comm (a := C)]
    by_cases hd : Disjoint B C
    · simp only [hd, ite_true]
      by_cases hc : ∃ b ∈ B, ∃ c ∈ C, ⟪x b, x c⟫_ℝ = 0
      · obtain ⟨b, hb, c, hc, h0⟩ := hc
        have : ({B, C} : Finset (Finset V)) ∉ pairsU x (bases 𝔾) := by
          intro hm
          rw [mem_pairsU] at hm
          exact (hm.2 B (by simp) C (by simp) hBC).2 b hb c hc h0
        simp only [this, ite_false]
        rw [KKG_eq hx hB hC hd hb hc h0, KKG_eq hx hC hB hd.symm hc hb (by rw [real_inner_comm]; exact h0)]
        norm_num
      · push Not at hc
        have : ({B, C} : Finset (Finset V)) ∈ pairsU x (bases 𝔾) := by
          rw [mem_pairsU]
          refine ⟨hP, fun D hD F hF hDF => ⟨hiff.2 hd D hD F hF hDF, ?_⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hD hF
          rcases hD with rfl | rfl <;> rcases hF with rfl | rfl
          · exact absurd rfl hDF
          · exact hc
          · intro b hb c hc'; rw [real_inner_comm]; exact hc c hc' b hb
          · exact absurd rfl hDF
        simp only [this, ite_true]
        rw [KKG_zero hc, KKG_zero (fun b hb c hc' => by rw [real_inner_comm]; exact hc c hc' b hb)]
        norm_num
    · simp [hd]
  have hU : (untouched x (bases 𝔾) : ℝ) = ∑ P ∈ (bases 𝔾).powersetCard 2,
      if P ∈ pairsU x (bases 𝔾) then (1 : ℝ) else 0 := by
    have h1 : untouched x (bases 𝔾) = (pairsU x (bases 𝔾)).card := rfl
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext P
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨(mem_pairsU.1 h).1, h⟩, fun h => h.2⟩
  rw [hU, hco, ← hsh, ← h55, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases h1 : P ∈ pairsU x (bases 𝔾)
  · have : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C := fun B hB C hC h => ((mem_pairsU.1 h1).2 B hB C hC h).1
    rw [ite_eq_left h1, ite_eq_left this, ite_eq_left this, ite_eq_left h1]; norm_num
  · by_cases h2 : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, ite_eq_right h1]; norm_num
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]; norm_num

end ThreeStars
