import ManyMates.Flat

/-!
# Families with `N` bases inside a system with eleven: the setting, and the count of the contacts

`Bounded x N`: what sections 3 and 4 of 055d use about the ten bases that are left.  The family itself has a colouring, so the bounds
for `k` cannot be derived from it: they come from the system with eleven bases (`Delete.lean`).  The proofs of `contacts_at` and
`untouched_eq` are those of `ManyMates` (`Flat.lean`), where the structure also contains "no colouring"; that part is not used.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeForced

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq
open Turns hiding mates
open SharedWinner (basesAt Shared)
open WeightedWinners EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E} {N : ℕ}

local notation "𝔾" => orthGraph x

/-- **The setting of the estimates**: rays in one base or two, `N` bases, and the bounds of 031 for `k = z + m + q`. -/
structure Bounded (x : V → E) (N : ℕ) : Prop where
  rays : BowTies.IsRays x
  flat : Flat (orthGraph x)
  card : (bases (orthGraph x)).card = N
  kk_centre : ∀ {v : V}, IsShared (orthGraph x) v → kk (orthGraph x) v ≤ 4
  kk_private : ∀ {v : V}, ¬IsShared (orthGraph x) v → kk (orthGraph x) v ≤ 5
  pair : ∀ {v u : V}, Partner (orthGraph x) v u → kk (orthGraph x) v + kk (orthGraph x) u ≤ 7

/-- The systems of 040d, 042c. -/
theorem Bounded.of_flat11 (S : ManyMates.Flat11 x) : Bounded x 11 :=
  ⟨S.rays, S.flat, S.eleven, fun h => S.kk_centre h, fun h => S.kk_private h, fun h => S.pair h⟩

theorem Bounded.sq (S : Bounded x N) : NoSquare 𝔾 := noSq S.rays

/-! ### Counting the pairs of bases -/

/-- The number of contacts at `v`. -/
theorem contacts_at (S : Bounded x N) (v : V) : conG x (bases 𝔾) (fun _ _ _ => 1) v =
    if IsShared 𝔾 v then 2 * mq x v + zz 𝔾 v else mq x v := by
  have hx := S.rays
  have hr : ((basesAt (bases 𝔾) v).card : ℝ) = if IsShared 𝔾 v then 2 else 1 := numBases_ite S.flat v
  have h1 : conG x (bases 𝔾) (fun _ _ _ => 1) v = (basesAt (bases 𝔾) v).card * mq x v +
      ∑ u ∈ mates 𝔾 v, ∑ B ∈ basesAt (bases 𝔾) v, (free x B u : ℝ) := by
    rw [conG_eq hx.ne_zero]
    simp only [mul_one, sum_adj]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := basesAt (bases 𝔾) v) (t := mates 𝔾 v)]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => mq x v), Finset.sum_const, nsmul_eq_mul]
    intro B hB
    obtain ⟨b1, b2⟩ := mem_basesAt.1 hB
    exact Finset.sum_congr rfl fun u hu => by rw [free_partner hx (mem_par.1 hu) b1 b2]
  have h2 : ∀ u ∈ mates 𝔾 v, ∑ B ∈ basesAt (bases 𝔾) v, (free x B u : ℝ) =
      if IsShared 𝔾 v ∧ IsShared 𝔾 u then 1 else 0 := by
    intro u hu
    obtain ⟨huv, A, hA, hvA, huA⟩ := mate_base hu
    have hAm : A ∈ basesAt (bases 𝔾) v := mem_basesAt.2 ⟨hA, hvA⟩
    have h3 : ∀ B ∈ (basesAt (bases 𝔾) v).erase A, (free x B u : ℝ) = if IsShared 𝔾 u then 1 else 0 := by
      intro B hB
      obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hB
      obtain ⟨b3, b4⟩ := mem_basesAt.1 b2
      have := free_mate hx hA b3 hvA b4 b1.symm huA huv
      rw [numBases_eq S.flat] at this
      split_ifs at this ⊢ with h
      · have : free x B u = 1 := by omega
        rw [this]; norm_num
      · have : free x B u = 0 := by omega
        rw [this]; norm_num
    rw [← Finset.add_sum_erase _ _ hAm, free_self huA, Finset.sum_congr rfl h3, Finset.sum_const,
      Finset.card_erase_of_mem hAm, nsmul_eq_mul, Nat.cast_zero, zero_add,
      Nat.cast_sub (Finset.card_pos.2 ⟨A, hAm⟩), hr]
    by_cases hv : IsShared 𝔾 v <;> by_cases hs : IsShared 𝔾 u <;> simp [hv, hs]; norm_num
  rw [h1, Finset.sum_congr rfl h2, hr]
  by_cases hv : IsShared 𝔾 v
  · simp only [hv, true_and, ite_true]
    congr 1
    rw [zz, Finset.card_filter]; push_cast; rfl
  · simp [hv]

/-- The pairs of bases: `N.choose 2` in all; `w` with a common ray; those with a contact. -/
theorem untouched_eq (S : Bounded x N) : (untouched x (bases 𝔾) : ℝ) =
    (N.choose 2 : ℝ) - (Sh 𝔾).card - (∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v) / 2 := by
  have hx := S.rays
  have hT : Bases x (bases 𝔾) := bases_ok
  have h55 : ∑ P ∈ (bases 𝔾).powersetCard 2, (1 : ℝ) = N.choose 2 := by
    rw [Finset.sum_const, Finset.card_powersetCard, S.card]; simp
  -- pairs with a common ray
  have hsh : ∑ P ∈ (bases 𝔾).powersetCard 2, (if ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C then (0 : ℝ) else 1) =
      (Sh 𝔾).card := by
    have h1 : ((Sh 𝔾).card : ℝ) = ∑ v, ∑ P ∈ (bases 𝔾).powersetCard 2, if ∀ B ∈ P, v ∈ B then (1 : ℝ) else 0 := by
      rw [Sh, Finset.card_filter]; push_cast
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
      have hn : (basesAt (bases 𝔾) v).card = if IsShared 𝔾 v then 2 else 1 := numBases_eq S.flat v
      rw [h2, Finset.card_powersetCard, hn]
      split_ifs <;> simp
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

end ThreeForced
