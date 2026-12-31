import LensEstimate.Three
import LensEstimate.Rewards

/-!
# Inequality (4), at least 38 contacts, and the case of exactly 38 contacts
-/

open scoped InnerProductSpace
open TriangleRules Classical

namespace LensEstimate

open Turns hiding mates
open TwoAverages (partners marks numContacts Con)
open ExceptionalTurn

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- A sum over ordered missing pairs is twice the sum over the missing pairs. -/
theorem sum_MM_JB (f : ℝ → ℝ) : ∑ q ∈ MM x T, f (JB φ4 x q.1 q.2) = 2 * ∑ S ∈ pairsU x T, f (JP φ4 x S) := by
  unfold MM
  rw [Finset.sum_filter, TurnsHarmonic.sum_offDiag, pairsU, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hS).2
  rw [TurnsHarmonic.offDiag_pair hBC, JP_pair hBC]
  have sy : (Disjoint C B ∧ ∀ b ∈ C, ∀ c ∈ B, ⟪x b, x c⟫_ℝ ≠ 0) ↔ (Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0) := by
    rw [disjoint_comm]
    exact and_congr_right fun _ => ⟨fun h b hb c hc => by rw [real_inner_comm]; exact h c hc b hb,
      fun h b hb c hc => by rw [real_inner_comm]; exact h c hc b hb⟩
  have co : (∀ B' ∈ ({B, C} : Finset (Finset V)), ∀ C' ∈ ({B, C} : Finset (Finset V)), B' ≠ C' →
      Disjoint B' C' ∧ ∀ b ∈ B', ∀ c ∈ C', ⟪x b, x c⟫_ℝ ≠ 0) ↔ (Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0) := by
    constructor
    · intro h; exact h B (by simp) C (by simp) hBC
    · intro h B' hB' C' hC' hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB' hC'
      rcases hB' with rfl | rfl <;> rcases hC' with rfl | rfl
      · exact absurd rfl hne
      · exact h
      · exact sy.2 h
      · exact absurd rfl hne
  dsimp only
  simp only [sy, co]
  split_ifs
  · rw [JB_comm C B]; ring
  · ring

/-- **Inequality (4).** -/
theorem inequality_four : InequalityFour := by
  intro V x T h unc P hP
  have h3 := inequality_three x T h unc
  obtain ⟨hx, hT, h11, hd, -⟩ := h
  have e1 : ∑ q ∈ MM x T, max 0 (2 - (21 / 4 - TurnsHarmonic.Jp x q.1 q.2)) = 2 * ∑ S ∈ pairsU x T, max 0 (2 - (21 / 4 - JP φ4 x S)) := by
    rw [← sum_MM_JB fun j => max 0 (2 - (21 / 4 - j))]
    exact Finset.sum_congr rfl fun q hq => by
      have := (mem_MM.1 hq).1; rw [JB_four hx.ne_zero hT this.1 this.2.1]
  change _ ≤ _ - 498 * ((∑ q ∈ MM x T, max 0 (2 - (21 / 4 - TurnsHarmonic.Jp x q.1 q.2))) / 2) at h3
  rw [e1] at h3
  -- the prices
  have pr := prices_general mu38_add hx hT
  -- all turns
  have dis1 : ∀ A ∈ T, ∀ v ∈ A, ∀ A' ∈ T, ∀ v' ∈ A', ∀ p ∈ P A v, ∀ q ∈ P A' v', p.m = q.m → A = A' ∧ v = v' := by
    intro A hA v hv A' hA' v' hv' p hp q hq e
    have a := ((hP A hA v hv).2 p hp).1
    have b := ((hP A' hA' v' hv').2 q hq).1
    have ev : v = v' := by rw [← a, ← b, e]
    refine ⟨?_, ev⟩
    by_contra ne
    exact Finset.disjoint_left.1 (hd A hA A' hA' ne) hv (ev ▸ hv')
  let PP := T.biUnion fun A => A.biUnion fun v => P A v
  have mPP : ∀ {p}, p ∈ PP ↔ ∃ A ∈ T, ∃ v ∈ A, p ∈ P A v := fun {p} => by simp only [PP, Finset.mem_biUnion]
  have sPP : ∑ p ∈ PP, rewL (sT x p) (tT x p) (uT x p) = ∑ A ∈ T, ∑ v ∈ A, ∑ p ∈ P A v, rewL (sT x p) (tT x p) (uT x p) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun A hA => Finset.sum_biUnion ?_
      intro v hv v' hv' ne
      rw [Function.onFun, Finset.disjoint_left]
      exact fun p hp hq => ne (dis1 A hA v hv A hA v' hv' p hp p hq rfl).2
    · intro A hA A' hA' ne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hq
      obtain ⟨v, hv, hp⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨v', hv', hq⟩ := Finset.mem_biUnion.1 hq
      exact ne (dis1 A hA v hv A' hA' v' hv' p hp p hq rfl).1
  have tl : TurnList x T PP := by
    refine ⟨fun p hp => ?_, fun p hp q hq e1 e2 => ?_⟩
    · obtain ⟨A, hA, v, hv, hp⟩ := mPP.1 hp; exact (hP A hA v hv).1.1 p hp
    · obtain ⟨A, hA, v, hv, hp⟩ := mPP.1 hp
      obtain ⟨A', hA', v', hv', hq⟩ := mPP.1 hq
      obtain ⟨rfl, rfl⟩ := dis1 A hA v hv A' hA' v' hv' p hp q hq e1
      exact (hP A hA v hv).1.2 p hp q hq e1 e2
  have rw' := rewards hx hT tl
  rw [sPP] at rw'
  -- the harmonic
  have ha : ∀ n ∈ ({2} : Finset ℕ), (0 : ℝ) ≤ (fun _ => 1) n := fun _ _ => zero_le_one
  have mg := missing_ge (N := {2}) (a := fun _ => 1) ha hx.ne_zero hT
  have sh0 : ∑ q ∈ T.offDiag with ¬Disjoint q.1 q.2, JB φ4 x q.1 q.2 = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨a, b, c⟩ := Finset.mem_offDiag.1 h1
    exact absurd (hd _ a _ b c) h2
  rw [D_four, otherJ, kinds, sh0, h11] at mg
  -- the two payments
  have two : ∑ S ∈ pairsU x T, max 0 (2 - (21 / 4 - JP φ4 x S)) - ∑ S ∈ pairsU x T, max 0 (21 / 4 - JP φ4 x S - 2) =
      ∑ S ∈ pairsU x T, JP φ4 x S - 13 / 4 * untouched x T := by
    have hU : (untouched x T : ℝ) = ∑ _S ∈ pairsU x T, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [hU, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    generalize JP φ4 x S = j
    rcases le_total (21 / 4 - j) 2 with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have tot : ∑ A ∈ T, ∑ v ∈ A, score38 x T A v (P A v) = ∑ A ∈ T, ∑ v ∈ A, cost x T A v +
      ∑ A ∈ T, ∑ v ∈ A, ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, mu38 (TurnsHarmonic.Fend x A v y) (TurnsHarmonic.Fend x B y v)
      - 498 * ∑ A ∈ T, ∑ v ∈ A, ∑ p ∈ P A v, rewL (sT x p) (tT x p) (uT x p) := by
    unfold score38
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [tot, pr]
  push_cast at mg
  linarith

/-- `U + N = 55`. -/
theorem missing_count (h : Eleven x T) : untouched x T + numContacts x T = 55 := by
  obtain ⟨hx, hT, h11, hd, -⟩ := h
  have h1 := Finset.sum_congr (rfl : T = T) fun A hA => miss_degree hx hT hd hA
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, TwoAverages.sum_partners hx hT] at h1
  have h2 : ∑ A ∈ T, missAt x T A = 2 * untouched x T := by
    have a := sum_MM_fst (x := x) (T := T) fun _ => 1
    have b := missing_ordered (x := x) (T := T)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at a
    have c : ((∑ A ∈ T, missAt x T A : ℕ) : ℝ) = ((2 * untouched x T : ℕ) : ℝ) := by push_cast; rw [← a, ← b]; rfl
    exact_mod_cast c
  rw [h2] at h1
  simp only [Finset.sum_const, smul_eq_mul, h11] at h1
  omega

lemma turnsAt_empty (A : Finset V) (v : V) : TurnsAt x T A v ∅ := ⟨⟨by simp, by simp⟩, by simp⟩

/-- **The sum of (5)**, with savings `s A v` below the bound at single rays. -/
theorem total (h : Eleven x T) (unc : GraphUncolourable (orthGraph x) T) (s : Finset V → V → ℝ)
    (hs : ∀ A ∈ T, ∀ v ∈ A, ∃ P, TurnsAt x T A v P ∧ score38 x T A v P ≤ 27735 + 5130 * (((partners x T A v).card : ℝ) - 2) - s A v) :
    (10 : ℝ) ^ 6 + ∑ A ∈ T, ∑ v ∈ A, s A v ≤ 999807.75 + 8641.5 * ((numContacts x T : ℝ) - 37) := by
  choose! P h1 h2 using hs
  have h4 := inequality_four x T h unc P h1
  have h5 := Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun v hv => h2 A hA v hv
  have c := missing_count h
  have c' : (untouched x T : ℝ) = 55 - numContacts x T := by
    have : (untouched x T : ℝ) + numContacts x T = 55 := by exact_mod_cast c
    linarith
  have m := TwoAverages.sum_partners h.rays h.bases
  have m' : ∑ A ∈ T, ∑ v ∈ A, ((partners x T A v).card : ℝ) = 2 * numContacts x T := by exact_mod_cast m
  have k : ∑ A ∈ T, ∑ v ∈ A, (27735 + 5130 * (((partners x T A v).card : ℝ) - 2) - s A v) =
      33 * 17475 + 5130 * (2 * numContacts x T) - ∑ A ∈ T, ∑ v ∈ A, s A v := by
    have : ∀ A ∈ T, ∑ v ∈ A, (27735 + 5130 * (((partners x T A v).card : ℝ) - 2) - s A v) =
        3 * 17475 + 5130 * ∑ v ∈ A, ((partners x T A v).card : ℝ) - ∑ v ∈ A, s A v := by
      intro A hA
      rw [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, (h.bases A hA).card_eq]
      have : ∑ v ∈ A, 5130 * (((partners x T A v).card : ℝ) - 2) = ∑ v ∈ A, 5130 * ((partners x T A v).card : ℝ) - 3 * 10260 := by
        rw [Finset.sum_congr rfl fun v _ => (by ring : 5130 * (((partners x T A v).card : ℝ) - 2) = 5130 * ((partners x T A v).card : ℝ) - 10260),
          Finset.sum_sub_distrib, Finset.sum_const, (h.bases A hA).card_eq]; norm_num
      rw [this]; norm_num; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum T (fun A => ∑ v ∈ A, ((partners x T A v).card : ℝ)) 5130, m', Finset.sum_const, h.card]
    norm_num
  rw [k] at h5
  rw [c'] at h4
  norm_num at h4 h5 ⊢
  linarith

/-- **The row `m = 0`** of the table, `4513 + 3020`, no hypothesis. -/
theorem zero_row (hx : BowTies.IsRays x) (hT : Bases x T) {A : Finset V} (hA : A ∈ T) {v : V} (hv : v ∈ A)
    (h : (partners x T A v).card = 0) : score38 x T A v ∅ ≤ 4513 + 3020 := by
  have hp : partners x T A v = ∅ := Finset.card_eq_zero.1 h
  have w : Wb x T A v = ∅ := by unfold Wb; rw [hp]; ext p; simp
  have e := Ev_le (T := T) hx.ne_zero (hT A hA) (r := 13 / 80) (by norm_num) (by norm_num) hv
  have c : (9867 / 10000 : ℝ) ≤ √(1 - (13 / 80 : ℝ) ^ 2) := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  unfold score38 cost
  rw [w, hp]
  norm_num at e c ⊢
  linarith

/-- (5) at every ray. -/
theorem local_all (H : LocalBound) {V : Type} (x : V → E) (T : Finset (Finset V)) (h : Eleven x T) (A : Finset V) (hA : A ∈ T) (v : V) (hv : v ∈ A) :
    ∃ P, TurnsAt x T A v P ∧ score38 x T A v P ≤ 27735 + 5130 * (((partners x T A v).card : ℝ) - 2) := by
  by_cases m0 : (partners x T A v).card = 0
  · exact ⟨∅, turnsAt_empty A v, (zero_row h.rays h.bases hA hv m0).trans (by rw [m0]; norm_num)⟩
  · exact H x T h A hA v hv m0

theorem disjointCase (H : LocalBound) : DisjointCase := by
  intro V x T h unc
  have t := total h unc (fun _ _ => 0) fun A hA v hv => by
    obtain ⟨P, h1, h2⟩   := local_all H x T h A hA v hv
    exact ⟨P, h1, by linarith⟩
  simp only [Finset.sum_const_zero, add_zero] at t
  by_contra hn
  have : (numContacts x T : ℝ) ≤ 37 := by exact_mod_cast (by omega : numContacts x T ≤ 37)
  norm_num at t
  linarith

theorem thirtyEight (H : LocalBound) (S : SharingCase) : ThirtyEight := by
  intro V x T hx hT h11 unc
  by_cases hd : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B
  · exact disjointCase H x T ⟨hx, fun B hB => (hT B).1 hB, h11, hd, fun B _ hB => (hT B).2 hB⟩ unc
  · push Not at hd
    obtain ⟨A, hA, B, hB, h⟩ := hd
    exact S x T hx hT h11 ⟨A, hA, B, hB, h⟩ unc

/-! ### Exactly 38 -/

/-- The savings in the table. -/
noncomputable def save (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : ℝ :=
  if (partners x T A v).card = 0 then 9942 else if (partners x T A v).card = 1 then 4260
  else if (partners x T A v).card = 2 ∧ OneQuarter x T A v then 7287
  else if (partners x T A v).card = 3 ∧ OneQuarter x T A v then 9160 else 0

lemma save_nonneg (A : Finset V) (v : V) : 0 ≤ save x T A v := by unfold save; split_ifs <;> norm_num

theorem exactly38 (H : LocalTable) : Exactly38 := by
  intro V x T h unc hN
  have t := total h unc (save x T) fun A hA v hv => by
    obtain ⟨P, h1, h2⟩ := local_all H.1 x T h A hA v hv
    obtain ⟨k1, k2, k3⟩ := H.2 x T h A hA v hv
    by_cases m0 : (partners x T A v).card = 0
    · refine ⟨∅, turnsAt_empty A v, (zero_row h.rays h.bases hA hv m0).trans ?_⟩
      unfold save; rw [ite_eq_left m0, m0]; norm_num
    by_cases m1 : (partners x T A v).card = 1
    · refine ⟨∅, turnsAt_empty A v, (k1 m1).trans ?_⟩
      unfold save; rw [ite_eq_right m0, ite_eq_left m1, m1]; norm_num
    by_cases m2 : (partners x T A v).card = 2 ∧ OneQuarter x T A v
    · refine ⟨∅, turnsAt_empty A v, (k2 m2.1 m2.2).trans ?_⟩
      unfold save; rw [ite_eq_right m0, ite_eq_right m1, ite_eq_left m2, m2.1]; norm_num
    by_cases m3 : (partners x T A v).card = 3 ∧ OneQuarter x T A v
    · refine ⟨∅, turnsAt_empty A v, (k3 m3.1 m3.2).trans ?_⟩
      unfold save; rw [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2, ite_eq_left m3, m3.1]; norm_num
    refine ⟨P, h1, h2.trans ?_⟩
    unfold save; rw [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3, sub_zero]
  rw [hN, Finset.sum_sigma'] at t
  norm_num at t
  have sum' : ∑ o ∈ T.sigma fun A => A, save x T o.1 o.2 ≤ 33797 / 4 := by linarith
  have one : ∀ o : Finset V × V, o.1 ∈ T ∧ o.2 ∈ o.1 → save x T o.1 o.2 ≤ 33797 / 4 := fun o ho =>
    (Finset.single_le_sum (f := fun o : (_ : Finset V) × V => save x T o.1 o.2) (fun _ _ => save_nonneg _ _)
      (Finset.mem_sigma.2 ho : (⟨o.1, o.2⟩ : (_ : Finset V) × V) ∈ T.sigma fun A => A)).trans sum'
  have two : ∀ o o' : Finset V × V, o.1 ∈ T ∧ o.2 ∈ o.1 → o'.1 ∈ T ∧ o'.2 ∈ o'.1 → o ≠ o' → save x T o.1 o.2 + save x T o'.1 o'.2 ≤ 33797 / 4 := by
    intro o o' ho ho' ne
    refine le_trans ?_ sum'
    have ne' : (⟨o.1, o.2⟩ : (_ : Finset V) × V) ≠ ⟨o'.1, o'.2⟩ := fun e => by
      have e1 := congrArg Sigma.fst e; have e2 := congrArg Sigma.snd e
      exact ne (Prod.ext e1 e2)
    rw [← Finset.sum_pair (f := fun o : (_ : Finset V) × V => save x T o.1 o.2) ne']
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => save_nonneg _ _
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact Finset.mem_sigma.2 ho
    · rw [Finset.mem_singleton.1 hq]; exact Finset.mem_sigma.2 ho'
  have v1 : ∀ o : Finset V × V, (partners x T o.1 o.2).card = 1 → save x T o.1 o.2 = 4260 := fun o h1 => by
    unfold save; rw [ite_eq_right (by omega), ite_eq_left h1]
  have v2 : ∀ o : Finset V × V, (partners x T o.1 o.2).card = 2 → OneQuarter x T o.1 o.2 → save x T o.1 o.2 = 7287 := fun o h1 h2 => by
    unfold save; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]
  refine ⟨fun o ho h0 => ?_, fun o o' ho ho' h1 h1' => ?_, fun o o' ho ho' h1 h2 q => ?_, fun o o' ho ho' h1 h1' q q' => ?_, fun o ho h3 q => ?_⟩
  · have := one o ho
    unfold save at this; rw [ite_eq_left h0] at this; norm_num at this
  · by_contra ne
    have := two o o' ho ho' ne
    rw [v1 o h1, v1 o' h1'] at this; norm_num at this
  · have := two o o' ho ho' (by rintro rfl; omega)
    rw [v1 o h1, v2 o' h2 q] at this; norm_num at this
  · by_contra ne
    have := two o o' ho ho' ne
    rw [v2 o h1 q, v2 o' h1' q'] at this; norm_num at this
  · have h3 : (partners x T o.1 o.2).card = 3 := h3
    have := one o ho
    unfold save at this
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h => by omega), ite_eq_left ⟨h3, q⟩] at this
    norm_num at this

end LensEstimate
