import SixCycles.Turn
import TwoWinners.Main
import ReflectedRepairs.Cover

/-!
# Winners of four loose bases (046c, section 5)

Four disjoint bases and two forbidden rays: some direction has no forbidden winner and no two winners at a right angle.  A forbidden ray wins for one
third of the directions, and two of the bases have winners at a right angle for at most `2A`; `2/3 + 6 · 2A < 1`.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace SixCycles

open TwoWinners
open TakeOver (share)
open Turns (nx nx_sq nx_norm nx_zero)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The directions at which `b` wins a base of the list. -/
def Wins (x : V → E) (T : Finset (Finset V)) (b : V) : Set E := {p | ∃ t ∈ T, Winner (fun v => share p (x v)) t b}

lemma measurable_Wins (b : V) : MeasurableSet (Wins x T b) := by
  have : ∀ (t : Finset V) (v : V), MeasurableSet {p : E | Winner (fun v => share p (x v)) t v} := by
    intro t v
    have e : {p : E | Winner (fun v => share p (x v)) t v} = {p | v ∈ t} ∩ ⋂ w ∈ t, ⋂ _ : w ≠ v, {p | share p (x w) < share p (x v)} := by
      ext p; simp [Winner]
    rw [e]
    exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun w _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (TakeOver.continuous_share _).measurable (TakeOver.continuous_share _).measurable)
  have e : Wins x T b = ⋃ t ∈ T, {p : E | Winner (fun v => share p (x v)) t b} := by ext p; simp [Wins]
  rw [e]; exact Finset.measurableSet_biUnion _ fun t _ => this t b

/-- A ray of disjoint bases wins for at most one third of the directions. -/
lemma wins_le (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (dis : ∀ s ∈ T, ∀ t ∈ T, ∀ v, v ∈ s → v ∈ t → s = t) (b : V) :
    PatternRule.dir.real (Wins x T b) ≤ 1 / 3 := by
  by_cases h : ∃ t ∈ T, b ∈ t
  · obtain ⟨t, ht, bt⟩ := h
    obtain ⟨m, n, -, e, fr⟩ := mates hT ht bt hx
    have hm : m ∈ t.erase b := by rw [e]; simp
    have hn : n ∈ t.erase b := by rw [e]; simp
    rw [Finset.mem_erase] at hm hn
    rw [← NoFourfold.sh_Win fr, ← PatternRule.dir_real]
    refine measureReal_mono ?_
    rintro p ⟨s, hs, hb, hw⟩
    obtain rfl := dis s hs t ht b hb bt
    simp only [share_nx] at hw
    exact ⟨hw m hm.2 hm.1, hw n hn.2 hn.1⟩
  · have : Wins x T b = ∅ := Set.eq_empty_of_forall_notMem fun p ⟨t, ht, hb, _⟩ => h ⟨t, ht, hb⟩
    rw [this, measureReal_empty]; norm_num

/-- **A good direction.** -/
theorem loose_choice [Finite V] [Nonempty V] (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (dis : ∀ s ∈ T, ∀ t ∈ T, ∀ v, v ∈ s → v ∈ t → s = t)
    (c4 : T.card ≤ 4) {bad : Finset V} (b2 : bad.card ≤ 2) :
    ∃ f : Finset V → V, (∀ t ∈ T, f t ∈ t ∧ f t ∉ bad) ∧ ∀ s ∈ T, ∀ t ∈ T, ¬(orthGraph x).Adj (f s) (f t) := by
  by_contra hc
  have : IsProbabilityMeasure PatternRule.dir := inferInstance
  -- at almost every direction something is wrong
  have cov : ∀ᵐ p ∂PatternRule.dir, (∃ b ∈ bad, p ∈ Wins x T b) ∨ ∃ q ∈ contacts x T, p ∈ Both x q := by
    have h : ∀ᵐ p ∂(volume : Measure E), ∀ v u, (orthGraph x).Adj v u → share p (x v) ≠ share p (x u) := by
      rw [ae_all_iff]; intro v
      rw [ae_all_iff]; intro u
      by_cases hvu : (orthGraph x).Adj v u
      · have := TakeOver.ties_null (hx.ne_zero v) (hx.ne_zero u) hvu.2
        rw [ae_iff]
        simpa [hvu] using this
      · simp [hvu]
    refine TakeOver.dir_ac.ae_le ?_
    filter_upwards [h] with p hp
    by_contra no
    push Not at no
    have win : ∀ t : Finset V, ∃ v, t ∈ T → Winner (fun v => share p (x v)) t v := fun t => by
      by_cases ht : t ∈ T
      · obtain ⟨v, vt, hv⟩ := t.exists_max_image (fun v => share p (x v)) (Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num))
        exact ⟨v, fun _ => ⟨vt, fun w hw n => lt_of_le_of_ne (hv w hw) (hp w v ((hT t ht).isClique hw vt n))⟩⟩
      · exact ⟨Classical.arbitrary V, fun h => absurd h ht⟩
    choose f hf using win
    refine hc ⟨f, fun t ht => ⟨(hf t ht).1, fun hb => no.1 _ hb ⟨t, ht, hf t ht⟩⟩, fun s hs t ht adj => ?_⟩
    by_cases st : s = t
    · subst st; exact adj.ne rfl
    · exact no.2 ((s, t), f s, f t) (mem_contacts.2 ⟨hs, ht, Finset.disjoint_left.2 fun v v1 v2 => st (dis s hs t ht v v1 v2), (hf s hs).1, (hf t ht).1, adj⟩)
        ⟨hf s hs, hf t ht⟩
  have I : ∀ q ∈ contacts x T, Integrable ((Both x q).indicator fun _ => (1 : ℝ)) PatternRule.dir := fun q _ =>
    (integrable_const _).indicator (measurable_Both q)
  have J : ∀ b ∈ bad, Integrable ((Wins x T b).indicator fun _ => (2 : ℝ)) PatternRule.dir := fun b _ =>
    (integrable_const _).indicator (measurable_Wins b)
  have two : (2 : ℝ) ≤ ∑ b ∈ bad, 2 * PatternRule.dir.real (Wins x T b) + ∑ q ∈ contacts x T, PatternRule.dir.real (Both x q) := by
    calc (2 : ℝ) = ∫ _, 2 ∂PatternRule.dir := by simp
      _ ≤ ∫ p, (∑ b ∈ bad, (Wins x T b).indicator (fun _ => (2 : ℝ)) p + ∑ q ∈ contacts x T, (Both x q).indicator (fun _ => (1 : ℝ)) p) ∂PatternRule.dir := by
          refine integral_mono_ae (integrable_const _) ((integrable_finsetSum _ J).add (integrable_finsetSum _ I)) ?_
          filter_upwards [cov] with p hp
          have n1 : 0 ≤ ∑ b ∈ bad, (Wins x T b).indicator (fun _ => (2 : ℝ)) p := Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_two) _
          have n2 : 0 ≤ ∑ q ∈ contacts x T, (Both x q).indicator (fun _ => (1 : ℝ)) p :=
            Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
          rcases hp with ⟨b, hb, hpb⟩ | ⟨q, hq, hpq⟩
          · have := Finset.single_le_sum (f := fun b => (Wins x T b).indicator (fun _ => (2 : ℝ)) p) (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_two) _) hb
            simp only [Set.indicator_of_mem hpb] at this
            linarith
          · have : ∑ r ∈ ({q, flip q} : Finset _), (Both x r).indicator (fun _ => (1 : ℝ)) p = 2 := by
              rw [Finset.sum_pair (flip_ne hq).symm, Set.indicator_of_mem hpq,
                Set.indicator_of_mem (show p ∈ Both x (flip q) from ⟨hpq.2, hpq.1⟩)]; norm_num
            have le : ∑ r ∈ ({q, flip q} : Finset _), (Both x r).indicator (fun _ => (1 : ℝ)) p ≤ _ :=
              Finset.sum_le_sum_of_subset_of_nonneg (t := contacts x T) (fun r hr => by
                rcases Finset.mem_insert.1 hr with rfl | hr
                · exact hq
                · rw [Finset.mem_singleton.1 hr]; exact flip_mem hq) fun r _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
            linarith
      _ = _ := by
          rw [integral_add (integrable_finsetSum _ J) (integrable_finsetSum _ I), integral_finsetSum _ I, integral_finsetSum _ J]
          congr 1
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [integral_indicator (measurable_Wins b)]; simp [mul_comm]
          · refine Finset.sum_congr rfl fun q _ => ?_
            rw [integral_indicator (measurable_Both q)]; simp
  have l1 : ∑ b ∈ bad, 2 * PatternRule.dir.real (Wins x T b) ≤ 4 / 3 := by
    have := Finset.sum_le_card_nsmul bad (fun b => 2 * PatternRule.dir.real (Wins x T b)) (2 / 3) fun b _ => by linarith [wins_le hx hT dis b]
    rw [nsmul_eq_mul] at this
    have c : (bad.card : ℝ) ≤ 2 := by exact_mod_cast b2
    linarith
  have l2 : ∑ q ∈ contacts x T, PatternRule.dir.real (Both x q) ≤ 12 * (311050 / 10 ^ 7) := by
    have := Finset.sum_le_card_nsmul (contacts x T) (fun q => PatternRule.dir.real (Both x q)) (311050 / 10 ^ 7) fun q hq => by
      have b := both_le price_weak hx hT hq
      have t : ∀ A a b, 0 ≤ TwoWinners.turn x A a b := fun A a b => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two
      linarith [t q.1.1 q.2.1 q.2.2, t q.1.2 q.2.2 q.2.1]
    rw [nsmul_eq_mul, card_contacts hx hT] at this
    have c : numContacts x T ≤ 6 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_choose 2 c4).trans (by decide)
    have c : (numContacts x T : ℝ) ≤ 6 := by exact_mod_cast c
    push_cast at this
    linarith
  linarith

end SixCycles
