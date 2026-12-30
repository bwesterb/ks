import JoinedStars.Main
import TwoStarsOut.Joined

/-!
# The common saturation lemma as stated, and the consequence for eleven bases

* `commonSaturation : CommonSaturation`.
* `at_most_one_threefold`: with math-model 019 and 023: in an uncolourable system with eleven bases on 29 or more
  rays no ray lies in four bases and at most one ray lies in three.
-/

open scoped InnerProductSpace

namespace JoinedStars

open Classical TriangleRules
open NoFourfold StarBases

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

namespace Conf
variable {v w y : V} {l l' m m' : Fin 3 → V} (h : Conf x T v w y l l' m m')
include h

lemma satB_of_saturates {o : Finset V} (ho : o ∈ loose T v w) (hs : Saturates x T v o) : SatB x T l l' o := by
  intro i
  have r := h.rule i ho
  obtain ⟨a, ha, av, hb⟩ := hs _ (NoFourfold.mem_through.2 ⟨h.sv.mem i, by simp⟩)
  have p := ed_pos.2 hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact absurd rfl av
  · omega
  · omega

lemma saturating_le : saturating x T v w v ≤
    (sat x T (loose T v w) l l' y).card + (sat x T (loose T v w) l l' w).card := by
  rw [← Finset.card_union_of_disjoint h.sat_disj]
  refine Finset.card_le_card fun o ho => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ho
  have s := h.satB_of_saturates h1 h2
  have s0 := s 0
  rw [h.l0, h.l0'] at s0
  rcases Nat.eq_zero_or_pos (ed x T w o) with k | k
  · exact Finset.mem_union_left _ (mem_sat.2 ⟨h1, s, by omega⟩)
  · exact Finset.mem_union_right _ (mem_sat.2 ⟨h1, s, k⟩)

/-- A right angle between `y` and a ray of a loose base is an extra pair. -/
lemma touch_y (hT : ({v, w, y} : Finset V) ∈ T) {o : Finset V} (ho : o ∈ loose T v w)
    (hb : ∃ b ∈ o, ⟪x y, x b⟫_ℝ = 0) : 1 ≤ ed x T y o := by
  obtain ⟨b, hb, hh⟩ := hb
  obtain ⟨hoT, vo, wo⟩ := mem_loose.1 ho
  have uniq : ∀ {u : V} {s t : Finset V}, u ≠ v → u ≠ w → s ∈ T → t ∈ T → u ∈ s → u ∈ t → s = t := by
    intro u s t u1 u2 hs ht us ut
    by_contra hne
    have : 2 ≤ (through T u).card := Finset.one_lt_card.2
      ⟨s, NoFourfold.mem_through.2 ⟨hs, us⟩, t, NoFourfold.mem_through.2 ⟨ht, ut⟩, hne⟩
    rcases h.only u (shared_iff.2 this) with k | k
    exacts [u1 k, u2 k]
  have yo : y ∉ o := fun k => vo (uniq h.vy.symm h.wy.symm hT hoT (by simp) k ▸ by simp)
  refine ed_pos.2 ⟨b, hb, ⟨fun k => yo (k ▸ hb), hh⟩, fun t ht yt bt => yo ?_⟩
  rwa [uniq (fun k => vo (k ▸ hb)) (fun k => wo (k ▸ hb)) hoT ht hb bt]

/-- `JJ` counts every joined ordered pair at least once. -/
lemma le_unjoined : 30 ≤ JJ x T (loose T v w) + unjoined x T v w := by
  have c : (loose T v w).offDiag.card = 30 := by rw [Finset.offDiag_card, h.six]
  have s := Finset.card_filter_add_card_filter_not (s := (loose T v w).offDiag)
    (fun q => ∃ a ∈ q.1, ∃ b ∈ q.2, Extra (orthGraph x) T a b)
  rw [c] at s
  have : ((loose T v w).offDiag.filter fun q => ∃ a ∈ q.1, ∃ b ∈ q.2, Extra (orthGraph x) T a b).card ≤
      JJ x T (loose T v w) := by
    unfold JJ
    rw [← Finset.sum_product', Finset.card_filter]
    refine (Finset.sum_le_sum fun q _ => ?_).trans
      (Finset.sum_le_sum_of_subset (fun q hq => Finset.mem_product.2 ⟨(Finset.mem_offDiag.1 hq).1, (Finset.mem_offDiag.1 hq).2.1⟩))
    split_ifs with hq
    · exact jo_pos.2 hq
    · exact Nat.zero_le _
  unfold unjoined
  omega
end Conf

/-- **Common saturation lemma (math-model 023b).** -/
theorem commonSaturation : CommonSaturation := by
  intro V _ x T v w y D D' hS hD hD' hne yD yD' s1 s2 s1' s2' r3 q3
  obtain ⟨l, l', m, m', h⟩ := conf_of hS
  have e := loose_comm (T := T) v w
  have mem : ∀ {o}, o ∈ loose T v w → (∃ b ∈ o, ⟪x y, x b⟫_ℝ = 0) → Saturates x T v o → Saturates x T w o →
      o ∈ sat x T (loose T v w) l l' y ∩ sat x T (loose T v w) m m' y := fun {o} ho yo a b =>
    Finset.mem_inter.2 ⟨mem_sat.2 ⟨ho, h.satB_of_saturates ho a, h.touch_y hS.common ho yo⟩,
      mem_sat.2 ⟨ho, h.swap.satB_of_saturates (by rw [e]; exact ho) b, h.touch_y hS.common ho yo⟩⟩
  have k1 := h.saturating_le
  have k2 := h.swap.saturating_le
  have c1 := h.sat_two (Or.inr rfl)
  have c2 := h.swap.sat_two (Or.inr rfl)
  have e' : saturating x T w v w = saturating x T v w w := by unfold saturating; rw [e]
  rw [e, e'] at k2
  rw [e] at c2
  have := h.common_sat (Finset.one_lt_card.2 ⟨D, mem hD yD s1 s2, D', mem hD' yD' s1' s2', hne⟩) (by omega)
  have := h.le_unjoined
  omega

/-- **At most one ray in three bases** (the summary of math-model 023b, with 019 and 023).  Eleven triples of
pairwise orthogonal rays cover at least 29 rays, and there is no colouring: every ray lies in at most three of
the triples, and at most one ray lies in three. -/
theorem at_most_one_threefold {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (hx : BowTies.IsRays x)
    (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (h11 : T.card = 11) (h29 : 29 ≤ (T.biUnion id).card)
    (hG : GraphUncolourable (orthGraph x) T) :
    (∀ v, (through T v).card ≤ 3) ∧ ∀ v w, 3 ≤ (through T v).card → 3 ≤ (through T w).card → v = w := by
  have le3 : ∀ v, (through T v).card ≤ 3 := no_fourfold x T hx h11 hT h29 hG
  refine ⟨le3, fun v w hv hw => ?_⟩
  by_contra hne
  by_cases c : ∃ t ∈ T, v ∈ t ∧ w ∈ t
  · exact joinedStars x T v w hx hT h11 h29 hne hv hw c hG
  · push Not at c
    refine TwoStarsOut.no_two_stars x T v w ⟨hx, hT, h11, ?_, le_antisymm (le3 v) hv, le_antisymm (le3 w) hw, c⟩ hG
    have sum := sum_through hT
    rw [h11] at sum
    have cov : ∀ w, 3 ≤ (through T w).card → w ∈ T.biUnion id := fun w hw => by
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < (through T w).card by omega)
      exact mem_union_iff.2 ⟨t, NoFourfold.mem_through.1 ht⟩
    have s1 := Finset.add_sum_erase _ (fun w => (through T w).card) (cov v hv)
    have s2 := Finset.add_sum_erase _ (fun w => (through T w).card)
      (Finset.mem_erase.2 ⟨fun k => hne k.symm, cov w hw⟩)
    have c1 := Finset.card_erase_of_mem (cov v hv)
    have c2 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun k => hne k.symm, cov w hw⟩)
    have low : (((T.biUnion id).erase v).erase w).card ≤ ∑ u ∈ ((T.biUnion id).erase v).erase w, (through T u).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun u hu => through_pos (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
    beta_reduce at s1 s2
    omega

end JoinedStars
