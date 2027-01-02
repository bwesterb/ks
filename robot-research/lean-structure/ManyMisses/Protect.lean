import OverlapCertificate.Main
import FifteenOff.Main
import GeneratingMinimum.Main

/-!
# Prescribing a direction and protecting bases (math-model 107zze, section 1)
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open RotatingSectors (proj IsB proj_base)
open FifteenOff (Indep second)

namespace ManyMisses
variable {V : Type} [Fintype V] {x : V → E}

/-- The base contains the direction `u`. -/
def On (x : V → E) (u : E) (t : Finset V) : Prop := ∃ v ∈ t, ∃ k : ℝ, u = k • x v

theorem isB_of {t : Finset V} (h : t ∈ bases (orthGraph x)) : IsB x t :=
  ⟨(mem_bases.1 h).2, fun a ha b hb ab => ((mem_bases.1 h).1 a ha b hb ab).2⟩

theorem not_adj {S : Finset V} (h : Indep x S) {a b : V} (ha : a ∈ S) (hb : b ∈ S) : ¬(orthGraph x).Adj a b := fun k => h a ha b hb k.1 k.2

/-- **Section 1.**  Weights `c t ≥ 1` on the bases that do not contain `u`, of total at most fifteen: some independent selection has no ray at a right angle to `u`, meets all bases that contain `u`, and the bases it misses have total weight at most one. -/
theorem protect (hx : BowTies.IsRays x) {u : E} (u0 : u ≠ 0) (c : Finset V → ℕ) (c1 : ∀ t, 1 ≤ c t) (tot : ∑ t ∈ bases (orthGraph x) with ¬On x u t, c t ≤ 15) :
    ∃ S : Finset V, Indep x S ∧ (∀ v ∈ S, ⟪u, x v⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases (orthGraph x), On x u t → ∃ v ∈ t, v ∈ S) ∧
      ∑ t ∈ bases (orthGraph x) with ¬On x u t ∧ ∀ v ∈ t, v ∉ S, c t ≤ 1 := by
  set T : Finset (Finset V) := {t ∈ bases (orthGraph x) | ¬On x u t} with hT
  have Tb : ∀ t ∈ T, IsB x t := fun t ht => isB_of (mem_filter.1 ht).1
  let w : V → ℝ := fun v => if ⟪u, x v⟫_ℝ = 0 then 0 else ∑ t ∈ T with v ∈ t, (c t : ℝ)
  have w0 : ∀ v, 0 ≤ w v := fun v => by simp only [w]; split_ifs; exacts [le_rfl, sum_nonneg fun _ _ => Nat.cast_nonneg _]
  have wle : ∀ v, w v ≤ ∑ t ∈ T with v ∈ t, (c t : ℝ) := fun v => by simp only [w]; split_ifs; exacts [sum_nonneg fun _ _ => Nat.cast_nonneg _, le_rfl]
  have cardT : #T ≤ 15 := by
    refine le_trans ?_ tot; rw [card_eq_sum_ones]; exact sum_le_sum fun t _ => c1 t
  have supp : #{v | 0 < w v} ≤ 50 := by
    have sub : ({v | 0 < w v} : Finset V) ⊆ T.biUnion id := fun v hv => by
      have h := (mem_filter.1 hv).2.trans_le (wle v)
      obtain ⟨t, ht, -⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
      exact mem_biUnion.2 ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
    have := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 3 fun t ht => (Tb t ht).1.le); omega
  obtain ⟨I, ind, le⟩ := (second OverlapCertificate.overlap_certificate V x hx w w0 u u0).1 supp
  have total : ∑ v, w v * proj u (x v) = ∑ t ∈ T, (c t : ℝ) := by
    have e : ∀ v, w v * proj u (x v) = ∑ t ∈ T, if v ∈ t then (c t : ℝ) * proj u (x v) else 0 := fun v => by
      rw [← sum_filter, ← sum_mul]; simp only [w]; split_ifs with h
      · simp [proj, h]
      · rfl
    rw [sum_congr rfl fun v _ => e v, sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_filter, ← mul_sum, show ({v | v ∈ t} : Finset V) = t by ext v; simp, proj_base u0 hx.1 (Tb t ht), mul_one]
  let I' := I.filter fun v => ⟪u, x v⟫_ℝ ≠ 0
  have gain : ∑ v ∈ I, w v ≤ ∑ t ∈ T with ∃ v ∈ t, v ∈ I', (c t : ℝ) := by
    have e : ∑ v ∈ I, w v ≤ ∑ v ∈ I', ∑ t ∈ T with v ∈ t, (c t : ℝ) := by
      rw [sum_filter]
      refine sum_le_sum fun v _ => ?_
      split_ifs with h
      · exact wle v
      · simp only [w]; rw [ite_eq_left (not_not.1 h)]
    refine e.trans (le_of_eq ?_)
    rw [sum_congr rfl fun v _ => sum_filter (s := T) (fun t => v ∈ t) fun t => (c t : ℝ), sum_comm]
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun t ht => ?_
    split_ifs with h
    · obtain ⟨v, vt, vI⟩ := h
      rw [sum_eq_single v (fun w hw wv => ite_eq_right fun wt => ind w (mem_filter.1 hw).1 v (mem_filter.1 vI).1 wv ((Tb t ht).2 w wt v vt wv)) fun h => absurd vI h, ite_eq_left vt]
    · exact sum_eq_zero fun v hv => ite_eq_right fun vt => h ⟨v, vt, hv⟩
  have self : ∀ v, (∃ k : ℝ, u = k • x v) → ⟪u, x v⟫_ℝ ≠ 0 := fun v ⟨k, e⟩ h => by
    rw [e, real_inner_smul_left, mul_eq_zero, inner_self_eq_zero] at h
    rcases h with h | h
    · rw [h, zero_smul] at e; exact u0 e
    · exact hx.1 v h
  refine ⟨I' ∪ univ.filter fun v => ∃ k : ℝ, u = k • x v, fun a ha b hb ab => ?_, fun v hv => ?_, fun t ht ⟨v, vt, k⟩ => ⟨v, vt, mem_union_right _ (mem_filter.2 ⟨mem_univ _, k⟩)⟩, ?_⟩
  · have par : ∀ {a b}, (∃ k : ℝ, u = k • x a) → ⟪u, x b⟫_ℝ ≠ 0 → ⟪x a, x b⟫_ℝ ≠ 0 := fun ⟨k, e⟩ h o => h (by rw [e, real_inner_smul_left, o, mul_zero])
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact ind a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 ab
    · rw [real_inner_comm]; exact par (mem_filter.1 hb).2 (mem_filter.1 ha).2
    · exact par (mem_filter.1 ha).2 (mem_filter.1 hb).2
    · exact par (mem_filter.1 ha).2 (self b (mem_filter.1 hb).2)
  · rcases mem_union.1 hv with h | h
    exacts [(mem_filter.1 h).2, self v (mem_filter.1 h).2]
  · rw [total] at le
    have split := sum_filter_add_sum_filter_not T (fun t => ∃ v ∈ t, v ∈ I') fun t => (c t : ℝ)
    have t15 : ∑ t ∈ T, (c t : ℝ) ≤ 15 := by exact_mod_cast tot
    have small : ∑ t ∈ T with ¬∃ v ∈ t, v ∈ I', (c t : ℝ) < 2 := by linarith
    have small : ∑ t ∈ T with ¬∃ v ∈ t, v ∈ I', c t < 2 := by exact_mod_cast small
    refine le_trans (sum_le_sum_of_subset fun t ht => ?_) (Nat.lt_succ_iff.1 small)
    obtain ⟨a, b, d⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_filter.2 ⟨a, b⟩, fun ⟨v, vt, vI⟩ => d v vt (mem_union_left _ vI)⟩
end ManyMisses
