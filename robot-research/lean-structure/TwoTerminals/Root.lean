import TwoTerminals.Statement

/-!
# The number `p₄` (027f)

`HH_lt`: `H_p(t)` increases strictly with `p`.  `exists_root`: there is a root between 0.557875 and 0.557876; `root_unique`.
-/

open Set Filter Topology

namespace TwoTerminals

theorem HH_split {p : ℝ} (h : 1 - p ^ 2 ≠ 0) (t : ℝ) :
    HH p t = p / (1 - p ^ 2) - p + 4 * (1 - p) * (t ^ 4 - t ^ 3) + 3 * p * t ^ 2 - 2 * p * t := by
  unfold HH; field_simp; ring

/-- `H_p(t)` increases strictly with `p ≥ 11/20`. -/
theorem HH_lt {p q t : ℝ} (hp : 11 / 20 ≤ p) (hpq : p < q) (hq : q < 1) (h0 : 0 ≤ t) (h1 : t ≤ 1) : HH p t < HH q t := by
  have P : 0 < 1 - p ^ 2 := by nlinarith
  have Q : 0 < 1 - q ^ 2 := by nlinarith
  rw [HH_split P.ne', HH_split Q.ne']
  have P1 : 1 - p ^ 2 ≤ 7 / 10 := by nlinarith
  have Q1 : 1 - q ^ 2 ≤ 7 / 10 := by nlinarith
  have k : (q - p) * 2 ≤ q / (1 - q ^ 2) - p / (1 - p ^ 2) := by
    rw [div_sub_div _ _ Q.ne' P.ne', le_div_iff₀ (mul_pos Q P)]
    have e : q * (1 - p ^ 2) - (1 - q ^ 2) * p = (q - p) * (1 + p * q) := by ring
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : (1 - q ^ 2) * (1 - p ^ 2) ≤ 7 / 10 * (7 / 10) := mul_le_mul Q1 P1 P.le (by norm_num)
    nlinarith
  have t3 : 0 ≤ t ^ 3 * (1 - t) := mul_nonneg (pow_nonneg h0 3) (by linarith)
  have j : 0 < (q - p) * (2 / 3 + 4 * (t ^ 3 * (1 - t)) + 3 * (t - 1 / 3) ^ 2) := mul_pos (by linarith) (by positivity)
  nlinarith

theorem HH_low : HH (557875 / 1000000) (4634 / 10000) < 0 := by unfold HH; norm_num

/-- The upper bracket, by the tangent at `t = 0.4633991`. -/
theorem HH_high (t : ℝ) (_ : 0 ≤ t) (h1 : t ≤ 1) : 0 < HH (557876 / 1000000) t := by
  have key : HH (557876 / 1000000) t = HH (557876 / 1000000) (4633991 / 10000000) +
      (4 * (1 - 557876 / 1000000) * (4 * (4633991 / 10000000) ^ 3 - 3 * (4633991 / 10000000) ^ 2) + 6 * (557876 / 1000000) * (4633991 / 10000000)
        - 2 * (557876 / 1000000)) * (t - 4633991 / 10000000) +
      (t - 4633991 / 10000000) ^ 2 * (4 * (1 - 557876 / 1000000) * (t ^ 2 + 2 * t * (4633991 / 10000000) + 3 * (4633991 / 10000000) ^ 2 - t -
        2 * (4633991 / 10000000)) + 3 * (557876 / 1000000)) := by unfold HH; ring
  have q : 0 ≤ 4 * (1 - 557876 / 1000000) * (t ^ 2 + 2 * t * (4633991 / 10000000) + 3 * (4633991 / 10000000) ^ 2 - t -
        2 * (4633991 / 10000000)) + 3 * (557876 / 1000000) := by nlinarith [sq_nonneg (t - 366009 / 10000000)]
  have q' := mul_nonneg (sq_nonneg (t - 4633991 / 10000000)) q
  rw [key]
  unfold HH
  norm_num at q' ⊢
  nlinarith

theorem HH_cont {p : ℝ} (h : 1 - p ^ 2 ≠ 0) (t : ℝ) : ContinuousAt (fun q : ℝ × ℝ => HH q.1 q.2) (p, t) := by
  unfold HH
  have : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ 3 / (1 - q.1 ^ 2)) (p, t) := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact h
  fun_prop

theorem exists_root : ∃ p, 557875 / 1000000 < p ∧ p < 557876 / 1000000 ∧ IsRoot p := by
  set a : ℝ := 557875 / 1000000 with ha
  set b : ℝ := 557876 / 1000000 with hb
  have ne : ∀ p ∈ Icc a b, 1 - p ^ 2 ≠ 0 := fun p hp => by
    have h1 := hp.1; have h2 := hp.2
    rw [ha] at h1; rw [hb] at h2
    nlinarith
  let K : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc 0 1) ∩ {q | HH q.1 q.2 ≤ 0}
  have hc : ContinuousOn (fun q : ℝ × ℝ => HH q.1 q.2) (Icc a b ×ˢ Icc 0 1) := fun q hq =>
    (HH_cont (ne q.1 hq.1) q.2).continuousWithinAt
  have cK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic) inter_subset_left
  have nK : K.Nonempty := ⟨(a, 4634 / 10000), ⟨⟨le_rfl, by rw [ha, hb]; norm_num⟩, by norm_num, by norm_num⟩, HH_low.le⟩
  obtain ⟨⟨p, t⟩, ⟨⟨hp, ht⟩, h0⟩, hmax⟩ := cK.exists_isMaxOn nK continuous_fst.continuousOn
  have h0 : HH p t ≤ 0 := h0
  have hp : p ∈ Icc a b := hp
  have ht : t ∈ Icc (0 : ℝ) 1 := ht
  have pb : p < b := lt_of_le_of_ne hp.2 fun h => by
    have := HH_high t ht.1 ht.2; rw [h] at h0; exact absurd h0 (not_le.2 this)
  have all : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ HH p s := by
    intro s s0 s1
    by_contra hneg
    push Not at hneg
    have c : ContinuousAt (fun q => HH q s) p :=
      ContinuousAt.comp (f := fun q : ℝ => (q, s)) (g := fun q : ℝ × ℝ => HH q.1 q.2) (HH_cont (ne p hp) s) (by fun_prop)
    have ev := (c.eventually (gt_mem_nhds hneg)).filter_mono (nhdsWithin_le_nhds (s := Ioi p))
    obtain ⟨q, hq1, hq2⟩ := (ev.and (Ioc_mem_nhdsGT pb)).exists
    have := hmax (show (q, s) ∈ K from ⟨⟨⟨hp.1.trans hq2.1.le, hq2.2⟩, s0, s1⟩, hq1.le⟩)
    exact absurd hq2.1 (not_lt.2 this)
  refine ⟨p, lt_of_le_of_ne hp.1 fun h => ?_, pb, all, t, ht.1, ht.2, le_antisymm h0 (all t ht.1 ht.2)⟩
  have := all (4634 / 10000) (by norm_num) (by norm_num)
  rw [← h] at this
  linarith [HH_low]

theorem root_unique {p q : ℝ} (hp : 11 / 20 ≤ p) (hq : 11 / 20 ≤ q) (p1 : p < 1) (q1 : q < 1) (h : IsRoot p) (h' : IsRoot q) : p = q := by
  have aux : ∀ {p q : ℝ}, 11 / 20 ≤ p → q < 1 → IsRoot p → IsRoot q → ¬p < q := by
    intro p q hp hq h h' hpq
    obtain ⟨t, t0, t1, ht⟩ := h'.2
    have := HH_lt hp hpq hq t0 t1
    linarith [h.1 t t0 t1]
  exact le_antisymm (not_lt.1 (aux hq p1 h' h)) (not_lt.1 (aux hp q1 h h'))

/-- The number `p₄ = 0.55787…` of 027f. -/
noncomputable def p4 : ℝ := exists_root.choose

theorem p4_low : 557875 / 1000000 < p4 := exists_root.choose_spec.1
theorem p4_high : p4 < 557876 / 1000000 := exists_root.choose_spec.2.1
theorem p4_root : IsRoot p4 := exists_root.choose_spec.2.2

end TwoTerminals
