import TurnsHarmonic.Local
import TurnsHarmonic.Tasks
import TurnsHarmonic.RunP
import WeightedWinners.Single
import Turns.Sum

/-!
# Private rays with at most two extra neighbours

One blocker: the exact triangle (`WeightedWinners.sh_one`).  Two blockers in different quarters: the sum of two single
bounds and the gain of the turn (`Turns.quarters`).  In the same quarter: a small run of the checker, with a large margin.
-/

namespace TurnsHarmonic

open WeightedWinners Real MeasureTheory
open TriangleRules (E)
open Finset hiding fold
open scoped InnerProductSpace

/-! ### One blocker with the factor 1.055 (numbers: `num/gensingle.py 211/200 206924 54900`) -/

lemma poly_top {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 141422 / 100000) :
    PolyH (211 / 200) (55335959 / 125000000) (154973 / 10000000) s ≤ 0 := by
  have a : 0 ≤ s - 1 := by linarith
  have b : 0 ≤ 141422 / 100000 - s := by linarith
  have e : PolyH (211 / 200) (55335959 / 125000000) (154973 / 10000000) s = 0 - (142892080146573800000000 / 78923513710687682995655761) * ((s - 1) ^ 0 * (141422 / 100000 - s) ^ 6) - (798794270378796130300000000 / 78923513710687682995655761) * ((s - 1) ^ 1 * (141422 / 100000 - s) ^ 5) - (2685857713546859694811442626 / 78923513710687682995655761) * ((s - 1) ^ 2 * (141422 / 100000 - s) ^ 4) - (77054722142242270262776748276043 / 1973087842767192074891394025000) * ((s - 1) ^ 3 * (141422 / 100000 - s) ^ 3) - (6376106315849289741156564100524826573 / 394617568553438414978278805000000000) * ((s - 1) ^ 4 * (141422 / 100000 - s) ^ 2) - (100177769211231619517011943351228599 / 98654392138359603744569701250000000) * ((s - 1) ^ 5 * (141422 / 100000 - s) ^ 1) - (505938016748448749429266779160922853 / 31569405484275073198262304400000000000) * ((s - 1) ^ 6 * (141422 / 100000 - s) ^ 0) := by
    unfold PolyH; ring
  rw [e]
  have p : ∀ i j : ℕ, 0 ≤ (s - 1) ^ i * (141422 / 100000 - s) ^ j := fun i j => by positivity
  linarith [p 0 6, p 1 5, p 2 4, p 3 3, p 4 2, p 5 1, p 6 0]

lemma angle_top : AngleOK 206924 54900 (55335959 / 125000000) (154973 / 10000000) :=
  angle_ok (x₀ := (4062818239 / 125000000000)) (x₁ := (4063068239 / 125000000000)) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d20])
    (by linarith [Real.pi_lt_d20]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem single_top : SingleOK (211 / 200) 206924 54900 :=
  ⟨⟨_, _, by norm_num, by norm_num, angle_top, by norm_num, fun _ => poly_top⟩, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

theorem F2_nonneg (θ : ℝ) : 0 ≤ F2 θ := sq_nonneg _
theorem F2_le (θ : ℝ) : F2 θ ≤ 1 := by unfold F2; exact cos_sq_le_one _
theorem jc_nonneg {t : ℝ} (h0 : 0 ≤ t) : 0 ≤ jc t - jc 0 := by unfold jc; nlinarith [sq_nonneg t]
theorem jc_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : jc t - jc 0 ≤ 245 / 64 * t := by unfold jc; nlinarith

theorem bRatio_pos : ∀ k, 0 ≤ bRatio k
  | none => by norm_num [bRatio]
  | some i => by fin_cases i <;> norm_num [bRatio, ratio]
theorem bSur_nonneg : ∀ k, 0 ≤ bSur k
  | none => by norm_num [bSur]
  | some i => by fin_cases i <;> norm_num [bSur, sur]
theorem bMult_le : ∀ k, bMult k ≤ 2
  | none => by norm_num [bMult]
  | some i => by norm_num [bMult]
theorem bMult_pos : ∀ k, 0 ≤ bMult k
  | none => by norm_num [bMult]
  | some i => by norm_num [bMult]

/-- **One blocker.** -/
theorem one_le {a b c : E} (h : Polygon.Frame a b c) (k : Option (Fin 3)) (θ : ℝ) :
    10 ^ 7 * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => bRatio k) ≤
      155525 + bSur k - 54900 * F2 θ := by
  have f0 := F2_nonneg θ
  have key : ∀ {S K : ℝ}, SingleOK (bRatio k) S K → S ≤ 155525 + bSur k → 54900 ≤ K →
      10 ^ 7 * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => bRatio k) ≤
        155525 + bSur k - 54900 * F2 θ := fun {S K} ok hS hK => by
    have := sh_one h ok (Real.cos_sq_add_sin_sq θ)
    have h2 : PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => bRatio k) ≤ _ :=
      (measureReal_mono (fun p hp => ?_) (measure_ne_top _ _)).trans this
    · have e : F2 θ = (1 - 2 * cos θ ^ 2) ^ 2 := by unfold F2; rw [cos_two_mul]; ring
      rw [e]
      rw [le_div_iff₀ (by norm_num)] at h2
      rw [e] at f0
      have := mul_le_mul_of_nonneg_right hK f0
      linarith
    · obtain ⟨⟨_, h1, h2⟩, _, h3⟩ := hp
      simp only [Mates.at', Real.cos_zero, Real.sin_zero, zero_add, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul,
        zero_smul, add_zero] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  match k with
  | none => exact key (by simpa [bRatio] using single_one) (by norm_num [bSur]) (by norm_num)
  | some 0 => exact key (by simpa [bRatio, ratio] using single_one) (by norm_num [bSur, sur]) (by norm_num)
  | some 1 => exact key (by simpa [bRatio, ratio] using single_high) (by norm_num [bSur, sur]) (by norm_num)
  | some 2 => exact key (by have := single_top; norm_num [bRatio, ratio] at this ⊢; exact this) (by norm_num [bSur, sur]) (by norm_num)

theorem loss_mono {a b c : E} {m : ℕ} (θ : Fin m → ℝ) {r r' : Fin m → ℝ} (h0 : ∀ i, 0 ≤ r i) (h : ∀ i, r i ≤ r' i) :
    PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) θ r) ≤ PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) θ r') := by
  refine measureReal_mono (fun p hp => ?_) (measure_ne_top _ _)
  obtain ⟨h1, k, h2⟩ := hp
  exact ⟨h1, k, h2.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 k) (h k) 2) (sq_nonneg _))⟩

theorem private_zero (k : Fin 0 → Option (Fin 3)) : PrivateBound k (capP 0 + ∑ i, bSur (k i)) := by
  intro a b c _ θ
  refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
  have : WLoss a b c (fun _ : Fin 1 => 0) θ (fun i => bRatio (k i)) = ∅ := by
    ext p; simp only [WLoss, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, i, -⟩; exact i.elim0
  rw [this]; simp [capP]

theorem private_one (k : Fin 1 → Option (Fin 3)) : PrivateBound k (capP 1 + ∑ i, bSur (k i)) := by
  intro a b c hF θ
  refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
  have h1 := one_le hF (k 0) (θ 0)
  have e1 : (fun i => bRatio (k i)) = fun _ => bRatio (k 0) := by funext i; rw [Subsingleton.elim i 0]
  have e2 : θ = fun _ => θ 0 := by funext i; rw [Subsingleton.elim i 0]
  have f0 := F2_nonneg (θ 0)
  have j := mul_le_mul (bMult_le (k 0)) (jc_le f0 (F2_le (θ 0))) (jc_nonneg f0) (by norm_num)
  rw [e1, e2]
  simp only [Finset.univ_unique, Fin.default_eq_zero, sum_singleton, sum_empty, mul_zero, sub_zero, capP]
  linarith

/-- In the same open quarter: positions in `[0, 192]` after a reflection. -/
theorem same_quarter {θ : Fin 2 → ℝ} (h : 0 < (cos (θ 0) * sin (θ 0)) * (cos (θ 1) * sin (θ 1))) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i, ∀ w : ℤ, 0 ≤ ε * (θ i / hh 384) + 384 * w → ε * (θ i / hh 384) + 384 * w < 384 →
      ε * (θ i / hh 384) + 384 * w < ((193 : ℕ) : ℝ) := by
  obtain ⟨ε, hε, hs⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i, 0 < ε * (cos (θ i) * sin (θ i)) := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨1, Or.inl rfl, fun i => by fin_cases i <;> simpa⟩
    · exact ⟨-1, Or.inr rfl, fun i => by fin_cases i <;> simpa⟩
  refine ⟨ε, hε, fun i w h0 h1 => ?_⟩
  have hp := hh_pos (n := 384) (by norm_num)
  have hπ := Real.pi_pos
  set x := ε * (θ i / hh 384) + 384 * w with hx
  have e : x * hh 384 = ε * θ i + w * π := by
    rw [hx, add_mul]
    congr 1
    · field_simp
    · rw [hh384]; ring
  have key : cos (x * hh 384) * sin (x * hh 384) = ε * (cos (θ i) * sin (θ i)) := by
    have d : ∀ y, cos y * sin y = sin (2 * y) / 2 := fun y => by rw [sin_two_mul]; ring
    rw [d, d, e, show 2 * ((ε : ℝ) * θ i + w * π) = 2 * (ε * θ i) + w * (2 * π) by ring, sin_add_int_mul_two_pi]
    rcases hε with rfl | rfl
    · simp
    · push_cast; rw [show 2 * (-1 * θ i) = -(2 * θ i) by ring, sin_neg]; ring
  have hk := key ▸ hs i
  have x0 : 0 ≤ x * hh 384 := mul_nonneg h0 hp.le
  have x1 : x * hh 384 ≤ π := by rw [hh384]; nlinarith
  have s0 := sin_nonneg_of_nonneg_of_le_pi x0 x1
  have c0 : 0 < cos (x * hh 384) := by
    by_contra hn
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) s0]
  have : x * hh 384 < π / 2 := by
    by_contra hn
    have := cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hn) (by linarith)
    linarith
  have : x < 192 := by
    by_contra hn
    have := mul_le_mul_of_nonneg_right (not_lt.1 hn) hp.le
    have e2 : 192 * hh 384 = π / 2 := by rw [hh384]; ring
    linarith
  push_cast; linarith

theorem private_two (k : Fin 2 → Option (Fin 3)) : PrivateBound k (capP 2 + ∑ i, bSur (k i)) := by
  intro a b c hF θ
  have j0 := mul_le_mul (bMult_le (k 0)) (jc_le (F2_nonneg (θ 0)) (F2_le (θ 0))) (jc_nonneg (F2_nonneg (θ 0))) (by norm_num)
  have j1 := mul_le_mul (bMult_le (k 1)) (jc_le (F2_nonneg (θ 1)) (F2_le (θ 1))) (jc_nonneg (F2_nonneg (θ 1))) (by norm_num)
  have q0 := F2_nonneg (θ 0)
  have q1 := F2_nonneg (θ 1)
  rcases le_or_gt ((cos (θ 0) * sin (θ 0)) * (cos (θ 1) * sin (θ 1))) 0 with h | h
  · -- different quarters
    refine ⟨{(0, 1)}, ⟨by simp, by simp⟩, ?_⟩
    have h1 := one_le hF (k 0) (θ 0)
    have h2 := one_le hF (k 1) (θ 1)
    have un : PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) θ fun i => bRatio (k i)) ≤ _ :=
      (measureReal_mono (s₂ := WLoss a b c (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ 0) (fun _ => bRatio (k 0)) ∪
        WLoss a b c (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ 1) (fun _ => bRatio (k 1))) (fun p hp => by
          obtain ⟨g1, i, g2⟩ := hp
          fin_cases i
          · exact Or.inl ⟨g1, 0, g2⟩
          · exact Or.inr ⟨g1, 0, g2⟩) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have qu := Turns.quarters (cos_sq_add_sin_sq (θ 0)) (cos_sq_add_sin_sq (θ 1)) h
    rw [← cos_sub] at qu
    have e : ∀ x, (1 - 2 * cos x ^ 2) ^ 2 = F2 x := fun x => by unfold F2; rw [cos_two_mul]; ring
    rw [e, e] at qu
    have t0 := le_max_left (0 : ℝ) (1 / 3 - 2 * cos (θ 0 - θ 1) ^ 2)
    have t1 := le_max_right (0 : ℝ) (1 / 3 - 2 * cos (θ 0 - θ 1) ^ 2)
    simp only [Fin.sum_univ_two, sum_singleton, capP, turn]
    rcases min_choice (1 : ℝ) (2 * cos (θ 0 - θ 1) ^ 2) with g | g <;> rw [g] at qu <;> nlinarith
  · -- the same quarter
    obtain ⟨ε, hε, hl⟩ := same_quarter h
    have hj : ∀ i, 0 ≤ jc (F2 (θ i)) - jc 0 := fun i => jc_nonneg (F2_nonneg _)
    have go : ∀ (f : Fin 3) (cap : ℝ), (∀ i, bRatio (k i) ≤ ratio f) → cap ≤ capP 2 + ∑ i, bSur (k i) →
        (∃ M : Finset (Fin 2 × Fin 2), Pairing M ∧
          10 ^ 7 * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) θ fun i => bRatio ((fun _ => some f : Fin 2 → Option (Fin 3)) i))
          + 15675 * ∑ i, F2 (θ i) + 1200 * ∑ i, bMult ((fun _ => some f : Fin 2 → Option (Fin 3)) i) * (jc (F2 (θ i)) - jc 0)
          - 30000 * ∑ p ∈ M, turn (θ p.1) (θ p.2) ≤ cap) →
        ∃ M : Finset (Fin 2 × Fin 2), Pairing M ∧
          10 ^ 7 * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) θ fun i => bRatio (k i))
          + 15675 * ∑ i, F2 (θ i) + 1200 * ∑ i, bMult (k i) * (jc (F2 (θ i)) - jc 0)
          - 30000 * ∑ p ∈ M, turn (θ p.1) (θ p.2) ≤ capP 2 + ∑ i, bSur (k i) := by
      rintro f cap g1 g2 ⟨M, m1, m2⟩
      refine ⟨M, m1, le_trans ?_ (m2.trans g2)⟩
      have := loss_mono (a := a) (b := b) (c := c) θ (r := fun i => bRatio (k i)) (r' := fun _ => ratio f) (fun i => bRatio_pos _) g1
      have s : ∑ i, bMult (k i) * (jc (F2 (θ i)) - jc 0) ≤ ∑ i, bMult ((fun _ => some f : Fin 2 → Option (Fin 3)) i) * (jc (F2 (θ i)) - jc 0) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (bMult_le _) (hj i)
      have e : (fun i => bRatio ((fun _ => some f : Fin 2 → Option (Fin 3)) i)) = fun _ => ratio f := rfl
      rw [e]
      linarith
    have s0 := bSur_nonneg (k 0)
    have s1 := bSur_nonneg (k 1)
    by_cases hr : ∀ i, bRatio (k i) ≤ 1
    · refine go 0 301068 hr (by rw [Fin.sum_univ_two]; show (301068 : ℝ) ≤ 301068 + _; linarith) ?_
      exact private_at (t := p22) (k := fun _ => some 0) rfl rfl (c := fun _ => 0) (fun _ => u_A) (fun _ => by show ((2 : ℕ) : ℝ) = 2; norm_num)
        (fun _ _ => rfl) (by decide +kernel) p22_ok (by show ((384 * 301068 : ℕ) : ℝ) = _; norm_num) (by decide) (by decide) hF θ hε hl
    · refine go 2 330000 (fun i => ?_) ?_ ?_
      · generalize k i = o
        match o with
        | none => norm_num [bRatio, ratio]
        | some 0 => norm_num [bRatio, ratio]
        | some 1 => norm_num [bRatio, ratio]
        | some 2 => norm_num [bRatio]
      · rw [Fin.sum_univ_two]
        have big : ∀ o, ¬ bRatio o ≤ 1 → 34100 ≤ bSur o := fun o ho => by
          match o with
          | none => exact absurd le_rfl ho
          | some 0 => exact absurd le_rfl ho
          | some 1 => norm_num [bSur, sur]
          | some 2 => norm_num [bSur, sur]
        show (330000 : ℝ) ≤ 301068 + _
        push Not at hr
        obtain ⟨i, hi⟩ := hr
        have := big _ (not_le.2 hi)
        fin_cases i
        · have : 34100 ≤ bSur (k 0) := this
          linarith
        · have : 34100 ≤ bSur (k 1) := this
          linarith
      · exact private_at (t := p22c) (k := fun _ => some 2) rfl rfl (c := fun _ => 0) (fun _ => u_C) (fun _ => by show ((2 : ℕ) : ℝ) = 2; norm_num)
          (fun _ _ => rfl) (by decide +kernel) p22c_ok (by show ((384 * 330000 : ℕ) : ℝ) = _; norm_num) (by decide) (by decide) hF θ hε hl

end TurnsHarmonic
