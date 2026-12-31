import MarkedComparisons.Count
import WeightedWinners.Single
import WeightedWinners.Angular

/-!
# The local bounds with at most one blocker

Proved here: the private rays with `m ≤ 1` (all kinds of the neighbour, all marks) and the centres without extra neighbours.
What remains of the tables is `RestBounds`: private rays with `2 ≤ m`, centres with `1 ≤ m`.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace MarkedComparisons

open TurnsHarmonic hiding cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound capP_le total_count gain gainN gainN_le ExtraPairs extraPairs
open WeightedWinners Polygon
open Mates (at')

/-! ### One blocker with the factor 21/20 (numbers: `num/gensingle.py`) -/

lemma poly_mark {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 141422 / 100000) :
    PolyH (21 / 20) (443933469 / 1000000000) (82927 / 5000000) s ≤ 0 := by
  have a : 0 ≤ s - 1 := by linarith
  have b : 0 ≤ 141422 / 100000 - s := by linarith
  have e : PolyH (21 / 20) (443933469 / 1000000000) (82927 / 5000000) s = 0 - (37083686748000078125000 / 78923513710687682995655761) * ((s - 1) ^ 0 * (141422 / 100000 - s) ^ 6) - (760486219722677062968750000 / 78923513710687682995655761) * ((s - 1) ^ 1 * (141422 / 100000 - s) ^ 5) - (2505905597724204806528007850 / 78923513710687682995655761) * ((s - 1) ^ 2 * (141422 / 100000 - s) ^ 4) - (2763659439193251498963492186627 / 78923513710687682995655761000) * ((s - 1) ^ 3 * (141422 / 100000 - s) ^ 3) - (205532626487606771773584998828031797 / 15784702742137536599131152200000000) * ((s - 1) ^ 4 * (141422 / 100000 - s) ^ 2) - (1330204312472077359732887611486797 / 7892351371068768299565576100000000) * ((s - 1) ^ 5 * (141422 / 100000 - s) ^ 1) - (10570072971000753203137745877387097 / 157847027421375365991311522000000000) * ((s - 1) ^ 6 * (141422 / 100000 - s) ^ 0) := by
    unfold PolyH; ring
  rw [e]
  have p : ∀ i j : ℕ, 0 ≤ (s - 1) ^ i * (141422 / 100000 - s) ^ j := fun i j => by positivity
  linarith [p 0 6, p 1 5, p 2 4, p 3 3, p 4 2, p 5 1, p 6 0]

lemma angle_mark : AngleOK 202500 58800 (443933469 / 1000000000) (82927 / 5000000) :=
  angle_ok (x₀ := (31807625617 / 1000000000000)) (x₁ := (31809625617 / 1000000000000)) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d20])
    (by linarith [Real.pi_lt_d20]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem single_mark : SingleOK (21 / 20) 202500 58800 :=
  ⟨⟨_, _, by norm_num, by norm_num, angle_mark, by norm_num, fun _ => poly_mark⟩, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- One base at the azimuth `φ`, one blocker at `θ`. -/
theorem one_loss {a b c : E} (h : Frame a b c) {r S K : ℝ} (ok : SingleOK r S K) (φ θ : ℝ) :
    PatternRule.dir.real (WeightedWinners.One a (at' b c φ) (at' b c (φ + Real.pi / 2)) (at' b c θ) r) ≤
      (S - K * F2 (θ - φ)) / 10 ^ 7 := by
  have fr := h.turn φ
  have := sh_one fr ok (Real.cos_sq_add_sin_sq (θ - φ))
  have e : Real.cos (θ - φ) • at' b c φ + Real.sin (θ - φ) • at' b c (φ + Real.pi / 2) = at' b c θ := by
    unfold at'
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have h1 : Real.cos θ = Real.cos (θ - φ) * Real.cos φ - Real.sin (θ - φ) * Real.sin φ := by
      rw [← Real.cos_add]; congr 1; ring
    have h2 : Real.sin θ = Real.sin (θ - φ) * Real.cos φ + Real.cos (θ - φ) * Real.sin φ := by
      rw [← Real.sin_add]; congr 1; ring
    rw [h1, h2]; module
  rw [e] at this
  refine this.trans (le_of_eq ?_)
  rw [F2, Real.cos_two_mul]; ring

theorem F2_nonneg (θ : ℝ) : 0 ≤ F2 θ := sq_nonneg _
theorem F2_le_one (θ : ℝ) : F2 θ ≤ 1 := by rw [F2, sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _

/-- The penalty is at most `F = cos² 2θ`. -/
theorem pen_le (θ : ℝ) : pen θ ≤ F2 θ := by
  obtain ⟨d, hd⟩ : ∃ d, d = |Real.cos (2 * θ)| := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ abs_nonneg _
  have d1 : d ≤ 1 := hd ▸ Real.abs_cos_le_one _
  rw [pen, F2, ← sq_abs, ← hd]
  refine max_le (sq_nonneg _) ?_
  have : 1 - d ^ 2 ≤ √(2 * (1 - d) / (1 + d)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by linarith)]
    have h1 : (1 - d) * (1 + d) ^ 3 ≤ 2 := by
      nlinarith [sq_nonneg (d - 1 / 2), sq_nonneg (d ^ 2 + d - 3 / 4), mul_nonneg d0 (sq_nonneg (d - 1 / 2))]
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - d)
    linarith
  linarith

theorem jc_le {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) : jc F ≤ -(77 / 64) + 245 / 64 * F := by
  unfold jc; nlinarith

theorem wloss_empty {ι κ : Type*} [IsEmpty κ] (a b c : E) (Φ : ι → ℝ) (Θ : κ → ℝ) (r : κ → ℝ) :
    PatternRule.dir.real (WLoss a b c Φ Θ r) = 0 := by
  have : WLoss a b c Φ Θ r = ∅ := Set.eq_empty_of_forall_notMem fun p hp => isEmptyElim hp.2.choose
  rw [this, measureReal_empty]

theorem pairing_empty {κ : Type} : Pairing (∅ : Finset (κ × κ)) := ⟨by simp, by simp⟩

/-! ### The private rays with at most one extra neighbour -/

theorem private_zero (k : Fin 0 → Nbr) : PrivateBound k 0 := by
  intro a b c _ θ
  refine ⟨fun _ => false, by simp, fun R _ => ⟨∅, pairing_empty, ?_⟩⟩
  rw [wloss_empty]; simp

theorem private_one (k : Fin 1 → Nbr) : PrivateBound k 152100 := by
  intro a b c h θ
  refine ⟨fun _ => false, by simp, fun R hR => ⟨∅, pairing_empty, ?_⟩⟩
  have F0 := F2_nonneg (θ 0)
  have F1 := F2_le_one (θ 0)
  have hp := pen_le (θ 0)
  have hp0 : 0 ≤ pen (θ 0) := pn_nonneg _
  have hj := jc_le F0 F1
  have key : ∀ {r S : ℝ}, SingleOK r S 58800 → lratio (k 0) false (R 0) = r →
      10 ^ 7 * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) false (R i)) ≤
        S - 58800 * F2 (θ 0) := by
    intro r S ok hr
    have h1 := one_loss h ok 0 (θ 0)
    rw [sub_zero] at h1
    have h2 : PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) false (R i)) ≤
        PatternRule.dir.real (WeightedWinners.One a (at' b c 0) (at' b c (0 + Real.pi / 2)) (at' b c (θ 0)) r) := by
      refine measureReal_mono ?_
      rintro p ⟨⟨_, h3, h4⟩, i, h5⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have h5 : ⟪p, a⟫_ℝ ^ 2 < lratio (k 0) false (R 0) ^ 2 * ⟪p, at' b c (θ 0)⟫_ℝ ^ 2 := h5
      rw [hr] at h5
      exact ⟨h3, h4, h5⟩
    linarith
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_empty, sub_zero]
  rcases hk : k 0 with _ | _ | _
  · rcases hr : R 0
    · have := key single_one (by rw [hk, hr]; rfl)
      simp only [lres, lmult, lmove, sub_zero]
      rw [max_eq_right (by positivity)]; linarith
    · have := key single_low (by rw [hk, hr]; rfl)
      simp only [lres, lmult, lmove, sub_zero]
      rw [max_eq_right (by positivity)]; linarith
  · have := key single_mark (by rw [hk]; rfl)
    simp only [lres, lmult, lmove, sub_zero]
    rw [max_eq_right (by positivity)]; linarith
  · have := key single_one (by rw [hk]; rfl)
    simp only [lres, lmult, lmove, sub_zero]
    rw [max_eq_right (by positivity)]; norm_num; linarith

/-! ### The centres without extra neighbours -/

theorem centre_zero (s : Fin 0 → Bool) (r : ℝ) : CentreBound 0 s r 15750 := by
  intro a b c _ α θ
  refine ⟨∅, pairing_empty, ?_⟩
  rw [wloss_empty]
  have := F2_le_one α
  simp [js]; linarith

theorem centre_mate (s : Fin 0 → Bool) (r : ℝ) : CentreBound 1 s r 197149 := by
  intro a b c h α θ
  refine ⟨∅, pairing_empty, ?_⟩
  have F0 := F2_nonneg α
  have F1 := F2_le_one α
  have hp := pen_le α
  have hj := jc_le F0 F1
  have h1 := one_loss h single_one α 0
  have e : F2 (0 - α) = F2 α := by rw [F2, F2, show 2 * (0 - α) = -(2 * α) by ring, Real.cos_neg]
  rw [e] at h1
  have h2 : PatternRule.dir.real (WLoss a b c ![0, α] (azi 1 θ) (rat 1 s r)) ≤
      PatternRule.dir.real (WeightedWinners.One a (at' b c α) (at' b c (α + Real.pi / 2)) (at' b c 0) 1) := by
    refine measureReal_mono ?_
    rintro p ⟨⟨i, h3, h4⟩, j, h5⟩
    rcases j with j | j
    swap
    · exact j.elim0
    have h6 : ⟪p, a⟫_ℝ ^ 2 < 1 ^ 2 * ⟪p, at' b c 0⟫_ℝ ^ 2 := h5
    fin_cases i
    · exact absurd h6 (not_lt.2 (by rw [one_pow, one_mul]; exact h3.le))
    · exact ⟨h3, h4, h6⟩
  simp [js]; linarith

/-! ### What remains -/

/-- **The rest of the local bounds**: private rays with at least two extra neighbours, centres with at least one. -/
structure RestBounds : Prop where
  centre : ∀ (z m : ℕ) (s : Fin m → Bool), 1 ≤ m → z ≤ 1 → z + m + cnt s ≤ 4 →
    CentreBound z s (cratio (z + m + cnt s)) (capC z m (cnt s))
  priv : ∀ (m : ℕ) (k : Fin m → Nbr), 2 ≤ m → m + cnum k ≤ 5 → (∀ i, k i = .high → m + cnum k ≤ 3) →
    PrivateBound k (capP m (cnum k))

theorem localBounds (H : RestBounds) : LocalBounds where
  centre := by
    intro z m s hz h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hc : cnt s = 0 := by simp [cnt]
      rw [hc]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hz with rfl | rfl
      · exact centre_zero s _
      · exact centre_mate s _
    · exact H.centre z m s hm hz h
  priv := by
    intro m k h h'
    match m, k, h, h' with
    | 0, k, _, _ => exact private_zero k
    | 1, k, _, _ => exact private_one k
    | m + 2, k, h, h' => exact H.priv _ k (by omega) h h'

end MarkedComparisons
