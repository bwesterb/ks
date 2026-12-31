import AveragedFrames.Complete
import AveragedFrames.Link
import IslandAreas.Moments

/-!
# Sections 2 and 3: the three functions, their parts, and (5)

`Mf` the number of missed bases, `Yf = 2 - Mf`, `Af` the indicator of `Mf = 1`, `Xf = Af - Yf`.  `q n f h = ∫ (pr n f) h`.
-/

open MeasureTheory Set Polynomial Filter
open scoped InnerProductSpace Topology
open Classical TriangleRules OneMistake Islands EveryDirection
open OverlapIslands (Pr inc ry num same pe)

namespace AveragedFrames

/-! ### Bilinear parts -/

/-- `∫ (pr n f) h`. -/
noncomputable def q (n : ℕ) (f h : S2 → ℝ) : ℝ := ∫ p, pr n f p * h p ∂sg

section
variable {f h k : S2 → ℝ}

lemma q_comm (n : ℕ) (hf : BM f) (hh : BM h) : q n f h = q n h f := by
  unfold q; rw [pr_self n hf hh]; congr 1; funext p; ring

lemma q_self_nonneg (n : ℕ) (hf : BM f) : 0 ≤ q n f f := by
  have := pr_inner n n hf hf
  rw [ite_eq_left rfl] at this
  unfold q; rw [← this]; exact integral_nonneg fun p => mul_self_nonneg _

lemma q_cs (n : ℕ) (hf : BM f) (hh : BM h) : q n f h ^ 2 ≤ q n f f * q n h h := by
  have a := pr_inner n n hf hh
  have b := pr_inner n n hf hf
  have c := pr_inner n n hh hh
  rw [ite_eq_left rfl] at a b c
  unfold q
  rw [← a, ← b, ← c]
  simpa only [pow_two] using cs sg (pr_bm n hf) (pr_bm n hh)

lemma pr_sub (n : ℕ) (hf : BM f) (hh : BM h) (p : S2) : pr n (fun p => f p - h p) p = pr n f p - pr n h p := by
  have b := BM.of_cont (P_cont_right n p)
  unfold pr
  simp only [mul_sub]
  rw [integral_sub ((b.mul hf).int _) ((b.mul hh).int _)]; ring

lemma q_sub_right (n : ℕ) (hf : BM f) (hh : BM h) (hk : BM k) : q n f (fun p => h p - k p) = q n f h - q n f k := by
  unfold q
  simp only [mul_sub]
  rw [integral_sub (((pr_bm n hf).mul hh).int _) (((pr_bm n hf).mul hk).int _)]

lemma q_sub_self (n : ℕ) (hf : BM f) (hh : BM h) : q n (fun p => f p - h p) (fun p => f p - h p) = q n f f - 2 * q n f h + q n h h := by
  rw [q_sub_right n (hf.sub hh) hf hh, q_comm n (hf.sub hh) hf, q_comm n (hf.sub hh) hh, q_sub_right n hf hf hh, q_sub_right n hh hf hh, q_comm n hh hf]; ring

/-- An even function has no odd parts. -/
lemma pr_odd {n : ℕ} (hn : Odd n) (hf : BM f) (even : ∀ p, f (-p) = f p) (p : S2) : pr n f p = 0 := by
  have h := int_neg (f := fun q => P n p q * f q) ((BM.of_cont (P_cont_right n p)).mul hf).meas
  have e : ∀ q, P n p (-q) * f (-q) = -(P n p q * f q) := fun q => by
    unfold P; rw [dot_neg_right, L_neg, hn.neg_one_pow, even]; ring
  simp only [e, integral_neg] at h
  unfold pr; rw [show ∫ q, P n p q * f q ∂sg = 0 by linarith, mul_zero]

lemma pr_zero (p : S2) : pr 0 f p = ∫ q, f q ∂sg := by simp [pr, P]

lemma q_zero (h : S2 → ℝ) : q 0 f h = (∫ p, f p ∂sg) * ∫ p, h p ∂sg := by
  unfold q; simp only [pr_zero]; rw [integral_const_mul]

/-- The double integral. -/
lemma q_kernel (n : ℕ) (f h : S2 → ℝ) : q n f h = ∫ p, h p * ∫ r, (2 * n + 1) * P n p r * f r ∂sg ∂sg := by
  unfold q pr; congr 1; funext p; rw [← integral_const_mul, mul_comm]; congr 1
  congr 1; funext r; ring

end

/-! ### Caps -/

/-- The cap of 45 degrees round the line of `y`. -/
noncomputable def cp (y p : S2) : ℝ := if 1 / 2 < dot p y ^ 2 then 1 else 0

lemma ind_bm : BM fun t : ℝ => if (1 : ℝ) / 2 < t ^ 2 then (1 : ℝ) else 0 :=
  ⟨Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const, 1, fun t => by split_ifs <;> simp⟩

lemma cp_bm (y : S2) : BM (cp y) := ind_bm.comp (dot_cont_left y).measurable

/-- The integral over a cap. -/
lemma cap_int {g : ℝ → ℝ} (hg : Continuous g) (ev : ∀ t, g (-t) = g t) (y : S2) : ∫ p, cp y p * g (dot p y) ∂sg = ∫ t in cc..1, g t := by
  let cl : ℝ → ℝ := fun t => max (-1) (min 1 t)
  have ccl : Continuous cl := by fun_prop
  have ran : ∀ t, cl t ∈ Icc (-1 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have b : BM fun t => (if (1 : ℝ) / 2 < t ^ 2 then (1 : ℝ) else 0) * g (cl t) := by
    refine ind_bm.mul ⟨(hg.comp ccl).measurable, ?_⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) hg.continuousOn
    exact ⟨M, fun t => hM _ (ran t)⟩
  have h := law_abs b y
  have e : ∀ p, (if (1 : ℝ) / 2 < |dot p y| ^ 2 then (1 : ℝ) else 0) * g (cl |dot p y|) = cp y p * g (dot p y) := fun p => by
    have : cl |dot p y| = |dot p y| := by
      simp only [cl]; rw [min_eq_right (abs_dot p y), max_eq_right (by linarith [abs_nonneg (dot p y)])]
    rw [this, sq_abs]
    rcases abs_choice (dot p y) with h | h <;> rw [h]
    · rfl
    · rw [ev]; rfl
  simp only [e] at h
  rw [h]
  have i : ∀ a b, IntervalIntegrable (fun t => (if (1 : ℝ) / 2 < t ^ 2 then (1 : ℝ) else 0) * g (cl t)) volume a b := fun u v => by
    obtain ⟨M, hM⟩ := b.bdd
    exact (intervalIntegrable_const (c := M)).mono_fun b.meas.aestronglyMeasurable (Eventually.of_forall fun t => by
      have := hM t; beta_reduce; rw [Real.norm_eq_abs]; exact this.trans (le_abs_self _))
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 cc) (i cc 1)]
  have z : ∫ t in (0 : ℝ)..cc, (if (1 : ℝ) / 2 < t ^ 2 then (1 : ℝ) else 0) * g (cl t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht
      rw [uIcc_of_le cc_pos.le] at ht
      have : ¬ (1 : ℝ) / 2 < t ^ 2 := by rw [not_lt, ← cc_sq]; exact pow_le_pow_left₀ ht.1 ht.2 2
      simp only [this, if_false, zero_mul]
  rw [z, zero_add]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le cc_lt.le] at ht
  have h1 : (1 : ℝ) / 2 < t ^ 2 := by rw [← cc_sq]; exact pow_lt_pow_left₀ ht.1 cc_pos.le (by norm_num)
  have h2 : cl t = t := by simp only [cl]; rw [min_eq_right ht.2, max_eq_right (by linarith [ht.1, cc_pos])]
  rw [ite_eq_left h1, h2, one_mul]

lemma cp_mean (y : S2) : ∫ p, cp y p ∂sg = 1 - cc := by
  have := cap_int (g := fun _ => 1) continuous_const (fun _ => rfl) y
  simpa using this

/-- **The part of a cap.** -/
lemma pr_cp (m : ℕ) (y p : S2) : pr (2 * m) (cp y) p = kap m * P (2 * m) y p := by
  have h := zonal (2 * m) (φ := fun t => if (1 : ℝ) / 2 < t ^ 2 then (1 : ℝ) else 0) (y := y) (cp_bm y) p
  have h2 := cap_int (L_cont (2 * m)) (L_even m) y
  have e : ∫ r, P (2 * m) p r * cp y r ∂sg = ∫ r, (if (1 : ℝ) / 2 < dot r y ^ 2 then (1 : ℝ) else 0) * P (2 * m) r p ∂sg := by
    congr 1; funext r; rw [P_comm, mul_comm]; rfl
  unfold pr kap
  rw [e, h, show ∫ r, (if (1 : ℝ) / 2 < dot r y ^ 2 then (1 : ℝ) else 0) * P (2 * m) r y ∂sg = ∫ t in cc..1, L (2 * m) t from h2]
  push_cast; ring

lemma pr_const {n : ℕ} (hn : 0 < n) (c : ℝ) (p : S2) : pr n (fun _ => c) p = 0 := by
  have h := law_poly (lp n) p
  have z := mean_lp_mul (n := n) (f := 1) (by simpa using hn)
  rw [mul_one] at z
  have : ∫ r, P n p r * c ∂sg = 0 := by
    rw [integral_mul_const]
    have : ∫ r, P n p r ∂sg = 0 := by rw [← z, ← h]; congr 1; funext r; rw [P_comm]; rfl
    rw [this, zero_mul]
  unfold pr; rw [this, mul_zero]

lemma pr_sum {ι : Type*} (s : Finset ι) {f : ι → S2 → ℝ} (hf : ∀ i, BM (f i)) (n : ℕ) (p : S2) : pr n (fun p => ∑ i ∈ s, f i p) p = ∑ i ∈ s, pr n (f i) p := by
  have b := BM.of_cont (P_cont_right n p)
  unfold pr
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => (b.mul (hf i)).int _, Finset.mul_sum]

/-! ### The system -/

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The unit vector of a ray in a base, on the sphere. -/
noncomputable def yv (hU : NoCap x T) (i : Pr V) : S2 := ⟨ry x i, by rw [mem_sphere_zero_iff_norm]; exact IslandAreas.ry_norm hU i⟩

/-- The number of missed bases. -/
noncomputable def Mf (x : V → E) (T : Finset (Finset V)) (p : S2) : ℝ := num x T p
/-- Exactly one base is missed. -/
noncomputable def Af (x : V → E) (T : Finset (Finset V)) (p : S2) : ℝ := if num x T p = 1 then 1 else 0
/-- `2 - M`. -/
noncomputable def Yf (x : V → E) (T : Finset (Finset V)) (p : S2) : ℝ := 2 - Mf x T p
/-- `(M - 2)₊`, as `A - Y`. -/
noncomputable def Xf (x : V → E) (T : Finset (Finset V)) (p : S2) : ℝ := Af x T p - Yf x T p

section
variable (hU : NoCap x T)
include hU

lemma caps_sum (p : S2) : ∑ i ∈ inc T, cp (yv hU i) p = T.card - Mf x T p := by
  have := IslandAreas.hits hU (p : E)
  rw [p.norm] at this
  unfold Mf; rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cp dot yv; norm_num

lemma Mf_ge (p : S2) : 1 ≤ Mf x T p := by unfold Mf; exact_mod_cast IslandAreas.num_pos hU p

lemma Mf_bm : BM (Mf x T) := by
  have e : Mf x T = fun p => (T.card : ℝ) - ∑ i ∈ inc T, cp (yv hU i) p := by funext p; rw [caps_sum hU]; ring
  rw [e]; exact (BM.const _).sub (BM.sum _ fun i _ => cp_bm _)

lemma Yf_bm : BM (Yf x T) := (BM.const 2).sub (Mf_bm hU)

omit hU in
lemma Af_eq (p : S2) : Af x T p = if Mf x T p = 1 then 1 else 0 := by unfold Af Mf; simp only [Nat.cast_eq_one]

lemma Af_bm : BM (Af x T) := by
  refine ⟨?_, 1, fun p => by unfold Af; split_ifs <;> simp⟩
  have : Af x T = fun p => if Mf x T p = 1 then 1 else 0 := by funext p; exact Af_eq p
  rw [this]
  exact Measurable.ite (measurableSet_eq_fun (Mf_bm hU).meas measurable_const) measurable_const measurable_const

lemma Xf_bm : BM (Xf x T) := (Af_bm hU).sub (Yf_bm hU)

lemma pointwise (p : S2) : 0 ≤ Xf x T p ∧ Af x T p * Yf x T p = Af x T p ∧ Af x T p * Af x T p = Af x T p ∧
    Mf x T p * Xf x T p = Xf x T p + Mf x T p ^ 2 - 3 * Mf x T p + 2 := by
  have h1 := IslandAreas.num_pos hU (p : E)
  unfold Xf Yf Af Mf
  split_ifs with h
  · rw [h]; norm_num
  · have : (2 : ℝ) ≤ num x T p := by exact_mod_cast (by omega : 2 ≤ num x T (p : E))
    refine ⟨by linarith, by ring, by ring, by ring⟩

lemma even_M (p : S2) : Mf x T (-p) = Mf x T p := by
  have a := caps_sum hU p
  have b := caps_sum hU (-p)
  have : ∀ i, cp (yv hU i) (-p) = cp (yv hU i) p := fun i => by unfold cp; rw [dot_neg, neg_sq]
  simp only [this] at b; linarith

omit hU in
lemma even_of (h : ∀ p, Mf x T (-p) = Mf x T p) (p : S2) : Yf x T (-p) = Yf x T p ∧ Af x T (-p) = Af x T p := by
  rw [Af_eq, Af_eq]; unfold Yf; rw [h]; exact ⟨rfl, rfl⟩

/-- **(5), first line**: the part of `Y`. -/
lemma pr_Y {m : ℕ} (hm : 1 ≤ m) (p : S2) : pr (2 * m) (Yf x T) p = kap m * ∑ i ∈ inc T, P (2 * m) (yv hU i) p := by
  have e : Yf x T = fun p => (∑ i ∈ inc T, cp (yv hU i) p) - (T.card - 2) := by funext p; rw [caps_sum hU]; unfold Yf; ring
  rw [e, pr_sub _ (BM.sum _ fun i _ => cp_bm _) (BM.const _), pr_const (by omega), pr_sum _ (fun i => cp_bm _), sub_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => pr_cp m _ p

/-- The same with any function. -/
lemma q_Y {m : ℕ} (hm : 1 ≤ m) {h : S2 → ℝ} (hh : BM h) : q (2 * m) (Yf x T) h = ∫ p, h p * (kap m * ∑ i ∈ inc T, P (2 * m) (yv hU i) p) ∂sg := by
  unfold q; congr 1; funext p; rw [pr_Y hU hm, mul_comm]

/-- **(5), second line**: the energy of the rays. -/
lemma q_YY {m : ℕ} (hm : 1 ≤ m) : q (2 * m) (Yf x T) (Yf x T) = kap m ^ 2 / (4 * m + 1) * ∑ i ∈ inc T, ∑ j ∈ inc T, P (2 * m) (yv hU i) (yv hU j) := by
  rw [q_Y hU hm (Yf_bm hU)]
  have e : ∀ p, Yf x T p * (kap m * ∑ i ∈ inc T, P (2 * m) (yv hU i) p) = ∑ i ∈ inc T, kap m * (P (2 * m) (yv hU i) p * Yf x T p) := fun p => by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (((BM.of_cont (P_cont_right _ _)).mul (Yf_bm hU)).smul _).int _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := pr_Y hU hm (yv hU i)
  unfold pr at h
  have p0 : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
  have h : ∫ r, P (2 * m) (yv hU i) r * Yf x T r ∂sg = kap m * (∑ j ∈ inc T, P (2 * m) (yv hU j) (yv hU i)) / (4 * m + 1) := by
    rw [eq_div_iff p0, ← h]; push_cast; ring
  rw [integral_const_mul, h, Finset.sum_congr rfl fun j _ => P_comm (2 * m) (yv hU j) (yv hU i)]
  field_simp

lemma sum_P2 (p : S2) : ∑ i ∈ inc T, P 2 (yv hU i) p = 0 := by
  have h := IslandAreas.sum_sq hU p.norm
  have c := IslandAreas.inc_card hU
  have e : ∀ i, P 2 (yv hU i) p = 3 / 2 * ⟪(p : E), ry x i⟫_ℝ ^ 2 - 1 / 2 := fun i => by
    unfold P; rw [L_two, dot_comm]; unfold dot yv; ring
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h, Finset.sum_const, c, nsmul_eq_mul]; push_cast; ring

/-- `Y` has no part of degree two. -/
lemma q_Y2 {h : S2 → ℝ} (hh : BM h) : q 2 (Yf x T) h = 0 := by
  have := q_Y hU (m := 1) le_rfl hh
  simp only [mul_one, sum_P2 hU, mul_zero, integral_zero] at this
  exact this

end

/-! ### Two caps -/

lemma cp_cp (y z : S2) : ∫ p, cp y p * cp z p ∂sg = StarBases.sh (StarBases.cap (y : E) ∩ StarBases.cap (z : E)) := by
  have ms := (StarBases.measurableSet_cap (y : E)).inter (StarBases.measurableSet_cap (z : E))
  have h := ball_eq (F := (StarBases.cap (y : E) ∩ StarBases.cap (z : E)).indicator 1) ⟨measurable_one.indicator ms, 1, fun p => by
      by_cases h : p ∈ StarBases.cap (y : E) ∩ StarBases.cap (z : E) <;> simp [h]⟩ (fun r p hr => by
    have : r • p ∈ StarBases.cap (y : E) ∩ StarBases.cap (z : E) ↔ p ∈ StarBases.cap (y : E) ∩ StarBases.cap (z : E) := by
      have k : ∀ v : E, r • p ∈ StarBases.cap v ↔ p ∈ StarBases.cap v := fun v => by
        unfold StarBases.cap StarBases.Near
        simp only [mem_ofPred_eq, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs]
        have : 0 < r ^ 2 := by positivity
        rw [mul_assoc, mul_left_comm (2 : ℝ), mul_lt_mul_iff_right₀ this]
      rw [mem_inter_iff, mem_inter_iff, k, k]
    by_cases h : p ∈ StarBases.cap (y : E) ∩ StarBases.cap (z : E)
    · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.1 h'))])
  rw [integral_indicator_one ms] at h
  unfold StarBases.sh; rw [h]
  congr 1; funext p
  have k : ∀ v : S2, (p : E) ∈ StarBases.cap (v : E) ↔ 1 / 2 < dot p v ^ 2 := fun v => by
    unfold StarBases.cap StarBases.Near dot
    simp only [mem_ofPred_eq, p.norm, v.norm]
    constructor <;> intro h <;> linarith
  have m : (p : E) ∈ StarBases.cap (y : E) ∩ StarBases.cap (z : E) ↔ 1 / 2 < dot p y ^ 2 ∧ 1 / 2 < dot p z ^ 2 := by rw [mem_inter_iff, k, k]
  unfold cp
  by_cases h1 : 1 / 2 < dot p y ^ 2
  · by_cases h2 : 1 / 2 < dot p z ^ 2
    · rw [ite_eq_left h1, ite_eq_left h2, indicator_of_mem (m.2 ⟨h1, h2⟩)]; simp
    · rw [ite_eq_right h2, indicator_of_notMem fun h => h2 (m.1 h).2, mul_zero]
  · rw [ite_eq_right h1, indicator_of_notMem fun h => h1 (m.1 h).1, zero_mul]

end AveragedFrames
