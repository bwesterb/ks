import AveragedFrames.Zonal

/-!
# Completeness: the parts of all degrees together give the function back

`pr n f p = (2n+1) ∫ P_n(p · q) f(q) dq`.  `parts`: the group mean of `f(gu) h(gw)` is the limit of the partial sums of `P_n(u · w) ∫ (pr n f) h`.  (With `u = w`: `∫ f h` is the limit of `Σ ∫ (pr n f) h`.)
The proof smooths a continuous function by the kernels `(n+1) ((1+p·q)/2)^n`, which are polynomials in `p · q`.
-/

open MeasureTheory Set Polynomial Filter
open scoped InnerProductSpace Topology
open TriangleRules
open FrameCover (U3)

namespace AveragedFrames

/-- **Cauchy and Schwarz.** -/
lemma cs {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f h : α → ℝ} (hf : BM f) (hh : BM h) :
    (∫ p, f p * h p ∂μ) ^ 2 ≤ (∫ p, f p ^ 2 ∂μ) * ∫ p, h p ^ 2 ∂μ := by
  have f2 : BM fun p => f p ^ 2 := by simpa [pow_two] using hf.mul hf
  have h2 : BM fun p => h p ^ 2 := by simpa [pow_two] using hh.mul hh
  have := discrim_le_zero (a := ∫ p, f p ^ 2 ∂μ) (b := 2 * ∫ p, f p * h p ∂μ) (c := ∫ p, h p ^ 2 ∂μ) (fun x => by
    have : 0 ≤ ∫ p, (x * f p + h p) ^ 2 ∂μ := integral_nonneg fun p => sq_nonneg _
    have e : ∀ p, (x * f p + h p) ^ 2 = x * x * f p ^ 2 + 2 * x * (f p * h p) + h p ^ 2 := fun p => by ring
    simp only [e] at this
    rw [integral_add ((f2.smul _).add ((hf.mul hh).smul _) |>.int _) (h2.int _), integral_add ((f2.smul _).int _) (((hf.mul hh).smul _).int _),
      integral_const_mul, integral_const_mul] at this
    linarith)
  unfold discrim at this
  nlinarith

/-- **The part of degree `n`.** -/
noncomputable def pr (n : ℕ) (f : S2 → ℝ) (p : S2) : ℝ := (2 * n + 1) * ∫ q, P n p q * f q ∂sg

section
variable {f h : S2 → ℝ}

lemma ker_bm (n : ℕ) (hf : BM f) : BM fun z : S2 × S2 => P n z.1 z.2 * f z.2 :=
  (BM.of_cont (P_cont n)).mul (hf.comp measurable_snd)

lemma pr_bm (n : ℕ) (hf : BM f) : BM (pr n f) := ((ker_bm n hf).integral sg).smul _

lemma pr_self (n : ℕ) (hf : BM f) (hh : BM h) : ∫ p, pr n f p * h p ∂sg = ∫ p, f p * pr n h p ∂sg := by
  have b : BM fun z : S2 × S2 => P n z.1 z.2 * f z.2 * h z.1 := (ker_bm n hf).mul (hh.comp measurable_fst)
  have s := b.swap sg sg
  unfold pr
  have e1 : ∀ p, (2 * (n : ℝ) + 1) * (∫ q, P n p q * f q ∂sg) * h p = (2 * n + 1) * ∫ q, P n p q * f q * h p ∂sg := fun p => by
    rw [integral_mul_const]; ring
  have e2 : ∀ q, f q * ((2 * (n : ℝ) + 1) * ∫ p, P n q p * h p ∂sg) = (2 * n + 1) * ∫ p, P n p q * f q * h p ∂sg := fun q => by
    rw [mul_left_comm, ← integral_const_mul]; congr 2; funext p; rw [P_comm]; ring
  simp only [e1, e2]
  rw [integral_const_mul, integral_const_mul]; exact congrArg _ s

lemma pr_pr (m n : ℕ) (hf : BM f) (x : S2) : pr m (pr n f) x = if m = n then pr n f x else 0 := by
  have b : BM fun z : S2 × S2 => P m x z.1 * (P n z.1 z.2 * f z.2) := (BM.of_cont ((P_cont_right m x).comp continuous_fst)).mul (ker_bm n hf)
  have s := b.swap sg sg
  have e1 : ∀ p, P m x p * pr n f p = (2 * n + 1) * ∫ q, P m x p * (P n p q * f q) ∂sg := fun p => by
    unfold pr; rw [integral_const_mul]; ring
  have e2 : ∀ q, ∫ p, P m x p * (P n p q * f q) ∂sg = (if m = n then P n x q / (2 * n + 1) else 0) * f q := fun q => by
    rw [← reproducing m n x q, ← integral_mul_const]; congr 1; funext p; ring
  unfold pr at e1 ⊢
  simp only [e1]
  rw [integral_const_mul, s]
  simp only [e2]
  have p0 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  split_ifs with hmn
  · subst hmn
    rw [← mul_assoc, ← integral_const_mul, ← integral_const_mul]
    congr 1; funext q; field_simp
  · simp

/-- Parts of different degrees are orthogonal. -/
lemma pr_inner (m n : ℕ) (hf : BM f) (hh : BM h) : ∫ p, pr m f p * pr n h p ∂sg = if m = n then ∫ p, pr n f p * h p ∂sg else 0 := by
  rw [pr_self m hf (pr_bm n hh)]
  simp only [pr_pr m n hh]
  split_ifs with hmn
  · exact (pr_self n hf hh).symm
  · simp

/-- **The group mean of a part.** -/
lemma pr_group (n : ℕ) (hf : BM f) (hh : BM h) (u w : S2) :
    ∫ g, pr n f (act g u) * h (act g w) ∂nu = P n u w * ∫ p, pr n f p * h p ∂sg := by
  have key : ∀ u w : S2, ∫ g, pr n f (act g u) * h (act g w) ∂nu = (2 * n + 1) * (P n u w * ∫ q, f q * ∫ p, P n p q * h p ∂sg ∂sg) := fun u w => by
    have c : Continuous fun z : U3 × S2 => P n (act z.1 u) z.2 := (P_cont n).comp (((act_cont u).comp continuous_fst).prodMk continuous_snd)
    have b : BM fun z : U3 × S2 => P n (act z.1 u) z.2 * f z.2 * h (act z.1 w) :=
      ((BM.of_cont c).mul (hf.comp measurable_snd)).mul (hh.comp ((act_cont w).measurable.comp measurable_fst))
    have s := b.swap nu sg
    have e1 : ∀ g, pr n f (act g u) * h (act g w) = (2 * n + 1) * ∫ q, P n (act g u) q * f q * h (act g w) ∂sg := fun g => by
      unfold pr; rw [integral_mul_const]; ring
    have e2 : ∀ q, ∫ g, P n (act g u) q * f q * h (act g w) ∂nu = P n u w * (f q * ∫ p, P n p q * h p ∂sg) := fun q => by
      rw [mul_left_comm, ← multiplier n hh u w q, ← integral_const_mul]; congr 1; funext g; ring
    simp only [e1]
    rw [integral_const_mul, s]
    simp only [e2]
    rw [integral_const_mul]
  have k1 := key w w
  rw [P_self, one_mul, int_act (f := fun p => pr n f p * h p) ((pr_bm n hf).mul hh).meas w] at k1
  rw [key, k1]; ring

/-- The sum of the parts of degree below `N`. -/
noncomputable def S (N : ℕ) (f : S2 → ℝ) (p : S2) : ℝ := ∑ n ∈ Finset.range N, pr n f p

lemma S_bm (N : ℕ) (hf : BM f) : BM (S N f) := BM.sum _ fun n _ => pr_bm n hf

lemma S_orth {N k : ℕ} (hk : k < N) (hf : BM f) (hh : BM h) : ∫ p, (f p - S N f p) * pr k h p ∂sg = 0 := by
  have e : ∀ p, (f p - S N f p) * pr k h p = f p * pr k h p - ∑ n ∈ Finset.range N, pr n f p * pr k h p := fun p => by
    unfold S; rw [sub_mul, Finset.sum_mul]
  simp only [e]
  have b : ∀ n, BM fun p => pr n f p * pr k h p := fun n => (pr_bm n hf).mul (pr_bm k hh)
  rw [integral_sub ((hf.mul (pr_bm k hh)).int _) ((BM.sum _ fun n _ => b n).int _), integral_finsetSum _ fun n _ => (b n).int _]
  simp only [pr_inner _ k hf hh]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hk), pr_self k hf hh, sub_self]

/-- **Best approximation.** -/
lemma best {N : ℕ} (hf : BM f) (hh : BM h) (c : ℕ → ℝ) :
    ∫ p, (f p - S N f p) ^ 2 ∂sg ≤ ∫ p, (f p - ∑ k ∈ Finset.range N, c k * pr k h p) ^ 2 ∂sg := by
  let R := fun p => f p - S N f p
  let D := fun p => S N f p - ∑ k ∈ Finset.range N, c k * pr k h p
  have bR : BM R := hf.sub (S_bm N hf)
  have bg : ∀ k, BM fun p => c k * pr k h p := fun k => (pr_bm k hh).smul _
  have bD : BM D := (S_bm N hf).sub (BM.sum _ fun k _ => bg k)
  have z : ∫ p, R p * D p ∂sg = 0 := by
    have e : ∀ p, R p * D p = ∑ k ∈ Finset.range N, (R p * pr k f p - c k * (R p * pr k h p)) := fun p => by
      simp only [D, S]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun k _ => ((bR.mul (pr_bm k hf)).sub ((bR.mul (pr_bm k hh)).smul _)).int _]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [integral_sub ((bR.mul (pr_bm k hf)).int _) (((bR.mul (pr_bm k hh)).smul _).int _), integral_const_mul,
      S_orth (Finset.mem_range.1 hk) hf hf, S_orth (Finset.mem_range.1 hk) hf hh]; ring
  have e : ∀ p, (f p - ∑ k ∈ Finset.range N, c k * pr k h p) ^ 2 = R p ^ 2 + 2 * (R p * D p) + D p ^ 2 := fun p => by simp only [R, D]; ring
  have bR2 : BM fun p => R p ^ 2 := by simpa [pow_two] using bR.mul bR
  have bD2 : BM fun p => D p ^ 2 := by simpa [pow_two] using bD.mul bD
  simp only [e]
  rw [integral_add ((bR2.add ((bR.mul bD).smul 2)).int _) (bD2.int _), integral_add (bR2.int _) (((bR.mul bD).smul 2).int _), integral_const_mul, z]
  have : 0 ≤ ∫ p, D p ^ 2 ∂sg := integral_nonneg fun p => sq_nonneg _
  simp only [R]; linarith

end

/-- Every polynomial is a combination of the `P_n`. -/
lemma expand (N : ℕ) : ∀ f : ℝ[X], f.natDegree < N → ∃ c : ℕ → ℝ, f = ∑ k ∈ Finset.range N, C (c k) * lp k := by
  induction N with
  | zero => intro f h; omega
  | succ N ih =>
    intro f h
    obtain ⟨a, ha⟩ : ∃ a, a = f.coeff N / (lp N).coeff N := ⟨_, rfl⟩
    have g0 : (f - C a * lp N).coeff N = 0 := by rw [coeff_sub, coeff_C_mul, ha, div_mul_cancel₀ _ (lead_pos N).ne', sub_self]
    have gd : (f - C a * lp N).natDegree ≤ N := (natDegree_sub_le _ _).trans (max_le (by omega) ((natDegree_C_mul_le _ _).trans (deg_le N)))
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · refine ⟨fun _ => a, ?_⟩
      rw [Finset.sum_range_one]
      have := eq_C_of_natDegree_le_zero gd
      rw [g0, C_0] at this; exact sub_eq_zero.1 this
    · have : (f - C a * lp N).natDegree < N := by
        refine lt_of_le_of_ne gd fun e => ?_
        have hz : f - C a * lp N = 0 := by rw [← leadingCoeff_eq_zero, leadingCoeff, e, g0]
        rw [hz, natDegree_zero] at e; omega
      obtain ⟨c, hc⟩ := ih _ this
      refine ⟨fun k => if k = N then a else c k, ?_⟩
      rw [Finset.sum_range_succ]; beta_reduce; rw [ite_eq_left rfl]
      have : ∑ k ∈ Finset.range N, C (if k = N then a else c k) * lp k = ∑ k ∈ Finset.range N, C (c k) * lp k :=
        Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.mem_range.1 hk).ne]
      rw [this, ← hc]; ring

/-- The smoothing polynomial. -/
noncomputable def psi (n : ℕ) : ℝ[X] := C ((n : ℝ) + 1) * (C (1 / 2) * (1 + X)) ^ n

lemma psi_eval (n : ℕ) (t : ℝ) : (psi n).eval t = (n + 1) * ((1 + t) / 2) ^ n := by
  simp only [psi, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]; ring

lemma psi_mean (n : ℕ) : mean (psi n) = 1 := by
  unfold mean
  simp only [psi_eval]
  have : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * ((1 + t) / 2) ^ (n + 1)) ((n + 1) * ((1 + t) / 2) ^ n) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) t := ((hasDerivAt_id t).const_add 1).div_const 2
    have h2 := (h1.fun_pow (n + 1)).const_mul 2
    refine h2.congr_deriv ?_
    rw [Nat.add_sub_cancel]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => this t) (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

lemma psi_deg (n : ℕ) : (psi n).natDegree < n + 1 := by
  refine Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_))
  have : (C (1 / 2) * (1 + X) : ℝ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (by simp))
  calc _ ≤ n * 1 := Nat.mul_le_mul_left _ this
    _ = n := mul_one _

/-- Smoothing a continuous function changes it by little. -/
lemma smooth {h : S2 → ℝ} (hc : Continuous h) {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p, |h p - ∫ q, (psi n).eval (dot p q) * h q ∂sg| ≤ ε := by
  obtain ⟨M, hM⟩ := (BM.of_cont hc).bdd
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM e0)
  have uc := CompactSpace.uniformContinuous_of_continuous hc
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuous_iff.1 uc (ε / 2) (by linarith)
  let r := 1 - min (δ ^ 2 / 4) 1
  have m0 : 0 < min (δ ^ 2 / 4) 1 := lt_min (by positivity) one_pos
  have r0 : 0 ≤ r := by simp only [r]; linarith [min_le_right (δ ^ 2 / 4) 1]
  have r1 : r < 1 := by simp only [r]; linarith
  have lim : Tendsto (fun n : ℕ => 2 * M * (((n : ℝ) + 1) * r ^ n)) atTop (𝓝 0) := by
    have a := tendsto_self_mul_const_pow_of_lt_one r0 r1
    have b := tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1
    have := (a.add b).const_mul (2 * M)
    simp only [add_zero, mul_zero] at this
    refine this.congr fun n => by ring
  obtain ⟨n₀, hn⟩ := (lim.eventually_lt_const (show (0 : ℝ) < ε / 2 by linarith)).exists_forall_of_atTop
  refine ⟨n₀, fun n hge p => ?_⟩
  have bψ : BM fun q => (psi n).eval (dot p q) := BM.of_cont ((psi n).continuous.comp (dot_cont_right p))
  have one : ∫ q, (psi n).eval (dot p q) ∂sg = 1 := by
    have := law_poly (psi n) p; simp only [dot_comm _ p] at this; rw [this, psi_mean]
  have bh := BM.of_cont hc
  have e : h p - ∫ q, (psi n).eval (dot p q) * h q ∂sg = ∫ q, (psi n).eval (dot p q) * (h p - h q) ∂sg := by
    have : ∀ q, (psi n).eval (dot p q) * (h p - h q) = (psi n).eval (dot p q) * h p - (psi n).eval (dot p q) * h q := fun q => by ring
    simp only [this]
    rw [integral_sub ((bψ.mul (BM.const _)).int _) ((bψ.mul bh).int _), integral_mul_const, one, one_mul]
  have pt : ∀ q, |(psi n).eval (dot p q) * (h p - h q)| ≤ ε / 2 * (psi n).eval (dot p q) + ε / 2 := fun q => by
    have dm := dot_mem p q
    have x0 : 0 ≤ (1 + dot p q) / 2 := by linarith [dm.1]
    have ψ0 : 0 ≤ (psi n).eval (dot p q) := by rw [psi_eval]; positivity
    rw [abs_mul, abs_of_nonneg ψ0]
    by_cases hd : dist p q < δ
    · have := (hδ hd).le
      rw [Real.dist_eq] at this
      nlinarith
    · have d2 : dist p q ^ 2 = 2 - 2 * dot p q := by
        rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, p.norm, q.norm]; unfold dot; ring
      have : (1 + dot p q) / 2 ≤ r := by
        have := pow_le_pow_left₀ δ0.le (not_lt.1 hd) 2
        simp only [r]; linarith [min_le_left (δ ^ 2 / 4) 1]
      have a := pow_le_pow_left₀ x0 this n
      have b : |h p - h q| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM p, hM q])
      have c : (psi n).eval (dot p q) ≤ (n + 1) * r ^ n := by rw [psi_eval]; exact mul_le_mul_of_nonneg_left a (by positivity)
      calc _ ≤ ((n + 1) * r ^ n) * (2 * M) := mul_le_mul c b (abs_nonneg _) (by positivity)
        _ ≤ ε / 2 := by have := (hn n hge).le; linarith
        _ ≤ _ := by have : 0 ≤ ε / 2 * (psi n).eval (dot p q) := by positivity
                    linarith
  rw [e]
  have bd : BM fun q => (psi n).eval (dot p q) * (h p - h q) := bψ.mul ((BM.const _).sub bh)
  have bb : BM fun q => ε / 2 * (psi n).eval (dot p q) + ε / 2 := (bψ.smul _).add (BM.const _)
  refine (abs_integral_le_integral_abs).trans ((integral_mono (bd.int _).abs (bb.int _) pt).trans (le_of_eq ?_))
  rw [integral_add ((bψ.smul _).int _) ((BM.const _).int _), integral_const_mul, one]; simp

/-- **Completeness.** -/
theorem complete {f : S2 → ℝ} (hf : BM f) {ε : ℝ} (he : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∫ p, (f p - S N f p) ^ 2 ∂sg ≤ ε := by
  -- a continuous function near `f`
  have ml : MemLp f 2 sg := by
    obtain ⟨M, hM⟩ := hf.bdd
    exact MemLp.of_bound hf.meas.aestronglyMeasurable M (Eventually.of_forall hM)
  obtain ⟨h, hh, -⟩ := ml.exists_boundedContinuous_eLpNorm_sub_le (by simp) (ε := ENNReal.ofReal (Real.sqrt (ε / 4))) (by simp [he])
  have bh : BM h := BM.of_cont h.continuous
  have near : ∫ p, (f p - h p) ^ 2 ∂sg ≤ ε / 4 := by
    have b := hf.sub bh
    have m2 : MemLp (fun p => f p - h p) 2 sg := by
      obtain ⟨M, hM⟩ := b.bdd
      exact MemLp.of_bound b.meas.aestronglyMeasurable M (Eventually.of_forall hM)
    have e := m2.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)
    have hh : eLpNorm (fun p => f p - h p) 2 sg ≤ ENNReal.ofReal (Real.sqrt (ε / 4)) := hh
    rw [e, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at hh
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] at hh
    have i0 : 0 ≤ ∫ p, (f p - h p) ^ 2 ∂sg := integral_nonneg fun p => sq_nonneg _
    have := pow_le_pow_left₀ (Real.rpow_nonneg i0 _) hh 2
    rw [Real.sq_sqrt (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul i0] at this
    norm_num at this; exact this
  obtain ⟨n, hn⟩ := smooth h.continuous (ε := Real.sqrt (ε / 4)) (Real.sqrt_pos.2 (by linarith))
  refine ⟨n + 1, fun N hN => ?_⟩
  obtain ⟨c, hc⟩ := expand N (psi n) ((psi_deg n).trans_le hN)
  have g : ∀ p, ∫ q, (psi n).eval (dot p q) * h q ∂sg = ∑ k ∈ Finset.range N, c k / (2 * k + 1) * pr k h p := fun p => by
    have e : ∀ q, (psi n).eval (dot p q) * h q = ∑ k ∈ Finset.range N, c k * (P k p q * h q) := fun q => by
      conv_lhs => rw [hc]
      rw [eval_finsetSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [eval_mul, eval_C]; unfold P L; ring
    simp only [e]
    rw [integral_finsetSum _ fun k _ => (((BM.of_cont (P_cont_right k p)).mul bh).smul _).int _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]; unfold pr
    have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  refine (best hf bh fun k => c k / (2 * k + 1)).trans ?_
  have bg : BM fun p => ∑ k ∈ Finset.range N, c k / (2 * (k : ℝ) + 1) * pr k h p := BM.sum _ fun k _ => (pr_bm k bh).smul _
  have b2 : BM fun p => (f p - h p) ^ 2 := by simpa [pow_two] using (hf.sub bh).mul (hf.sub bh)
  have b3 : BM fun p => (f p - ∑ k ∈ Finset.range N, c k / (2 * (k : ℝ) + 1) * pr k h p) ^ 2 := by simpa [pow_two] using (hf.sub bg).mul (hf.sub bg)
  calc _ ≤ ∫ p, (2 * (f p - h p) ^ 2 + 2 * (ε / 4)) ∂sg := by
        refine integral_mono (b3.int _) (((b2.smul 2).add (BM.const _)).int _) fun p => ?_
        have a := hn n le_rfl p
        rw [g] at a
        have a2 := pow_le_pow_left₀ (abs_nonneg _) a 2
        rw [sq_abs, Real.sq_sqrt (by linarith)] at a2
        beta_reduce
        nlinarith [sq_nonneg ((f p - h p) - (h p - ∑ k ∈ Finset.range N, c k / (2 * (k : ℝ) + 1) * pr k h p))]
    _ ≤ ε := by
        rw [integral_add ((b2.smul 2).int _) ((BM.const _).int _), integral_const_mul]; simp; linarith

/-- **The expansion of a group mean.** -/
theorem parts {f h : S2 → ℝ} (hf : BM f) (hh : BM h) (u w : S2) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, P n u w * ∫ p, pr n f p * h p ∂sg) atTop (𝓝 (∫ g, f (act g u) * h (act g w) ∂nu)) := by
  have mu := fun g => (act_cont g).measurable
  have lim : Tendsto (fun N => ∫ p, (f p - S N f p) ^ 2 ∂sg) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε he
    obtain ⟨N₀, h0⟩ := complete hf (half_pos he)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun p => sq_nonneg _)]
    linarith [h0 N hN]
  have lim2 : Tendsto (fun N => Real.sqrt ((∫ p, (f p - S N f p) ^ 2 ∂sg) * ∫ p, h p ^ 2 ∂sg)) atTop (𝓝 0) := by
    have := (lim.mul_const (∫ p, h p ^ 2 ∂sg)).sqrt; simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) lim2
  have bf := hf.comp (mu u)
  have bh := hh.comp (mu w)
  have bn : ∀ n, BM fun g => pr n f (act g u) * h (act g w) := fun n => ((pr_bm n hf).comp (mu u)).mul bh
  have bR : BM fun g => f (act g u) - S N f (act g u) := (hf.sub (S_bm N hf)).comp (mu u)
  have e : ∑ n ∈ Finset.range N, P n u w * ∫ p, pr n f p * h p ∂sg - ∫ g, f (act g u) * h (act g w) ∂nu
      = -∫ g, (f (act g u) - S N f (act g u)) * h (act g w) ∂nu := by
    have : ∀ g, (f (act g u) - S N f (act g u)) * h (act g w) = f (act g u) * h (act g w) - ∑ n ∈ Finset.range N, pr n f (act g u) * h (act g w) := fun g => by
      unfold S; rw [sub_mul, Finset.sum_mul]
    simp only [this]
    rw [integral_sub ((bf.mul bh).int _) ((BM.sum _ fun n _ => bn n).int _), integral_finsetSum _ fun n _ => (bn n).int _]
    simp only [pr_group _ hf hh]; ring
  rw [e, norm_neg, Real.norm_eq_abs]
  refine Real.abs_le_sqrt ((cs nu bR bh).trans (le_of_eq ?_))
  have r2 : Measurable fun p => (f p - S N f p) ^ 2 := (hf.sub (S_bm N hf)).meas.pow_const 2
  rw [int_act (f := fun p => (f p - S N f p) ^ 2) r2 u, int_act (f := fun p => h p ^ 2) (hh.meas.pow_const 2) w]

/-- With `u = w`. -/
theorem parts_one {f h : S2 → ℝ} (hf : BM f) (hh : BM h) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, ∫ p, pr n f p * h p ∂sg) atTop (𝓝 (∫ p, f p * h p ∂sg)) := by
  have := parts hf hh e0 e0
  simp only [P_self, one_mul] at this
  rwa [int_act (f := fun p => f p * h p) (hf.mul hh).meas e0] at this

end AveragedFrames
