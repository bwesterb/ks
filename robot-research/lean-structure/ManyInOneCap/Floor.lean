import ManyInOneCap.Statement

/-! # Inequality (2): a small maximum forces a large minimum -/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands OverlapIslands
open StarBases (sh c45 cap un norm_un)
open TenBases (ballMeasure)

namespace ManyInOneCap

/-! ### Lists of unit vectors -/

lemma near_smul_left {p v : E} {r : ℝ} (hr : r ≠ 0) : StarBases.Near (r • p) v ↔ StarBases.Near p v := by
  have h : 0 < r ^ 2 := by positivity
  unfold StarBases.Near
  rw [norm_smul, inner_smul_left, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, conj_trivial]
  rw [show r ^ 2 * ‖p‖ ^ 2 * ‖v‖ ^ 2 = r ^ 2 * (‖p‖ ^ 2 * ‖v‖ ^ 2) by ring,
    show 2 * (r ^ 2 * ⟪p, v⟫_ℝ ^ 2) = r ^ 2 * (2 * ⟪p, v⟫_ℝ ^ 2) by ring]
  exact mul_lt_mul_iff_right₀ h

lemma near_un {p v : E} (hv : v ≠ 0) : StarBases.Near p (un v) ↔ StarBases.Near p v :=
  StarBases.near_smul p v (inv_ne_zero (norm_ne_zero_iff.2 hv))

lemma near_un_left {p v : E} (hp : p ≠ 0) : StarBases.Near (un p) v ↔ StarBases.Near p v :=
  near_smul_left (inv_ne_zero (norm_ne_zero_iff.2 hp))

variable {ι : Type} [Fintype ι]

lemma count_un {x : ι → E} (hx : ∀ i, x i ≠ 0) (p : E) : count (fun i => un (x i)) p = count x p := by
  unfold count; simp only [near_un (hx _)]

lemma count_un_left (x : ι → E) {p : E} (hp : p ≠ 0) : count x (un p) = count x p := by
  unfold count; simp only [near_un_left hp]

lemma count_eq (x : ι → E) (p : E) : (count x p : ℝ) = ∑ i, (cap (x i)).indicator 1 p := by
  unfold count
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : StarBases.Near p (x i)
  · rw [ite_eq_left h, indicator_of_mem (show p ∈ cap (x i) from h)]; rfl
  · rw [ite_eq_right h, indicator_of_notMem (show p ∉ cap (x i) from h)]

lemma cap_real {v : E} (hv : v ≠ 0) : ballMeasure.real (cap v) = 4 / 3 * Real.pi * (1 - c45) := by
  have := StarBases.sh_cap hv
  unfold StarBases.sh at this
  rw [div_eq_iff StarBases.ball_pos.ne'] at this; linarith

/-! ### Integrals of a kernel -/

lemma P_integrable (m : ℕ) {p : E} (hp : ‖p‖ = 1) : Integrable (fun q : E => P m (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2)) ballMeasure :=
  (pe_integrable (leg m) hp).div_const _

lemma sum_integral (L : List (ℕ × ℤ)) {p : E} (hp : ‖p‖ = 1) (S : Set E) :
    Integrable (fun q : E => (L.map fun t => (t.2 : ℝ) * P t.1 (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2)).sum) ballMeasure ∧
    ∫ q in S, (L.map fun t => (t.2 : ℝ) * P t.1 (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2)).sum ∂ballMeasure =
      (L.map fun t => (t.2 : ℝ) * ∫ q in S, P t.1 (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have i1 := (P_integrable t.1 hp).const_mul (t.2 : ℝ)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨i1.add ih.1, ?_⟩
    rw [integral_add i1.restrict ih.1.restrict, integral_const_mul, ih.2]

lemma K_integrable (c : Kernel) {p : E} (hp : ‖p‖ = 1) : Integrable (fun q : E => c.K (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2)) ballMeasure :=
  (integrable_const _).add (sum_integral c.h hp univ).1

lemma list_scale (L : List (ℕ × ℤ)) (r : ℝ) (f g : ℕ → ℝ) (h : ∀ t ∈ L, f t.1 = r * g t.1) :
    (L.map fun t => (t.2 : ℝ) * f t.1).sum = r * (L.map fun t => (t.2 : ℝ) * g t.1).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun u hu => h u (List.mem_cons_of_mem _ hu), h t List.mem_cons_self]; ring

/-- The kernel over a cap. -/
lemma K_cap {c : Kernel} (hc : c.Good) {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) :
    ∫ q in cap x, c.K (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure =
      4 / 3 * Real.pi * (c.D * (1 - c45) + c45 * c.s (⟪p, x⟫_ℝ ^ 2)) := by
  have x0 : x ≠ 0 := by rintro rfl; simp at hx
  unfold Kernel.K Kernel.s
  rw [integral_add (integrable_const _) (sum_integral c.h hp univ).1.restrict, (sum_integral c.h hp (cap x)).2, setIntegral_const,
    cap_real x0, smul_eq_mul, list_scale c.h (4 / 3 * Real.pi * c45) (fun m => ∫ q in cap x, P m (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure)
      (fun m => J m * P m (⟪p, x⟫_ℝ ^ 2)) fun t ht => by
        obtain ⟨h1, h2⟩ := hc.deg t ht
        beta_reduce
        rw [cap_leg h1 h2 hx hp]; ring]
  ring

/-- The kernel over the sphere. -/
lemma K_all {c : Kernel} (hc : c.Good) {p : E} (hp : ‖p‖ = 1) :
    ∫ q, c.K (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure = 4 / 3 * Real.pi * c.D := by
  have h := (sum_integral c.h hp univ).2
  simp only [setIntegral_univ] at h
  unfold Kernel.K
  rw [integral_add (integrable_const _) (sum_integral c.h hp univ).1, h, integral_const, smul_eq_mul,
    list_scale c.h 0 (fun m => ∫ q, P m (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure) (fun _ => 0) fun t ht => by
        obtain ⟨h1, h2⟩ := hc.deg t ht
        beta_reduce
        rw [all_leg h1 h2 hp]; ring]
  have v : ballMeasure.real univ = 4 / 3 * Real.pi := by
    rw [Measure.real, TenBases.ballMeasure_univ, ENNReal.toReal_ofReal StarBases.ball_pos.le]
  rw [v]; ring

/-- **(2)** for unit vectors. -/
lemma floor_unit {c : Kernel} (hc : c.Good) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) (m : ℕ) (hm : ∀ p, p ≠ 0 → count x p ≤ m)
    {p : E} (hp : ‖p‖ = 1) :
    Fintype.card ι * c.a - c.D * (Fintype.card ι - √2 * (Fintype.card ι - m)) ≤ count x p * (c.a - c.b) := by
  have hπ := StarBases.ball_pos
  have x0 : ∀ i, x i ≠ 0 := fun i h => by have := hx i; rw [h] at this; simp at this
  have hK := K_integrable c hp
  have h1 : ∑ i, ∫ q in cap (x i), c.K (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ∂ballMeasure ≤ ∫ q, c.K (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) * m ∂ballMeasure := by
    simp only [← integral_indicator (StarBases.measurableSet_cap _)]
    rw [← integral_finsetSum _ fun i _ => hK.indicator (StarBases.measurableSet_cap _)]
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => hK.indicator (StarBases.measurableSet_cap _)) (hK.mul_const _) ?_
    have ae : ∀ᵐ q ∂ballMeasure, q ≠ 0 := by
      unfold TenBases.ballMeasure
      exact ae_restrict_of_ae (by rw [ae_iff]; simp)
    refine ae.mono fun q hq => ?_
    have k0 := hc.K0 _ (sq_div_mem hp q).1 (sq_div_mem hp q).2
    have e : ∑ i, (cap (x i)).indicator (fun q => c.K (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2)) q = c.K (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) * count x q := by
      rw [count_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : q ∈ cap (x i)
      · rw [indicator_of_mem h, indicator_of_mem h]; simp
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    beta_reduce
    rw [e]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm q hq) k0
  rw [integral_mul_const, K_all hc hp, Finset.sum_congr rfl fun i _ => K_cap hc (hx i) hp, ← Finset.mul_sum, mul_assoc (4 / 3 * Real.pi)] at h1
  have h2 := le_of_mul_le_mul_left h1 hπ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h2
  -- the terms `s`
  have h3 : (Fintype.card ι : ℝ) * c.a - count x p * (c.a - c.b) ≤ ∑ i, c.s (⟪p, x i⟫_ℝ ^ 2) := by
    rw [count_eq, Finset.sum_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have n := abs_real_inner_le_norm p (x i)
    rw [hp, hx i, mul_one] at n
    have w1 : ⟪p, x i⟫_ℝ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) n
    by_cases h : p ∈ cap (x i)
    · have h' := (StarBases.near_unit (hx i)).1 h
      rw [hp] at h'
      rw [indicator_of_mem h]
      have := hc.sb (⟪p, x i⟫_ℝ ^ 2) (by linarith) w1
      simp only [Pi.one_apply]; linarith
    · have h' := (StarBases.near_unit (hx i)).not.1 h
      rw [hp] at h'
      rw [indicator_of_notMem h]
      have := hc.sa (⟪p, x i⟫_ℝ ^ 2) (sq_nonneg _) (by linarith)
      linarith
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  have hc45 : c45 = √2 / 2 := by unfold StarBases.c45; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp; exact r2.symm
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith [StarBases.c45_gt] : 0 ≤ c45)
  have h5 : c45 * (Fintype.card ι * c.a - count x p * (c.a - c.b)) ≤ c.D * m - Fintype.card ι * (c.D * (1 - c45)) := by linarith
  rw [hc45] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 r0.le
  have e1 : √2 * (√2 / 2 * (Fintype.card ι * c.a - count x p * (c.a - c.b))) = Fintype.card ι * c.a - count x p * (c.a - c.b) := by
    linear_combination (Fintype.card ι * c.a - count x p * (c.a - c.b)) / 2 * r2
  have e2 : √2 * (c.D * m - Fintype.card ι * (c.D * (1 - √2 / 2))) = c.D * (Fintype.card ι - √2 * (Fintype.card ι - m)) := by
    linear_combination (Fintype.card ι * c.D) / 2 * r2
  rw [e1, e2] at h6; linarith

theorem floor : Floor := by
  intro c hc ι _ x hx m hm p hp
  have h := floor_unit hc (fun i => un (x i)) (fun i => norm_un (hx i)) m (fun p hp => by rw [count_un hx]; exact hm p hp) (norm_un hp)
  rw [count_un hx, count_un_left x hp] at h
  rwa [div_le_iff₀ (by linarith [hc.ab])]

/-! ### The two kernels -/

/-- `leg m`, with the binomial coefficients as quotients: fast for the kernel. -/
def legf (m : ℕ) : List ℤ :=
  (List.range (m + 1)).map fun i => (-1) ^ (m - i) *
    (((2 * m).descFactorial (m - i) / (m - i).factorial) * ((2 * m + 2 * i).descFactorial (2 * m) / (2 * m).factorial) : ℕ)

lemma legf_eq (m : ℕ) : legf m = leg m := by
  unfold legf leg; simp only [Nat.choose_eq_descFactorial_div_factorial]

/-- `4⁷ ∑ h P` as a list of whole numbers. -/
def comb (B : ℕ) (f : ℕ × ℤ → ℤ) : List (ℕ × ℤ) → List ℤ
  | [] => []
  | t :: L => add (sm (f t * 4 ^ (B - t.1)) (legf t.1)) (comb B f L)

lemma comb_pe (B : ℕ) (f : ℕ × ℤ → ℤ) (L : List (ℕ × ℤ)) (hL : ∀ t ∈ L, t.1 ≤ B) (w : ℝ) :
    pe (comb B f L) w = 4 ^ B * (L.map fun t => (f t : ℝ) * P t.1 w).sum := by
  induction L with
  | nil => simp [comb]
  | cons t L ih =>
    have ht := hL t List.mem_cons_self
    simp only [comb, legf_eq, add_pe, sm_pe, List.map_cons, List.sum_cons, ih fun u hu => hL u (List.mem_cons_of_mem _ hu)]
    unfold P
    push_cast
    have : (4:ℝ) ^ B = 4 ^ (B - t.1) * 4 ^ t.1 := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp

/-- `2¹⁸ J`. -/
def jn (m : ℕ) : ℤ := [0, 65536, 8192, -14336, -3456, 6880, 2004, -4215].getD m 0

lemma J_eq {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ 7) : J m = jn m / 2 ^ 18 := by
  have e1 : prim (leg 1) = [-2, 2] := by decide +kernel
  have e2 : prim (leg 2) = [6, -20, 14] := by decide +kernel
  have e3 : prim (leg 3) = [-20, 140, -252, 132] := by decide +kernel
  have e4 : prim (leg 4) = [70, -840, 2772, -3432, 1430] := by decide +kernel
  have e5 : prim (leg 5) = [-252, 4620, -24024, 51480, -48620, 16796] := by decide +kernel
  have e6 : prim (leg 6) = [924, -24024, 180180, -583440, 923780, -705432, 208012] := by decide +kernel
  have e7 : prim (leg 7) = [-3432, 120120, -1225224, 5542680, -12932920, 16224936, -10400600, 2674440] := by decide +kernel
  unfold J
  interval_cases m <;> simp only [e1, e2, e3, e4, e5, e6, e7, pe_cons, pe_nil, jn] <;> norm_num

/-- What the kernel checks: whole numbers `D`, `100 a`, `100 b`. -/
def kok (D a b : ℤ) (h : List (ℕ × ℤ)) : Bool :=
  h.all (fun t => decide (1 ≤ t.1) && decide (t.1 ≤ 7)) &&
  pos 24 1 1 (add [D * 4 ^ 7] (comb 7 (fun t => t.2) h)) &&
  pos 24 1 2 (add [-a * 2 ^ 18 * 4 ^ 7] (sm 100 (comb 7 (fun t => t.2 * jn t.1) h))) &&
  pos 24 1 2 (add [-b * 2 ^ 18 * 4 ^ 7] (flip (sm 100 (comb 7 (fun t => t.2 * jn t.1) h))))

lemma good_of_ok {D a b : ℤ} {h : List (ℕ × ℤ)} (hk : kok D a b h = true) (hD : 0 ≤ D) (hab : b < a) :
    (⟨D, a / 100, b / 100, h⟩ : Kernel).Good := by
  simp only [kok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hk
  have hB : ∀ t ∈ h, t.1 ≤ 7 := fun t ht => (h0 t ht).2
  have s : ∀ w, pe (comb 7 (fun t => t.2 * jn t.1) h) w = 4 ^ 7 * 2 ^ 18 * (⟨D, a / 100, b / 100, h⟩ : Kernel).s w := by
    intro w
    rw [comb_pe _ _ _ hB, mul_assoc]; congr 1
    unfold Kernel.s; simp only
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [J_eq (h0 t ht).1 (h0 t ht).2]; push_cast; ring
  refine ⟨h0, (Int.cast_nonneg hD : (0:ℝ) ≤ D), ?_, fun w w0 w1 => ?_, fun w w0 w1 => ?_, fun w w0 w1 => ?_⟩
  · have : (b:ℝ) < a := by exact_mod_cast hab
    simp only; linarith
  · have := pos_pe h1 (by norm_num) (by norm_num) w0 (by push_cast; linarith)
    rw [add_pe, comb_pe _ _ _ hB] at this
    simp only [pe_cons, pe_nil] at this
    push_cast at this
    unfold Kernel.K; simp only; linarith
  · have := pos_pe h2 (by norm_num) (by norm_num) w0 (by push_cast; linarith)
    rw [add_pe, sm_pe, s] at this
    simp only [pe_cons, pe_nil] at this
    push_cast at this
    simp only; linarith
  · have := pos_pe h3 (by norm_num) (by norm_num) (x := 1 - w) (by linarith) (by push_cast; linarith)
    rw [add_pe, flip_pe, sub_sub_cancel, sm_pe, s] at this
    simp only [pe_cons, pe_nil] at this
    push_cast at this
    simp only; linarith

lemma short_ok : kok 106 112 (-1300) [(1, -19), (2, -163), (3, 49), (4, 36)] = true := by decide +kernel
lemma long_ok : kok 629 235 (-1168) [(1, -36), (2, -214), (3, -15), (4, -338), (5, 72), (6, -197), (7, 100)] = true := by decide +kernel

theorem short_good : short.Good := by
  have := good_of_ok short_ok (by norm_num) (by norm_num)
  convert this using 1; unfold short; norm_num

theorem long_good : long.Good := by
  have := good_of_ok long_ok (by norm_num) (by norm_num)
  convert this using 1; unfold long; norm_num

lemma sqrt2_bounds : (1.41421356237 : ℝ) < √2 ∧ √2 < 1.41421356238 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- From (2) to a whole number. -/
lemma floor_nat {c : Kernel} (hc : c.Good) {x : ι → E} (hx : ∀ i, x i ≠ 0) {W m k : ℕ} (hW : Fintype.card ι = W)
    (hm : ∀ p, p ≠ 0 → count x p ≤ m)
    (h : ((k : ℝ) - 1) * (c.a - c.b) < W * c.a - c.D * (W - √2 * (W - m))) : ∀ p, p ≠ 0 → k ≤ count x p := by
  intro p hp
  have h1 := floor c hc x hx m hm p hp
  rw [hW, div_le_iff₀ (by linarith [hc.ab])] at h1
  have h2 := lt_of_mul_lt_mul_right (h.trans_le h1) (by linarith [hc.ab])
  have : (k:ℝ) < count x p + 1 := by linarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast this)

theorem floorValues : FloorValues := by
  intro ι _ x hx
  obtain ⟨r1, r2⟩ := sqrt2_bounds
  refine ⟨fun hW hm => floor_nat long_good hx hW hm ?_, fun hW hm => floor_nat short_good hx hW hm ?_,
    fun hW hm => floor_nat short_good hx hW hm ?_, fun hW hm => floor_nat short_good hx hW hm ?_⟩ <;>
    simp only [short, long] <;> push_cast <;> linarith

end ManyInOneCap
