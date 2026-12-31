import AveragedFrames.Pair

/-!
# Section 5: the three polynomial tests, integrated

`excess_pairs`: `∑ h_l e_l ≤ χ x²`.  `excess_base`: (10).  `two_rays`: (11).
-/

open MeasureTheory Set Polynomial Filter
open scoped InnerProductSpace Topology
open Classical TriangleRules OneMistake Islands EveryDirection
open OverlapIslands (Pr inc ry num same pe)

namespace AveragedFrames

/-- A list of integrals. -/
lemma list_int {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (l : List ℕ) (F : ℕ → α → ℝ) (hF : ∀ m, BM (F m)) :
    BM (fun p => (l.map fun m => F m p).sum) ∧ (l.map fun m => ∫ p, F m p ∂μ).sum = ∫ p, (l.map fun m => F m p).sum ∂μ := by
  induction l with
  | nil => simpa using BM.const (α := α) 0
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ⟨(hF m).add ih.1, by rw [ih.2, integral_add ((hF m).int _) (ih.1.int _)]⟩

lemma list_mul (l : List ℕ) (F : ℕ → ℝ) (c : ℝ) : c * (l.map F).sum = (l.map fun m => c * F m).sum := (sum_mul_list l _ F c fun _ _ => rfl).symm

lemma list_sum {ι : Type*} (l : List ℕ) (s : Finset ι) (F : ℕ → ι → ℝ) : (l.map fun m => ∑ i ∈ s, F m i).sum = ∑ i ∈ s, (l.map fun m => F m i).sum := by
  induction l with
  | nil => simp
  | cons m l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The mean of `(M - 2)₊`. -/
noncomputable def sx (x : V → E) (T : Finset (Finset V)) : ℝ := ∫ p, Xf x T p ∂sg

section
variable (hU : NoCap x T)
include hU

/-- **Two excess poles.** -/
theorem excess_pairs : (I1.map fun m => hr m * q (2 * m) (Xf x T) (Xf x T)).sum ≤ ZCHI / 10 ^ 11 * sx x T ^ 2 := by
  have bX := Xf_bm hU
  let c : ℕ → ℝ := fun m => hr m * (4 * m + 1)
  have bk : ∀ m, BM fun z : S2 × S2 => c m * P (2 * m) z.1 z.2 * Xf x T z.2 := fun m => ((BM.of_cont (P_cont _)).smul _).mul (bX.comp measurable_snd)
  have e1 : ∀ m, hr m * q (2 * m) (Xf x T) (Xf x T) = ∫ p, Xf x T p * ∫ r, c m * P (2 * m) p r * Xf x T r ∂sg ∂sg := fun m => by
    rw [q_kernel, ← integral_const_mul]; congr 1; funext p
    rw [mul_left_comm, ← integral_const_mul]; congr 2; funext r; simp only [c]; push_cast; ring
  simp only [e1]
  rw [(list_int sg I1 _ fun m => bX.mul ((bk m).integral sg)).2]
  have e2 : ∀ p, (I1.map fun m => Xf x T p * ∫ r, c m * P (2 * m) p r * Xf x T r ∂sg).sum = Xf x T p * ∫ r, Wf (dot p r) * Xf x T r ∂sg := fun p => by
    rw [← list_mul, (list_int sg I1 _ fun m => ((BM.of_cont (P_cont_right _ p)).smul (c m)).mul bX).2]
    congr 2; funext r; unfold Wf; rw [mul_comm, list_mul]; congr 2; funext m; simp only [c]; unfold P; ring
  simp only [e2]
  have cW : Continuous Wf := by
    unfold Wf
    have : ∀ l : List ℕ, Continuous fun s => (l.map fun m => hr m * (4 * m + 1) * L (2 * m) s).sum := fun l => by
      induction l with
      | nil => simpa using continuous_const
      | cons m l ih => simp only [List.map_cons, List.sum_cons]; exact (continuous_const.mul (L_cont _)).add ih
    exact this I1
  have bW : BM fun z : S2 × S2 => Wf (dot z.1 z.2) * Xf x T z.2 := (BM.of_cont (cW.comp dot_cont)).mul (bX.comp measurable_snd)
  have e3 : ZCHI / 10 ^ 11 * sx x T ^ 2 = ∫ p, Xf x T p * (ZCHI / 10 ^ 11 * sx x T) ∂sg := by rw [integral_mul_const]; unfold sx; ring
  rw [e3]
  refine integral_mono ((bX.mul (bW.integral sg)).int _) ((bX.mul (BM.const _)).int _) fun p => ?_
  refine mul_le_mul_of_nonneg_left ?_ (pointwise hU p).1
  unfold sx; rw [← integral_const_mul]
  exact integral_mono (((BM.of_cont (cW.comp (dot_cont_right p))).mul bX).int _) ((bX.smul _).int _) fun r =>
    mul_le_mul_of_nonneg_right (Wf_le (abs_dot p r)) (pointwise hU r).1

/-- **A pole and all bases**, pointwise. -/
lemma bases_ge (p : S2) : ZF1 / 10 ^ 11 * Mf x T p + ZF0 / 10 ^ 11 * (T.card - Mf x T p) ≤ ∑ i ∈ inc T, Lf (dot (yv hU i) p) := by
  have one : ∀ A ∈ T, (if ∀ v ∈ A, v ∉ cap x (p : E) then (t1 : ℝ) else t0) * 32 ^ 20 ≤ ∑ v ∈ A, pe LL (⟪(p : E), StarBases.un (x v)⟫_ℝ ^ 2) := by
    intro A hA
    have s := IslandAreas.base_sum hU hA p.norm
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 (hU.triples A hA).card_eq
    rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton] at s ⊢
    have near : ∀ v, v ∈ cap x (p : E) ↔ 1 / 2 < ⟪(p : E), StarBases.un (x v)⟫_ℝ ^ 2 := fun v => by
      have h : v ∈ cap x (p : E) ↔ (p : E) ∈ StarBases.cap (x v) := Iff.rfl
      rw [h, ← StarBases.cap_un (hU.ne_zero v)]
      have := StarBases.near_unit (p := (p : E)) (StarBases.norm_un (hU.ne_zero v))
      rw [p.norm] at this
      exact this.trans (by norm_num)
    split_ifs with h
    · have k : ∀ v ∈ ({a, b, c} : Finset V), ⟪(p : E), StarBases.un (x v)⟫_ℝ ^ 2 ≤ 1 / 2 := fun v hv => not_lt.1 fun h' => h v hv ((near v).2 h')
      have := miss_ge (z₀ := ⟪(p : E), StarBases.un (x a)⟫_ℝ ^ 2) (by rw [add_assoc]; exact s) (k a (by simp)) (k b (by simp)) (k c (by simp))
      linarith
    · push Not at h
      obtain ⟨v, hv, hn⟩ := h
      have hn := ((near v).1 hn).le
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · have := hit_ge (z₁ := ⟪(p : E), StarBases.un (x b)⟫_ℝ ^ 2) (z₂ := ⟪(p : E), StarBases.un (x c)⟫_ℝ ^ 2) (by linarith) hn (sq_nonneg _) (sq_nonneg _); linarith
      · have := hit_ge (z₁ := ⟪(p : E), StarBases.un (x a)⟫_ℝ ^ 2) (z₂ := ⟪(p : E), StarBases.un (x c)⟫_ℝ ^ 2) (by linarith) hn (sq_nonneg _) (sq_nonneg _); linarith
      · have := hit_ge (z₁ := ⟪(p : E), StarBases.un (x a)⟫_ℝ ^ 2) (z₂ := ⟪(p : E), StarBases.un (x b)⟫_ℝ ^ 2) (by linarith) hn (sq_nonneg _) (sq_nonneg _); linarith
  have all := Finset.sum_le_sum one
  have e : ∑ A ∈ T, ∑ v ∈ A, pe LL (⟪(p : E), StarBases.un (x v)⟫_ℝ ^ 2) = ∑ i ∈ inc T, pe LL (dot (yv hU i) p ^ 2) := by
    unfold inc; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun v _ => ?_
    rw [dot_comm]; rfl
  have c : ∑ A ∈ T, (if ∀ v ∈ A, v ∉ cap x (p : E) then (t1 : ℝ) else t0) * 32 ^ 20 = (t1 * Mf x T p + t0 * (T.card - Mf x T p)) * 32 ^ 20 := by
    rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h := Finset.card_filter_add_card_filter_not (s := T) (fun A => ∀ v ∈ A, v ∉ cap x (p : E))
    have h : (((T.filter fun A => ¬∀ v ∈ A, v ∉ cap x (p : E)).card : ℕ) : ℝ) = T.card - (T.filter fun A => ∀ v ∈ A, v ∉ cap x (p : E)).card := by
      rw [← h]; push_cast; ring
    rw [h]; unfold Mf num failing; ring
  rw [e, c] at all
  have k := mul_le_mul_of_nonneg_left all cc_pos.le
  have LLs : ∑ i ∈ inc T, cc * pe LL (dot (yv hU i) p ^ 2) = ∑ i ∈ inc T, 32 ^ 20 * 10 ^ 11 * Lf (dot (yv hU i) p) := Finset.sum_congr rfl fun i _ => LL_eq _
  rw [Finset.mul_sum, LLs, ← Finset.mul_sum] at k
  have tt : (ZF1 : ℝ) ≤ cc * t1 ∧ (ZF0 : ℝ) ≤ cc * t0 := by
    have c0 := cc_pos
    have c2 := cc_sq
    constructor
    · have : cc * 3384344945 ≤ 2393093261 := le_of_sq_le_sq (by rw [mul_pow, c2]; norm_num) (by norm_num)
      have e1 : (ZF1 : ℝ) = -2393093261 := by unfold ZF1 ZF0 ZJ Zr; norm_num
      have e2 : (t1 : ℝ) = -3384344945 := by unfold t1; norm_num
      rw [e1, e2]; linarith
    · have : cc * 6954144212 ≤ 4917322530 := le_of_sq_le_sq (by rw [mul_pow, c2]; norm_num) (by norm_num)
      have e1 : (ZF0 : ℝ) = -4917322530 := by unfold ZF0; norm_num
      have e2 : (t0 : ℝ) = -6954144212 := by unfold t0; norm_num
      rw [e1, e2]; linarith
  have m0 : 0 ≤ Mf x T p := zero_le_one.trans (Mf_ge hU p)
  have m1 : 0 ≤ T.card - Mf x T p := by rw [← caps_sum hU p]; exact Finset.sum_nonneg fun i _ => by unfold cp; split_ifs <;> norm_num
  have a1 := mul_le_mul_of_nonneg_right tt.1 m0
  have a2 := mul_le_mul_of_nonneg_right tt.2 m1
  have : (0 : ℝ) ≤ 32 ^ 20 * (10 ^ 11 * ∑ i ∈ inc T, Lf (dot (yv hU i) p) - (ZF1 * Mf x T p + ZF0 * (T.card - Mf x T p))) := by nlinarith
  have := (mul_nonneg_iff_of_pos_left (by positivity)).1 this
  have e4 : ZF1 / 10 ^ 11 * Mf x T p + ZF0 / 10 ^ 11 * (T.card - Mf x T p) = (ZF1 * Mf x T p + ZF0 * (T.card - Mf x T p)) / 10 ^ 11 := by ring
  rw [e4, div_le_iff₀ (by positivity)]; linarith

/-- **(10)**: an excess pole and a base. -/
theorem excess_base : (ZF1 - ZF0) / 10 ^ 11 * ∫ p, Mf x T p * Xf x T p ∂sg + ZF0 / 10 ^ 11 * T.card * sx x T ≤
    (I2.map fun m => (Ur m - ur) * (q (2 * m) (Af x T) (Yf x T) - q (2 * m) (Yf x T) (Yf x T))).sum := by
  have bA := Af_bm hU
  have bX := Xf_bm hU
  have bY := Yf_bm hU
  have bM := Mf_bm hU
  let F : ℕ → S2 → ℝ := fun m p => (Ur m - ur) * (Xf x T p * (kap m * ∑ i ∈ inc T, P (2 * m) (yv hU i) p))
  have bF : ∀ m, BM (F m) := fun m => (bX.mul ((BM.sum _ fun i _ => BM.of_cont (P_cont_right _ _)).smul _)).smul _
  have e : (I2.map fun m => (Ur m - ur) * (q (2 * m) (Af x T) (Yf x T) - q (2 * m) (Yf x T) (Yf x T))).sum = (I2.map fun m => ∫ p, F m p ∂sg).sum := by
    congr 1
    refine List.map_congr_left fun m hm => ?_
    have hm : 1 ≤ m := by have := I2_mem.1 hm; omega
    rw [q_comm _ bA bY, ← q_sub_right _ bY bA bY, integral_const_mul, ← q_Y hU hm bX]; rfl
  rw [e, (list_int sg I2 F bF).2, ← integral_const_mul]
  unfold sx; rw [← integral_const_mul, ← integral_add (((bM.mul bX).smul _).int _) ((bX.smul _).int _)]
  refine integral_mono ((((bM.mul bX).smul _).add (bX.smul _)).int _) ((list_int sg I2 F bF).1.int _) fun p => ?_
  have h := mul_le_mul_of_nonneg_left (bases_ge hU p) (pointwise hU p).1
  have r : (I2.map fun m => F m p).sum = Xf x T p * ∑ i ∈ inc T, Lf (dot (yv hU i) p) := by
    unfold Lf; rw [← list_sum, list_mul]; congr 1
    refine List.map_congr_left fun m _ => ?_
    simp only [F]; unfold P; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  beta_reduce
  rw [r]; refine le_trans (le_of_eq ?_) h; ring

/-- The sum of the shares near two rays. -/
noncomputable def HH (_ : NoCap x T) : ℝ := ∑ i ∈ inc T, ∑ j ∈ inc T, StarBases.sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j))

/-- The value on the diagonal. -/
noncomputable def a1 : ℝ := ZJ / 10 ^ 11 * (1 - cc) + Kf 1 - ZA2 / 10 ^ 11

/-- **(11)**: two rays. -/
theorem two_rays : (((3 * T.card : ℕ) : ℝ) ^ 2 - (same T).card) * (ZA0 / 10 ^ 11) + (same T).card * a1 ≤
    ZJ / 10 ^ 11 * HH hU + (I2.map fun m => (Ur m + Rr m - ur - rr) * q (2 * m) (Yf x T) (Yf x T)).sum := by
  have J0 : (0 : ℝ) < ZJ := by unfold ZJ; norm_num
  have S0 := SK_pos
  have g : ∀ i j, ZA0 / 10 ^ 11 + (if i.2 = j.2 then a1 - ZA0 / 10 ^ 11 else 0) ≤
      ZJ / 10 ^ 11 * StarBases.sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j)) + Kf (dot (yv hU i) (yv hU j)) - ZA2 / 10 ^ 11 * P 2 (yv hU i) (yv hU j) := by
    intro i j
    by_cases h : i.2 = j.2
    · have e : ry x i = ry x j := by unfold ry; rw [h]
      have e' : yv hU i = yv hU j := Subtype.ext e
      have n0 : ry x j ≠ 0 := by intro h; have := IslandAreas.ry_norm hU j; rw [h] at this; simp at this
      rw [ite_eq_left h, e, e', inter_self, StarBases.sh_cap n0, dot_self, P_self]
      refine le_of_eq ?_
      unfold a1; rw [show StarBases.c45 = cc from rfl]; ring
    · rw [ite_eq_right h, add_zero]
      have N0 : (0 : ℤ) < ZJ * SK := by exact_mod_cast mul_pos J0 S0
      have k := OverlapIslands.caps_ge (Q := QL) (N := ZJ * SK) N0 chk_x chk_y (IslandAreas.ry_norm hU i) (IslandAreas.ry_norm hU j)
      have k : pe QL (dot (yv hU i) (yv hU j) ^ 2) / ((ZJ * SK : ℤ) : ℝ) ≤ StarBases.sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j)) := k
      rw [QL_eq] at k
      push_cast at k
      rw [div_le_iff₀ (by positivity)] at k
      unfold P
      set H := StarBases.sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j))
      set s := dot (yv hU i) (yv hU j)
      have k : (SK : ℝ) * (10 ^ 11 * (ZA0 / 10 ^ 11 + ZA2 / 10 ^ 11 * L 2 s - Kf s)) ≤ SK * (ZJ * H) := by push_cast; linarith
      have k := le_of_mul_le_mul_left k S0
      have : 10 ^ 11 * (ZA0 / 10 ^ 11 + ZA2 / 10 ^ 11 * L 2 s - Kf s) ≤ 10 ^ 11 * (ZJ / 10 ^ 11 * H) := by
        refine k.trans (le_of_eq ?_); field_simp
      have := le_of_mul_le_mul_left this (by positivity)
      linarith
  have s := Finset.sum_le_sum fun i (_ : i ∈ inc T) => Finset.sum_le_sum fun j (_ : j ∈ inc T) => g i j
  have e1 : ∑ i ∈ inc T, ∑ j ∈ inc T, (if i.2 = j.2 then a1 - ZA0 / 10 ^ 11 else 0) = (same T).card * (a1 - ZA0 / 10 ^ 11) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  have e2 : ∑ i ∈ inc T, ∑ j ∈ inc T, P 2 (yv hU i) (yv hU j) = 0 := by rw [Finset.sum_comm]; simp only [sum_P2 hU, Finset.sum_const_zero]
  have e3 : ∑ i ∈ inc T, ∑ j ∈ inc T, Kf (dot (yv hU i) (yv hU j)) = (I2.map fun m => (Ur m + Rr m - ur - rr) * q (2 * m) (Yf x T) (Yf x T)).sum := by
    unfold Kf
    simp only [← list_sum]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    have hm : 1 ≤ m := by have := I2_mem.1 hm; omega
    rw [q_YY hU hm]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold P; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e3, ← Finset.mul_sum, e2, Finset.sum_const, nsmul_eq_mul, IslandAreas.inc_card hU] at s
  change _ ≤ ZJ / 10 ^ 11 * HH hU + _ - _ at s
  linarith

/-- The mean and the mean square of `Y`. -/
lemma sy_eq : sy x T = 2 - T.card + 3 * T.card * (1 - cc) := by
  have e : Yf x T = fun p => (2 - T.card : ℝ) + ∑ i ∈ inc T, cp (yv hU i) p := by funext p; rw [caps_sum hU]; unfold Yf; ring
  unfold sy; rw [e, integral_add ((BM.const _).int _) ((BM.sum _ fun i _ => cp_bm _).int _), integral_finsetSum _ fun i _ => (cp_bm _).int _]
  simp only [cp_mean, Finset.sum_const, IslandAreas.inc_card hU, nsmul_eq_mul]; simp

lemma YY_eq : ∫ p, Yf x T p * Yf x T p ∂sg = (2 - T.card) ^ 2 + 2 * (2 - T.card) * (3 * T.card * (1 - cc)) + HH hU := by
  have b2 : ∀ i j, BM fun p => cp (yv hU i) p * cp (yv hU j) p := fun i j => (cp_bm _).mul (cp_bm _)
  have e : ∀ p, Yf x T p * Yf x T p = (2 - T.card : ℝ) ^ 2 + 2 * (2 - T.card) * ∑ i ∈ inc T, cp (yv hU i) p + ∑ i ∈ inc T, ∑ j ∈ inc T, cp (yv hU i) p * cp (yv hU j) p := fun p => by
    rw [← Finset.sum_mul_sum, caps_sum hU]; unfold Yf; ring
  simp only [e]
  have bs := BM.sum (inc T) fun i _ => cp_bm (yv hU i)
  have bd : ∀ i, BM fun p => ∑ j ∈ inc T, cp (yv hU i) p * cp (yv hU j) p := fun i => BM.sum _ fun j _ => b2 i j
  rw [integral_add (((BM.const _).add (bs.smul _)).int _) ((BM.sum _ fun i _ => bd i).int _), integral_add ((BM.const _).int _) ((bs.smul _).int _), integral_const_mul,
    integral_finsetSum _ fun i _ => (cp_bm _).int _, integral_finsetSum _ fun i _ => (bd i).int _]
  have : ∀ i, ∫ p, ∑ j ∈ inc T, cp (yv hU i) p * cp (yv hU j) p ∂sg = ∑ j ∈ inc T, StarBases.sh (StarBases.cap (ry x i) ∩ StarBases.cap (ry x j)) := fun i => by
    rw [integral_finsetSum _ fun j _ => (b2 i j).int _]; exact Finset.sum_congr rfl fun j _ => cp_cp _ _
  simp only [this, cp_mean, Finset.sum_const, IslandAreas.inc_card hU, nsmul_eq_mul]
  unfold HH; simp

/-- `∫ M X`. -/
lemma MX_eq : ∫ p, Mf x T p * Xf x T p ∂sg = sx x T + ∫ p, Yf x T p * Yf x T p ∂sg - sy x T := by
  have bX := Xf_bm hU
  have bY := Yf_bm hU
  have e : ∀ p, Mf x T p * Xf x T p = Xf x T p + Yf x T p * Yf x T p - Yf x T p := fun p => by rw [(pointwise hU p).2.2.2]; unfold Yf; ring
  simp only [e]
  rw [integral_sub ((bX.add (bY.mul bY)).int _) (bY.int _), integral_add (bX.int _) ((bY.mul bY).int _)]; rfl

/-- **(2) of 085**: `∫ M X = V - d (1 - d) + x` with `d = ∫ (M - 1)` and `V` the variance of `M`. -/
theorem MX_var {d W : ℝ} (hd : d = ∫ p, (Mf x T p - 1) ∂sg) (hW : W = ∫ p, Mf x T p ^ 2 ∂sg - (∫ p, Mf x T p ∂sg) ^ 2) :
    ∫ p, Mf x T p * Xf x T p ∂sg = W - d * (1 - d) + sx x T := by
  have bX := Xf_bm hU
  have bM := Mf_bm hU
  have b2 : BM fun p => Mf x T p ^ 2 := by simpa [pow_two] using bM.mul bM
  have e : ∀ p, Mf x T p * Xf x T p = Xf x T p + Mf x T p ^ 2 - 3 * Mf x T p + 2 := fun p => (pointwise hU p).2.2.2
  rw [integral_sub (bM.int _) ((BM.const _).int _)] at hd
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hd
  simp only [e]
  rw [integral_add (((bX.add b2).sub (bM.smul 3)).int _) ((BM.const _).int _), integral_sub ((bX.add b2).int _) ((bM.smul 3).int _), integral_add (bX.int _) (b2.int _),
    integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [hW, hd]; unfold sx; ring

lemma sx_eq : sx x T = sa x T - sy x T := by
  unfold sx sa sy; rw [← integral_sub ((Af_bm hU).int _) ((Yf_bm hU).int _)]; rfl

end

end AveragedFrames
