import AveragedFrames.Energy
import AveragedFrames.Spectral

/-!
# Sections 2 and 4: two good poles at a right angle

`gr f u w`: the group mean of `f(gu) f(gw)`; for the good set it is `C(u · w)` of 085.  `frame_id`: (3).  `pair_ge`: (9).
-/

open MeasureTheory Set Polynomial Filter
open scoped InnerProductSpace Topology
open Classical TriangleRules OneMistake Islands EveryDirection
open FrameCover (U3)
open OverlapIslands (Pr inc ry num same pe)

namespace AveragedFrames

/-- The mean of `f(gu) f(gw)` over the group. -/
noncomputable def gr (f : S2 → ℝ) (u w : S2) : ℝ := ∫ g, f (act g u) * f (act g w) ∂nu

section
variable {f : S2 → ℝ}

lemma gr_parts (hf : BM f) (u w : S2) : Tendsto (fun N => ∑ n ∈ Finset.range N, L n (dot u w) * q n f f) atTop (𝓝 (gr f u w)) := parts hf hf u w

/-- Only the angle matters. -/
lemma gr_congr (hf : BM f) {u w u' w' : S2} (h : dot u w = dot u' w') : gr f u w = gr f u' w' := by
  have a := gr_parts hf u w
  rw [h] at a; exact tendsto_nhds_unique a (gr_parts hf u' w')

lemma act_bm (hf : BM f) (u : S2) : BM fun g : U3 => f (act g u) := hf.comp (act_cont u).measurable

/-- **Three points with equal steps** (section 4), for an indicator. -/
lemma three (hf : BM f) (h01 : ∀ p, f p = 0 ∨ f p = 1) (u v w : S2) (h : dot u v = dot v w) : 2 * gr f u v - gr f u w ≤ ∫ p, f p ∂sg := by
  have a := act_bm hf u
  have b := act_bm hf v
  have c := act_bm hf w
  have e : 2 * gr f u v - gr f u w = ∫ g, (f (act g u) * f (act g v) + f (act g v) * f (act g w) - f (act g u) * f (act g w)) ∂nu := by
    rw [integral_sub (((a.mul b).add (b.mul c)).int _) ((a.mul c).int _), integral_add ((a.mul b).int _) ((b.mul c).int _)]
    have := gr_congr hf h
    unfold gr at this ⊢; linarith
  rw [e, ← int_act hf.meas v]
  refine integral_mono ((((a.mul b).add (b.mul c)).sub (a.mul c)).int _) (b.int _) fun g => ?_
  rcases h01 (act g u) with h1 | h1 <;> rcases h01 (act g v) with h2 | h2 <;> rcases h01 (act g w) with h3 | h3 <;> simp only [h1, h2, h3] <;> norm_num

/-- **(3) of 085**: for three points at right angles, `2 C(0) - a = p₃ - p₁/3`; `p₃`, `p₁` the measures of the frames with three and with exactly one good axis. -/
theorem frame_id (hf : BM f) (h01 : ∀ p, f p = 0 ∨ f p = 1) (u : Fin 3 → S2) (hu : ∀ i j, i ≠ j → dot (u i) (u j) = 0) :
    2 * gr f (u 0) (u 1) - ∫ p, f p ∂sg = nu.real {g | ∀ i, f (act g (u i)) = 1} - nu.real {g | ∑ i, f (act g (u i)) = 1} / 3 := by
  have a := act_bm hf (u 0)
  have b := act_bm hf (u 1)
  have c := act_bm hf (u 2)
  let S : Set U3 := {g | ∀ i, f (act g (u i)) = 1}
  let R : Set U3 := {g | ∑ i, f (act g (u i)) = 1}
  have mS : MeasurableSet S := by
    have : S = ⋂ i, {g | f (act g (u i)) = 1} := by ext g; simp [S]
    rw [this]; exact MeasurableSet.iInter fun i => measurableSet_eq_fun (act_bm hf (u i)).meas measurable_const
  have mR : MeasurableSet R := measurableSet_eq_fun (BM.sum _ fun i _ => act_bm hf (u i)).meas measurable_const
  have bi : ∀ {S : Set U3}, MeasurableSet S → BM (S.indicator (1 : U3 → ℝ)) := fun {S} mS =>
    ⟨measurable_one.indicator mS, 1, fun g => by by_cases h : g ∈ S <;> simp [h]⟩
  have iS : ∫ g, S.indicator (1 : U3 → ℝ) g ∂nu = nu.real S := integral_indicator_one mS
  have iR : ∫ g, R.indicator (1 : U3 → ℝ) g ∂nu = nu.real R := integral_indicator_one mR
  have g1 : gr f (u 0) (u 2) = gr f (u 0) (u 1) := gr_congr hf (by rw [hu 0 2 (by decide), hu 0 1 (by decide)])
  have g2 : gr f (u 1) (u 2) = gr f (u 0) (u 1) := gr_congr hf (by rw [hu 1 2 (by decide), hu 0 1 (by decide)])
  have key : ∫ g, (f (act g (u 0)) * f (act g (u 1)) + f (act g (u 0)) * f (act g (u 2)) + f (act g (u 1)) * f (act g (u 2))) ∂nu =
      ∫ g, (1 / 2 * (f (act g (u 0)) + f (act g (u 1)) + f (act g (u 2))) + (3 / 2 * S.indicator (1 : U3 → ℝ) g - 1 / 2 * R.indicator (1 : U3 → ℝ) g)) ∂nu := by
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    have s : g ∈ S ↔ f (act g (u 0)) = 1 ∧ f (act g (u 1)) = 1 ∧ f (act g (u 2)) = 1 :=
      ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by fin_cases i; exacts [h.1, h.2.1, h.2.2]⟩
    have r : g ∈ R ↔ f (act g (u 0)) + f (act g (u 1)) + f (act g (u 2)) = 1 := by
      change ∑ i, f (act g (u i)) = 1 ↔ _; rw [Fin.sum_univ_three]
    beta_reduce
    simp only [indicator, s, r]
    rcases h01 (act g (u 0)) with h1 | h1 <;> rcases h01 (act g (u 1)) with h2 | h2 <;> rcases h01 (act g (u 2)) with h3 | h3 <;>
      simp only [h1, h2, h3] <;> norm_num
  rw [integral_add (((a.mul b).add (a.mul c)).int _) ((b.mul c).int _), integral_add ((a.mul b).int _) ((a.mul c).int _),
    integral_add ((((a.add b).add c).smul _).int _) ((((bi mS).smul _).sub ((bi mR).smul _)).int _), integral_sub (((bi mS).smul _).int _) (((bi mR).smul _).int _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add ((a.add b).int _) (c.int _),
    integral_add (a.int _) (b.int _), iS, iR, int_act hf.meas, int_act hf.meas, int_act hf.meas] at key
  unfold gr at g1 g2 ⊢
  rw [g1, g2] at key
  change _ = nu.real S - nu.real R / 3
  linarith

/-- So `p₃ ≥ 2 C(0) - a`. -/
lemma frame_ge (hf : BM f) (h01 : ∀ p, f p = 0 ∨ f p = 1) (u : Fin 3 → S2) (hu : ∀ i j, i ≠ j → dot (u i) (u j) = 0) :
    2 * gr f (u 0) (u 1) - ∫ p, f p ∂sg ≤ nu.real {g | ∀ i, f (act g (u i)) = 1} := by
  rw [frame_id hf h01 u hu]
  have : 0 ≤ nu.real {g | ∑ i, f (act g (u i)) = 1} := measureReal_nonneg
  linarith

end

/-- Three points at right angles. -/
lemma exists_frame : ∃ u : Fin 3 → S2, ∀ i j, dot (u i) (u j) = if i = j then 1 else 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  exact ⟨fun i => ⟨b i, by simp [b]⟩, fun i j => orthonormal_iff_ite.1 b.orthonormal i j⟩

/-- Three points on a circle with equal steps. -/
lemma exists_three {s : ℝ} (h : s ^ 2 ≤ 1) : ∃ u v w : S2, dot u v = s ∧ dot v w = s ∧ dot u w = 2 * s ^ 2 - 1 := by
  obtain ⟨e, he⟩ := exists_frame
  let r := √(1 - s ^ 2)
  have r2 : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
  have e00 : ⟪(e 0 : E), (e 0 : E)⟫_ℝ = 1 := he 0 0
  have e11 : ⟪(e 1 : E), (e 1 : E)⟫_ℝ = 1 := he 1 1
  have e01 : ⟪(e 0 : E), (e 1 : E)⟫_ℝ = 0 := he 0 1
  have e10 : ⟪(e 1 : E), (e 0 : E)⟫_ℝ = 0 := he 1 0
  have ip : ∀ a b c d : ℝ, ⟪a • (e 0 : E) + b • (e 1 : E), c • (e 0 : E) + d • (e 1 : E)⟫_ℝ = a * c + b * d := fun a b c d => by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e00, e11, e01, e10]; ring
  have mem : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → a • (e 0 : E) + b • (e 1 : E) ∈ Metric.sphere (0 : E) 1 := fun a b h => by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, ip]; linarith
  refine ⟨⟨_, mem s (-r) (by rw [neg_sq, r2]; ring)⟩, ⟨_, mem 1 0 (by ring)⟩, ⟨_, mem s r (by rw [r2]; ring)⟩, ?_, ?_, ?_⟩ <;> unfold dot <;> simp only [ip]
  · ring
  · ring
  · linear_combination -r2

/-! ### (7), (8) and (9) -/

/-- One bend. -/
lemma bend {f : S2 → ℝ} (hf : BM f) (h01 : ∀ p, f p = 0 ∨ f p = 1) (hff : ∫ p, f p * f p ∂sg = ∫ p, f p ∂sg) {s : ℝ} (h : s ^ 2 ≤ 1) :
    ∃ l ≤ 0, Tendsto (fun N => ∑ n ∈ Finset.range N, (2 * L n s - L n (2 * s ^ 2 - 1) - 1) * q n f f) atTop (𝓝 l) := by
  obtain ⟨u, v, w, h1, h2, h3⟩ := exists_three h
  have t := three hf h01 u v w (h1.trans h2.symm)
  refine ⟨2 * gr f u v - gr f u w - ∫ p, f p ∂sg, by linarith, ?_⟩
  have a := gr_parts hf u v
  have b := gr_parts hf u w
  have c := parts_one hf hf
  rw [h1] at a
  rw [h3] at b
  rw [hff] at c
  refine (((a.const_mul 2).sub b).sub c).congr fun N => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by unfold q; ring

/-- **(7)**: the partial sums of `F_n v_n` have a limit, at most `C(0)`. -/
lemma pair_limit {f : S2 → ℝ} (hf : BM f) (h01 : ∀ p, f p = 0 ∨ f p = 1) (hff : ∫ p, f p * f p ∂sg = ∫ p, f p ∂sg) {u w : S2} (h : dot u w = 0) :
    ∃ l ≤ gr f u w, Tendsto (fun N => ∑ n ∈ Finset.range N, Fw n * q n f f) atTop (𝓝 l) := by
  have c := gr_parts hf u w
  rw [h] at c
  have k : ∀ z : ℤ × ℤ, z ∈ bends → ((z.1 : ℝ) / 10 ^ 11) ^ 2 ≤ 1 ∧ (0 : ℝ) ≤ z.2 / 10 ^ 11 := by
    intro z hz
    have : ∀ z ∈ bends, z.1 ^ 2 ≤ (10 ^ 11) ^ 2 ∧ 0 ≤ z.2 := by decide
    obtain ⟨h1, h2⟩ := this z hz
    refine ⟨?_, div_nonneg (by exact_mod_cast h2) (by positivity)⟩
    rw [div_pow, div_le_one (by positivity)]; exact_mod_cast h1
  have main : ∀ l : List (ℤ × ℤ), (∀ z ∈ l, z ∈ bends) → ∃ r ≤ gr f u w, Tendsto (fun N => ∑ n ∈ Finset.range N,
      (L n 0 + (l.map fun z => (z.2 : ℝ) / 10 ^ 11 * (2 * L n (z.1 / 10 ^ 11) - L n (tw z.1 / 10 ^ 22) - 1)).sum) * q n f f) atTop (𝓝 r) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨_, le_rfl, by simpa using c⟩
    | cons z l ih =>
      intro hl
      obtain ⟨r, hr, tr⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
      obtain ⟨k1, k2⟩ := k z (hl z List.mem_cons_self)
      obtain ⟨b, hb, tb⟩ := bend hf h01 hff k1
      refine ⟨r + z.2 / 10 ^ 11 * b, by have := mul_nonpos_of_nonneg_of_nonpos k2 hb; linarith, ?_⟩
      refine (tr.add (tb.const_mul _)).congr fun N => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have : (tw z.1 : ℝ) / 10 ^ 22 = 2 * ((z.1 : ℝ) / 10 ^ 11) ^ 2 - 1 := by unfold tw; push_cast; ring
      simp only [List.map_cons, List.sum_cons, this]; ring
  exact main bends fun _ h => h

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

lemma Af_01 (p : S2) : Af x T p = 0 ∨ Af x T p = 1 := by unfold Af; split_ifs <;> simp

/-- The share of the poles that miss exactly one base. -/
noncomputable def sa (x : V → E) (T : Finset (Finset V)) : ℝ := ∫ p, Af x T p ∂sg
/-- The mean of `Y = 2 - M`. -/
noncomputable def sy (x : V → E) (T : Finset (Finset V)) : ℝ := ∫ p, Yf x T p ∂sg

/-- The correction at degree `2m`. -/
noncomputable def corr (x : V → E) (T : Finset (Finset V)) (m : ℕ) : ℝ :=
  -hr m * q (2 * m) (Xf x T) (Xf x T) + (Ur m - ur) * q (2 * m) (Af x T) (Yf x T) + (Rr m - rr) * q (2 * m) (Yf x T) (Yf x T)

lemma Fw_zero : Fw 0 = 1 := by simp [Fw, bends]; norm_num

section
variable (hU : NoCap x T)
include hU

/-- **(9)**, before the grouping of the finite sum. -/
theorem pair_ge {u w : S2} (h : dot u w = 0) :
    sa x T ^ 2 + ZT / 10 ^ 11 * (sa x T - sa x T ^ 2) + ur * (sa x T - sa x T * sy x T) + rr * (∫ p, Yf x T p * Yf x T p ∂sg - sy x T ^ 2) + (I1.map (corr x T)).sum
      ≤ gr (Af x T) u w := by
  have bA := Af_bm hU
  have bY := Yf_bm hU
  have ev := even_of (x := x) (T := T) (even_M hU)
  have AA : ∫ p, Af x T p * Af x T p ∂sg = sa x T := integral_congr_ae (Eventually.of_forall fun p => (pointwise hU p).2.2.1)
  have AY : ∫ p, Af x T p * Yf x T p ∂sg = sa x T := integral_congr_ae (Eventually.of_forall fun p => (pointwise hU p).2.1)
  obtain ⟨l, hl, tl⟩ := pair_limit bA Af_01 AA h
  refine le_trans ?_ hl
  let t : ℝ := ZT / 10 ^ 11
  let k0 := sa x T ^ 2 - t * sa x T ^ 2 - ur * (sa x T * sy x T) - rr * sy x T ^ 2
  let G : ℕ → ℝ := fun n => t * q n (Af x T) (Af x T) + ur * q n (Af x T) (Yf x T) + rr * q n (Yf x T) (Yf x T) + if n = 0 then k0 else 0
  let D : ℕ → ℝ := fun n => if n % 2 = 0 ∧ 2 ≤ n then corr x T (n / 2) else 0
  have tG : Tendsto (fun N => ∑ n ∈ Finset.range N, G n) atTop (𝓝 (t * sa x T + ur * sa x T + rr * (∫ p, Yf x T p * Yf x T p ∂sg) + k0)) := by
    have a := parts_one bA bA
    have b := parts_one bA bY
    have c := parts_one bY bY
    rw [AA] at a
    rw [AY] at b
    have k : Tendsto (fun N => ∑ n ∈ Finset.range N, if n = 0 then k0 else 0) atTop (𝓝 k0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hN)]
    refine ((((a.const_mul t).add (b.const_mul ur)).add (c.const_mul rr)).add k).congr fun N => ?_
    simp only [G, Finset.sum_add_distrib, Finset.mul_sum]; rfl
  have le : ∀ n, G n + D n ≤ Fw n * q n (Af x T) (Af x T) := by
    intro n
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨m, rfl⟩ := he.two_dvd
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [G, D, mul_zero, q_zero, Fw_zero, ite_true]
        rw [ite_eq_right (by omega)]
        simp only [k0, sa, sy]; exact le_of_eq (by ring)
      · have key := F_ge hm (q_self_nonneg (2 * m) bA) (q_self_nonneg (2 * m) bY) (q_cs (2 * m) bA bY)
        have e : q (2 * m) (Xf x T) (Xf x T) = q (2 * m) (Af x T) (Af x T) - 2 * q (2 * m) (Af x T) (Yf x T) + q (2 * m) (Yf x T) (Yf x T) :=
          q_sub_self (2 * m) bA bY
        simp only [G, D]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), show 2 * m / 2 = m by omega]
        unfold corr; rw [e]
        refine le_trans (le_of_eq ?_) key
        simp only [t]; unfold hr Ur Rr; ring
    · have z : ∀ h, q n (Af x T) h = 0 := fun h => by
        unfold q; simp only [pr_odd ho bA fun p => (ev p).2, zero_mul, integral_zero]
      have z' : ∀ h, q n (Yf x T) h = 0 := fun h => by
        unfold q; simp only [pr_odd ho bY fun p => (ev p).1, zero_mul, integral_zero]
      have : n % 2 = 1 := Nat.odd_iff.1 ho
      simp only [G, D, z, z']
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have fin : ∀ N ≥ 41, ∑ n ∈ Finset.range N, D n = (I1.map (corr x T)).sum := by
    intro N hN
    rw [← Finset.sum_subset (Finset.range_mono hN)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, D, I1]
      norm_num [List.range_succ]
      ring
    · intro n _ h2
      have h2 : 41 ≤ n := by simpa using h2
      simp only [D]
      split_ifs with h
      · have e : row (n / 2) = (0, Zu, Zr) := by
          unfold row; rw [List.getD_eq_default]; simp only [rows, List.length_cons, List.length_nil]; omega
        unfold corr hr Ur Rr ur rr; rw [e]; simp
      · rfl
  have tGD := tG.add_const (I1.map (corr x T)).sum
  refine le_trans (le_of_eq ?_) (le_of_tendsto_of_tendsto tGD tl ?_)
  · simp only [k0, t]; ring
  · filter_upwards [eventually_ge_atTop 41] with N hN
    rw [← fin N hN, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => le n

omit hU in
lemma L_even_zero (m : ℕ) : L (2 * m + 2) 0 = -((2 * m + 1) / (2 * m + 2)) * L (2 * m) 0 := by
  have h := L_rec (2 * m) 0
  have p : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  refine mul_left_cancel₀ p ?_
  push_cast at h; rw [h]; field_simp; ring

omit hU in
lemma L_even_zero_ge {m : ℕ} (hm : 2 ≤ m) : -(5 / 16) ≤ L (2 * m) 0 := by
  have l2 : L 2 0 = -(1 / 2) := by rw [L_two]; norm_num
  have l4 : L 4 0 = 3 / 8 := by have := L_even_zero 1; norm_num at this; rw [this, l2]; norm_num
  have l6 : L 6 0 = -(5 / 16) := by have := L_even_zero 2; norm_num at this; rw [this, l4]; norm_num
  rcases Nat.eq_or_lt_of_le hm with rfl | hm
  · norm_num [l4]
  · have : ∀ k, |L (2 * (k + 3)) 0| ≤ 5 / 16 := by
      intro k
      induction k with
      | zero => norm_num [l6, abs_of_nonneg]
      | succ k ih =>
        rw [show 2 * (k + 1 + 3) = 2 * (k + 3) + 2 by ring, L_even_zero, abs_mul]
        refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) ih
        rw [abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact (abs_le.1 (this k)).1

/-- **(6)**: the pair estimate with the part of degree two only. -/
theorem pair_ge_two {u w : S2} (h : dot u w = 0) :
    sa x T ^ 2 - 5 / 16 * (sa x T - sa x T ^ 2) - 15 / 16 * (∫ p, Xf x T p ∂sg) ^ 2 ≤ gr (Af x T) u w := by
  have bA := Af_bm hU
  have bX := Xf_bm hU
  have ev := even_of (x := x) (T := T) (even_M hU)
  have AA : ∫ p, Af x T p * Af x T p ∂sg = sa x T := integral_congr_ae (Eventually.of_forall fun p => (pointwise hU p).2.2.1)
  let v2 := q 2 (Af x T) (Af x T)
  have hv : v2 ≤ 5 * (∫ p, Xf x T p ∂sg) ^ 2 := by
    have e : q 2 (Xf x T) (Xf x T) = v2 := by
      have : q 2 (Xf x T) (Xf x T) = q 2 (Af x T) (Af x T) - 2 * q 2 (Af x T) (Yf x T) + q 2 (Yf x T) (Yf x T) := q_sub_self 2 bA (Yf_bm hU)
      rw [this, q_comm 2 bA (Yf_bm hU), q_Y2 hU bA, q_Y2 hU (Yf_bm hU)]; ring
    have e3 : 5 * (∫ p, Xf x T p ∂sg) ^ 2 = ∫ p, Xf x T p * (5 * ∫ r, Xf x T r ∂sg) ∂sg := by rw [integral_mul_const]; ring
    rw [← e, q_kernel, e3]
    have bk : BM fun z : S2 × S2 => (2 * ((2 : ℕ) : ℝ) + 1) * P 2 z.1 z.2 * Xf x T z.2 := ((BM.of_cont (P_cont 2)).smul _).mul (bX.comp measurable_snd)
    refine integral_mono ((bX.mul (bk.integral sg)).int _) ((bX.mul (BM.const _)).int _) fun p => ?_
    beta_reduce
    have x0 := (pointwise hU p).1
    refine mul_le_mul_of_nonneg_left ?_ x0
    rw [← integral_const_mul]
    refine integral_mono ((((BM.of_cont (P_cont_right 2 p)).smul _).mul bX).int _) ((bX.smul 5).int _) fun r => ?_
    beta_reduce
    refine mul_le_mul_of_nonneg_right ?_ (pointwise hU r).1
    have a := dot_mem p r
    unfold P; rw [L_two]; push_cast; nlinarith [a.1, a.2]
  have tl := gr_parts bA u w
  rw [h] at tl
  have tv := parts_one bA bA
  rw [AA] at tv
  have k : ∀ (j : ℕ) (c : ℝ), Tendsto (fun N => ∑ n ∈ Finset.range N, if n = j then c else 0) atTop (𝓝 c) := fun j c => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with N hN
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]
  have tG := ((tv.const_mul (-(5 / 16))).add (k 0 (21 / 16 * sa x T ^ 2))).add (k 2 (-(3 / 16) * v2))
  refine le_trans ?_ (le_of_tendsto_of_tendsto' tG tl fun N => ?_)
  · linarith
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    change -(5 / 16) * q n (Af x T) (Af x T) + _ + _ ≤ _
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨m, rfl⟩ := he.two_dvd
      rcases Nat.lt_or_ge m 2 with hm | hm
      · interval_cases m
        · norm_num [q_zero]; unfold sa; exact le_of_eq (by ring)
        · norm_num [L_two]; simp only [v2]; exact le_of_eq (by ring)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (L_even_zero_ge hm) (q_self_nonneg _ bA)
    · have z : q n (Af x T) (Af x T) = 0 := by
        unfold q; simp only [pr_odd ho bA fun p => (ev p).2, zero_mul, integral_zero]
      rw [z, ite_eq_right (by rintro rfl; simp at ho), ite_eq_right (by rintro rfl; exact absurd ho (by decide))]; simp

end

end AveragedFrames
