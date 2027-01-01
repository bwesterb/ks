import BridgeIntegral.Push

/-!
# The chance of a bridge is at most the integral of 062g section 4
-/

open MeasureTheory Set TriangleRules FrameCover GapIntegrals
open IndependentHoles (Same BridgeChance)
open scoped InnerProductSpace ENNReal
namespace BridgeIntegral

/-! ### Measurability and bounds -/

section meas
variable {α : Type*} [MeasurableSpace α] {t : ℝ} {p q u v : α → ℝ}

theorem meas_R (hp : Measurable p) (hq : Measurable q) : Measurable fun a => R (p a) (q a) := by unfold R; fun_prop
theorem meas_lo (hp : Measurable p) (hq : Measurable q) (hu : Measurable u) (hv : Measurable v) : Measurable fun a => lo (p a) (q a) (u a) (v a) := by
  have := meas_R hp hq; unfold lo; fun_prop
theorem meas_up (hp : Measurable p) (hq : Measurable q) (hu : Measurable u) (hv : Measurable v) : Measurable fun a => up (p a) (q a) (u a) (v a) := by
  have := meas_R hp hq; unfold up; fun_prop
theorem meas_cnt (hp : Measurable p) (hq : Measurable q) (hu : Measurable u) (hv : Measurable v) : Measurable fun a => cnt t (p a) (q a) (u a) (v a) := by
  have l := meas_lo hp hq hu hv
  have h := meas_up hp hq hu hv
  unfold cnt
  exact (Measurable.ite ((measurableSet_lt l measurable_const).inter (measurableSet_lt measurable_const h)) measurable_const measurable_const).add
    (Measurable.ite ((measurableSet_lt (measurable_const.div h) measurable_const).inter (measurableSet_lt measurable_const (measurable_const.div l)))
      measurable_const measurable_const)
theorem meas_Dom (hp : Measurable p) (hq : Measurable q) (hu : Measurable u) : MeasurableSet {a | Dom (p a) (q a) (u a)} := by
  have c : ∀ r : ℝ, Measurable fun _ : α => r := fun _ => measurable_const
  exact ((measurableSet_lt (c 0) hp).inter (measurableSet_lt hp (c _))).inter (((measurableSet_lt (c 0) hu).inter (measurableSet_lt hu (c _))).inter
    ((measurableSet_lt ((c 1).sub (hp.mul hu)) hq).inter (measurableSet_lt hq (c 1))))
end meas

theorem cnt_bounds (t p q u v : ℝ) : 0 ≤ cnt t p q u v ∧ cnt t p q u v ≤ 2 := by
  rw [← side_sum]
  have a := side_nonneg true t p q u v; have b := side_nonneg false t p q u v
  have c := side_le true t p q u v; have d := side_le false t p q u v
  constructor <;> linarith

theorem R_sq (p q : ℝ) : R p q ^ 2 = 1 + p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
theorem R_pos (p q : ℝ) : 0 < R p q := Real.sqrt_pos.2 (by positivity)

open Classical in
/-- The four orientations at a given `(p, q)` and slope `u`. -/
noncomputable def Ph (t s p q u : ℝ) : ℝ≥0∞ :=
  if Dom p q u then ENNReal.ofReal (cnt t p q u ((1 - p * u) / q) * cnt s u ((1 - p * u) / q) p q) else 0

theorem meas_Ph {α : Type*} [MeasurableSpace α] {t s : ℝ} {p q u : α → ℝ} (hp : Measurable p) (hq : Measurable q) (hu : Measurable u) :
    Measurable fun a => Ph t s (p a) (q a) (u a) := by
  have hv : Measurable fun a => (1 - p a * u a) / q a := (measurable_const.sub (hp.mul hu)).div hq
  unfold Ph
  exact Measurable.ite (meas_Dom hp hq hu) ((meas_cnt hp hq hu hv).mul (meas_cnt hu hv hp hq)).ennreal_ofReal measurable_const

/-! ### One position of the third axis -/

/-- The mean over the spin; the entries of `c` are the absolute coordinates with index 2, 0, 1. -/
noncomputable def FF (t s : ℝ) (c : Fin 3 → ℝ) : ℝ≥0∞ :=
  if c 2 = 0 then ∞ else ∫⁻ u, ENNReal.ofReal (Dn (c 1) (c 2) (c 0) u) * Ph t s (c 1 / c 0) (c 2 / c 0) u

theorem meas_FF (t s : ℝ) : Measurable (FF t s) := by
  have c : ∀ i, Measurable fun z : (Fin 3 → ℝ) × ℝ => z.1 i := fun i => (measurable_pi_apply i).comp measurable_fst
  have c' := fun i => measurable_pi_apply (X := fun _ : Fin 3 => ℝ) i
  have u : Measurable fun z : (Fin 3 → ℝ) × ℝ => z.2 := measurable_snd
  unfold FF
  refine Measurable.ite (measurableSet_eq_fun (c' 2) measurable_const) measurable_const (Measurable.lintegral_prod_right' (f := fun z : (Fin 3 → ℝ) × ℝ =>
    ENNReal.ofReal (Dn (z.1 1) (z.1 2) (z.1 0) z.2) * Ph t s (z.1 1 / z.1 0) (z.1 2 / z.1 0) z.2) ?_)
  refine Measurable.mul (Measurable.ennreal_ofReal ?_) (meas_Ph ((c 1).div (c 0)) ((c 2).div (c 0)) u)
  have c1 : Measurable fun z : (Fin 3 → ℝ) × ℝ => z.1 1 := c 1
  have c2 : Measurable fun z : (Fin 3 → ℝ) × ℝ => z.1 2 := c 2
  have c0 : Measurable fun z : (Fin 3 → ℝ) × ℝ => z.1 0 := c 0
  unfold Dn; fun_prop

theorem unit_co {y : E} (h : ‖y‖ = 1) : co y 0 ^ 2 + co y 1 ^ 2 + co y 2 ^ 2 = 1 := by
  have := inner_sum ax_on y y
  rw [real_inner_self_eq_norm_sq, h] at this; unfold co; linarith

/-- The third row of an orthonormal frame is the vector product of the other two, up to sign. -/
theorem cross {e : Fin 3 → E} (he : Orthonormal ℝ e) : ∃ c : ℝ, c ^ 2 = 1 ∧
    co (e 1) 0 = c * (co (e 2) 1 * co (e 0) 2 - co (e 2) 2 * co (e 0) 1) ∧
    co (e 1) 1 = c * (co (e 2) 2 * co (e 0) 0 - co (e 2) 0 * co (e 0) 2) ∧
    co (e 1) 2 = c * (co (e 2) 0 * co (e 0) 1 - co (e 2) 1 * co (e 0) 0) := by
  have d : ∀ i j, co (e i) 0 * co (e j) 0 + co (e i) 1 * co (e j) 1 + co (e i) 2 * co (e j) 2 = ⟪e i, e j⟫_ℝ := fun i j => (inner_sum ax_on (e i) (e j)).symm
  have x := unit_co (he.1 2)
  have y := unit_co (he.1 0)
  have n := unit_co (he.1 1)
  have xy := d 2 0; rw [he.2 (by decide)] at xy
  have xn := d 2 1; rw [he.2 (by decide)] at xn
  have yn := d 0 1; rw [he.2 (by decide)] at yn
  generalize co (e 2) = x' at *
  generalize co (e 0) = y' at *
  generalize co (e 1) = n' at *
  let c0 := x' 1 * y' 2 - x' 2 * y' 1
  let c1 := x' 2 * y' 0 - x' 0 * y' 2
  let c2 := x' 0 * y' 1 - x' 1 * y' 0
  have cc : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 = 1 := by
    simp only [c0, c1, c2]
    linear_combination (y' 0 ^ 2 + y' 1 ^ 2 + y' 2 ^ 2) * x + y - (x' 0 * y' 0 + x' 1 * y' 1 + x' 2 * y' 2) * xy
  -- `c × n = 0`, as `n` is at a right angle to `x` and `y`
  have z0 : c1 * n' 2 = c2 * n' 1 := by simp only [c1, c2]; linear_combination y' 0 * xn - x' 0 * yn
  have z1 : c2 * n' 0 = c0 * n' 2 := by simp only [c0, c2]; linear_combination y' 1 * xn - x' 1 * yn
  have z2 : c0 * n' 1 = c1 * n' 0 := by simp only [c0, c1]; linear_combination y' 2 * xn - x' 2 * yn
  have k0 : n' 0 = (c0 * n' 0 + c1 * n' 1 + c2 * n' 2) * c0 := by linear_combination -n' 0 * cc - c1 * z2 + c2 * z1
  have k1 : n' 1 = (c0 * n' 0 + c1 * n' 1 + c2 * n' 2) * c1 := by linear_combination -n' 1 * cc + c0 * z2 - c2 * z0
  have k2 : n' 2 = (c0 * n' 0 + c1 * n' 1 + c2 * n' 2) * c2 := by linear_combination -n' 2 * cc - c0 * z1 + c1 * z0
  refine ⟨c0 * n' 0 + c1 * n' 1 + c2 * n' 2, ?_, k0, k1, k2⟩
  generalize hk : c0 * n' 0 + c1 * n' 1 + c2 * n' 2 = k at *
  rw [k0, k1, k2] at n
  linear_combination n - k ^ 2 * cc

open Classical in
/-- **All four orientations, third axis fixed.** -/
theorem spin_sum {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    ∑ σ : Bool, ∑ ω : Bool, volume ({θ | tu θ e ∈ Om (sg σ * t) (sg ω * s)} ∩ Ioc 0 Real.pi) ≤
      FF t s ![|co (e 2) 2|, |co (e 2) 0|, |co (e 2) 1|] := by
  have v : FF t s ![|co (e 2) 2|, |co (e 2) 0|, |co (e 2) 1|] = if |co (e 2) 1| = 0 then ∞ else
      ∫⁻ u, ENNReal.ofReal (Dn |co (e 2) 0| |co (e 2) 1| |co (e 2) 2| u) * Ph t s (|co (e 2) 0| / |co (e 2) 2|) (|co (e 2) 1| / |co (e 2) 2|) u := rfl
  rw [v]
  by_cases h1 : co (e 2) 1 = 0
  · rw [h1, abs_zero, ite_eq_left rfl]; exact le_top
  rw [ite_eq_right (by rwa [abs_eq_zero])]
  obtain ⟨ς, eς, hς⟩ := ex_sign (co (e 2) 0 * co (e 2) 2)
  rw [← slope he eς hς h1 fun u => Ph t s (|co (e 2) 0| / |co (e 2) 2|) (|co (e 2) 1| / |co (e 2) 2|) u]
  have mO : ∀ σ ω, MeasurableSet {θ | tu θ e ∈ Om (sg σ * t) (sg ω * s)} := fun σ ω =>
    (meas_tu.comp (measurable_id.prodMk measurable_const)) (meas_Om _ _)
  have e1 : ∀ σ ω, volume ({θ | tu θ e ∈ Om (sg σ * t) (sg ω * s)} ∩ Ioc 0 Real.pi) =
      ∫⁻ θ in Ioc 0 Real.pi, {θ | tu θ e ∈ Om (sg σ * t) (sg ω * s)}.indicator 1 θ := fun σ ω => by
    rw [lintegral_indicator_one (mO σ ω), Measure.restrict_apply (mO σ ω)]
  have mi : ∀ σ ω, Measurable fun θ => {θ | tu θ e ∈ Om (sg σ * t) (sg ω * s)}.indicator (1 : ℝ → ℝ≥0∞) θ := fun σ ω => measurable_one.indicator (mO σ ω)
  have e2 : ∑ σ : Bool, ∑ ω : Bool, volume ({θ | tu θ e ∈ Om (sg σ * t) (sg ω * s)} ∩ Ioc 0 Real.pi) =
      ∫⁻ θ in Ioc 0 Real.pi, ∑ σ : Bool, ∑ ω : Bool, {θ | tu θ e ∈ Om (sg σ * t) (sg ω * s)}.indicator 1 θ := by
    rw [lintegral_finsetSum _ fun σ _ => Finset.measurable_sum _ fun ω _ => mi σ ω]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [lintegral_finsetSum _ fun ω _ => mi σ ω]
    exact Finset.sum_congr rfl fun ω _ => e1 σ ω
  rw [e2]
  refine lintegral_mono fun θ => ?_
  have on := tu_on θ he
  obtain ⟨c, ec, n0, n1, n2⟩ := cross on
  have xy : co (e 2) 0 * co (tu θ e 0) 0 + co (e 2) 1 * co (tu θ e 0) 1 + co (e 2) 2 * co (tu θ e 0) 2 = 0 := by
    have := inner_sum ax_on (tu θ e 2) (tu θ e 0)
    rw [on.2 (by decide)] at this; exact this.symm
  have L := local_count (x := co (e 2)) (y := co (tu θ e 0)) (n := co (tu θ e 1)) ht hs (unit_co (he.1 2)) (unit_co (on.1 0)) xy ec n0 n1 n2 eς hς
  have l1 : ∑ σ : Bool, ∑ ω : Bool, {θ | tu θ e ∈ Om (sg σ * t) (sg ω * s)}.indicator (1 : ℝ → ℝ≥0∞) θ =
      ENNReal.ofReal (∑ σ : Bool, ∑ ω : Bool, (if Ev (co (e 2)) (co (tu θ e 0)) (co (tu θ e 1)) (sg σ * t) (sg ω * s) then (1 : ℝ) else 0)) := by
    have nn : ∀ σ ω, (0 : ℝ) ≤ if Ev (co (e 2)) (co (tu θ e 0)) (co (tu θ e 1)) (sg σ * t) (sg ω * s) then (1 : ℝ) else 0 := fun σ ω => by
      split_ifs <;> norm_num
    rw [ENNReal.ofReal_sum_of_nonneg fun σ _ => Finset.sum_nonneg fun ω _ => nn σ ω]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun ω _ => nn σ ω]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : Ev (co (e 2)) (co (tu θ e 0)) (co (tu θ e 1)) (sg σ * t) (sg ω * s)
    · rw [ite_eq_left h, indicator_of_mem (show θ ∈ {θ | tu θ e ∈ Om (sg σ * t) (sg ω * s)} from h)]; simp
    · rw [ite_eq_right h, indicator_of_notMem (show θ ∉ {θ | tu θ e ∈ Om (sg σ * t) (sg ω * s)} from h)]; simp
  rw [l1]
  refine (ENNReal.ofReal_le_ofReal L).trans (le_of_eq ?_)
  unfold Ph
  split_ifs
  · rfl
  · simp

/-! ### The integral -/

open Classical in
/-- The weight `1 / (q R² W²)` with the counts, in `p`, `q`, `u`. -/
noncomputable def W3 (t s p q u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (q * R p q ^ 2 * R u ((1 - p * u) / q) ^ 2)) * Ph t s p q u

theorem meas_W3 {α : Type*} [MeasurableSpace α] {t s : ℝ} {p q u : α → ℝ} (hp : Measurable p) (hq : Measurable q) (hu : Measurable u) :
    Measurable fun a => W3 t s (p a) (q a) (u a) := by
  have hv : Measurable fun a => (1 - p a * u a) / q a := (measurable_const.sub (hp.mul hu)).div hq
  have r1 := meas_R hp hq
  have r2 := meas_R hu hv
  unfold W3
  exact (Measurable.ennreal_ofReal (by fun_prop)).mul (meas_Ph hp hq hu)

theorem dens {p q u : ℝ} (q0 : 0 < q) : 1 / R p q ^ 3 * Dn (p / R p q) (q / R p q) (1 / R p q) u = 1 / (q * R p q ^ 2 * R u ((1 - p * u) / q) ^ 2) := by
  have r0 := R_pos p q
  have r2 := R_sq p q
  have w2 : q ^ 2 * R u ((1 - p * u) / q) ^ 2 = q ^ 2 * (1 + u ^ 2) + (1 - p * u) ^ 2 := by rw [R_sq]; field_simp
  have w0 : 0 < R u ((1 - p * u) / q) ^ 2 := pow_pos (R_pos _ _) 2
  generalize R u ((1 - p * u) / q) ^ 2 = w at *
  generalize R p q = r at *
  have h : 1 - (1 / r) ^ 2 = (p ^ 2 + q ^ 2) / r ^ 2 := by rw [div_pow, one_pow, eq_div_iff (by positivity)]; field_simp; linarith
  have pq : 0 < p ^ 2 + q ^ 2 := by positivity
  unfold Dn
  rw [h]
  have den : (q / r) ^ 2 + ((p ^ 2 + q ^ 2) / r ^ 2 * u - p / r * (1 / r)) ^ 2 = (p ^ 2 + q ^ 2) * (q ^ 2 * w) / r ^ 4 := by
    rw [w2]; field_simp
    rw [r2]; ring
  rw [den]
  field_simp

/-- The mean of `FF` over the third axis. -/
theorem mean_FF (t s : ℝ) : ∫⁻ p, FF t s (ab ax p) ∂bm =
    ENNReal.ofReal (2 / Real.pi) * ∫⁻ p in Ioi (0 : ℝ), ∫⁻ q in Ioi (0 : ℝ), ∫⁻ u, W3 t s p q u := by
  rw [sphere (meas_FF t s)]
  congr 1
  let K : ℝ → ℝ → ℝ≥0∞ := fun p q => ∫⁻ u, ENNReal.ofReal (Dn (p / R p q) (q / R p q) (1 / R p q) u) * Ph t s p q u
  have mK : Measurable fun z : ℝ × ℝ => K z.1 z.2 := by
    refine Measurable.lintegral_prod_right' (f := fun z : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (Dn (z.1.1 / R z.1.1 z.1.2) (z.1.2 / R z.1.1 z.1.2) (1 / R z.1.1 z.1.2) z.2) * Ph t s z.1.1 z.1.2 z.2) ?_
    have p : Measurable fun z : (ℝ × ℝ) × ℝ => z.1.1 := by fun_prop
    have q : Measurable fun z : (ℝ × ℝ) × ℝ => z.1.2 := by fun_prop
    have r := meas_R p q
    exact (Measurable.ennreal_ofReal (by unfold Dn; fun_prop)).mul (meas_Ph p q (by fun_prop))
  have e1 : ∫⁻ t' in Ioo (0 : ℝ) 1, ∫⁻ φ in Ioo 0 (Real.pi / 2), FF t s ![t', ha t' φ, hb t' φ] =
      ∫⁻ t' in Ioo (0 : ℝ) 1, ∫⁻ φ in Ioo 0 (Real.pi / 2), K (ha t' φ / t') (hb t' φ / t') := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t' ht => setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have r := root_pos ht
    have s0 := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have b0 : hb t' φ ≠ 0 := (mul_pos r s0).ne'
    have v : FF t s ![t', ha t' φ, hb t' φ] = if hb t' φ = 0 then ∞ else
      ∫⁻ u, ENNReal.ofReal (Dn (ha t' φ) (hb t' φ) t' u) * Ph t s (ha t' φ / t') (hb t' φ / t') u := rfl
    have t0 := ht.1
    have RR : R (ha t' φ / t') (hb t' φ / t') = 1 / t' := by
      have q := Real.sq_sqrt (show 0 ≤ 1 - t' ^ 2 by nlinarith [ht.2])
      have : 1 + (ha t' φ / t') ^ 2 + (hb t' φ / t') ^ 2 = (1 / t') ^ 2 := by
        unfold ha hb; rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, q]; field_simp
        linear_combination (1 - t' ^ 2) * Real.cos_sq_add_sin_sq φ
      unfold R; rw [this, Real.sqrt_sq (by positivity)]
    try dsimp only
    rw [v, ite_eq_right b0]
    simp only [K]
    rw [RR, show ha t' φ / t' / (1 / t') = ha t' φ by field_simp, show hb t' φ / t' / (1 / t') = hb t' φ by field_simp, one_div_one_div]
  rw [e1, plane mK]
  refine setLIntegral_congr_fun measurableSet_Ioi fun p _ => setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
  simp only [K]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  have := R_pos p q
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), dens hq]; rfl

/-- The function under the integral of the statement. -/
noncomputable def i0 (t s : ℝ) (z : ℝ × ℝ × ℝ) : ℝ := z.1 * z.2.1 / (qq z * R z.1 (qq z) ^ 2 * R z.2.1 (vv z) ^ 2) *
      (cnt t z.1 (qq z) z.2.1 (vv z) * cnt s z.2.1 (vv z) z.1 (qq z) / 4)

def box : Set (ℝ × ℝ × ℝ) := Ioo (0 : ℝ) (1 / 2) ×ˢ (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1)

theorem i0_bounds {t s : ℝ} {z : ℝ × ℝ × ℝ} (hz : z ∈ box) : 0 ≤ i0 t s z ∧ i0 t s z ≤ 1 := by
  obtain ⟨⟨p0, p1⟩, ⟨u0, u1⟩, w0, w1⟩ := hz
  have q1 : 3 / 4 ≤ qq z := by
    unfold qq
    have : z.1 * z.2.1 ≤ 1 / 4 := by nlinarith
    have : z.2.2 * (z.1 * z.2.1) ≤ 1 * (1 / 4) := mul_le_mul w1.le this (by positivity) (by norm_num)
    linarith
  have r1 : 1 ≤ R z.1 (qq z) ^ 2 := by rw [R_sq]; nlinarith [sq_nonneg z.1, sq_nonneg (qq z)]
  have r2 : 1 ≤ R z.2.1 (vv z) ^ 2 := by rw [R_sq]; nlinarith [sq_nonneg z.2.1, sq_nonneg (vv z)]
  have c := cnt_bounds t z.1 (qq z) z.2.1 (vv z)
  have d := cnt_bounds s z.2.1 (vv z) z.1 (qq z)
  have cd : cnt t z.1 (qq z) z.2.1 (vv z) * cnt s z.2.1 (vv z) z.1 (qq z) ≤ 2 * 2 := mul_le_mul c.2 d.2 d.1 (by norm_num)
  have cd0 := mul_nonneg c.1 d.1
  have D : 3 / 4 ≤ qq z * R z.1 (qq z) ^ 2 * R z.2.1 (vv z) ^ 2 := by
    have a1 : 3 / 4 * 1 ≤ qq z * R z.1 (qq z) ^ 2 := mul_le_mul q1 r1 (by norm_num) (by linarith)
    have a2 := mul_le_mul a1 r2 (by norm_num) (by linarith)
    linarith
  have f0 : 0 ≤ z.1 * z.2.1 / (qq z * R z.1 (qq z) ^ 2 * R z.2.1 (vv z) ^ 2) := div_nonneg (by positivity) (by linarith)
  have f1 : z.1 * z.2.1 / (qq z * R z.1 (qq z) ^ 2 * R z.2.1 (vv z) ^ 2) ≤ 1 := (div_le_one (by linarith)).2 (by nlinarith)
  unfold i0
  exact ⟨mul_nonneg f0 (by linarith), (mul_le_mul f1 (show _ ≤ (1 : ℝ) by linarith) (by linarith) (by norm_num)).trans (by norm_num)⟩

theorem meas_i0 (t s : ℝ) : Measurable (i0 t s) := by
  have p : Measurable fun z : ℝ × ℝ × ℝ => z.1 := by fun_prop
  have u : Measurable fun z : ℝ × ℝ × ℝ => z.2.1 := by fun_prop
  have q : Measurable qq := by unfold qq; fun_prop
  have v : Measurable vv := by unfold vv; fun_prop
  have r1 := meas_R p q
  have r2 := meas_R u v
  have c1 := meas_cnt (t := t) p q u v
  have c2 := meas_cnt (t := s) u v p q
  unfold i0; fun_prop

theorem box_meas : MeasurableSet box := measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

theorem to_real3 (t s : ℝ) : ∫⁻ p in Ioo (0 : ℝ) (1 / 2), ∫⁻ u in Ioo (0 : ℝ) (1 / 2), ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (i0 t s (p, u, w)) =
    ENNReal.ofReal (∫ z in box, i0 t s z) := by
  have fv : volume box ≠ ∞ := by
    unfold box; rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]; simp [ENNReal.mul_eq_top]
  have fin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ × ℝ)).restrict box) := ⟨by rw [Measure.restrict_apply_univ]; exact fv.lt_top⟩
  have m := meas_i0 t s
  have int : Integrable (i0 t s) (volume.restrict box) := by
    refine Integrable.of_bound m.aestronglyMeasurable 1 ((ae_restrict_mem box_meas).mono fun z hz => ?_)
    have := i0_bounds (t := t) (s := s) hz
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  rw [ofReal_integral_eq_lintegral_ofReal int ((ae_restrict_mem box_meas).mono fun z hz => (i0_bounds hz).1)]
  unfold box
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ m.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (lintegral_prod _ (m.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm

/-- Substitution `q = 1 - w m`. -/
theorem w_sub (f : ℝ → ℝ≥0∞) {m : ℝ} (hm : 0 < m) : ∫⁻ q in Ioo (1 - m) 1, f q = ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal m * f (1 - w * m) := by
  have im : (fun w : ℝ => 1 - w * m) '' Ioo 0 1 = Ioo (1 - m) 1 := by
    ext q; constructor
    · rintro ⟨w, hw, rfl⟩; constructor <;> nlinarith [hw.1, hw.2]
    · intro hq
      exact ⟨(1 - q) / m, ⟨div_pos (by linarith [hq.2]) hm, (div_lt_one hm).2 (by linarith [hq.1])⟩, by simp only []; field_simp; ring⟩
  have d : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun w : ℝ => 1 - w * m) (-(1 * m)) (Ioo 0 1) w := fun w _ =>
    (((hasDerivAt_id w).mul_const m).const_sub 1).hasDerivWithinAt
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo d fun a _ b _ h => by
    have : a * m = b * m := by have : 1 - a * m = 1 - b * m := h; linarith
    exact mul_right_cancel₀ hm.ne' this]
  rw [one_mul, abs_neg, abs_of_pos hm]

theorem enlarge {s r : Set ℝ} (h : s ⊆ r) (ms : MeasurableSet s) (f : ℝ → ℝ≥0∞) : ∫⁻ x in s, f x = ∫⁻ x in r, s.indicator f x := by
  rw [setLIntegral_indicator ms, inter_eq_left.2 h]

/-- The integral in `p`, `q`, `u` is four times the one of the text. -/
theorem to_text (t s : ℝ) : ∫⁻ p in Ioi (0 : ℝ), ∫⁻ q in Ioi (0 : ℝ), ∫⁻ u, W3 t s p q u = ENNReal.ofReal 4 * ENNReal.ofReal (∫ z in box, i0 t s z) := by
  have zero : ∀ p q u, ¬Dom p q u → W3 t s p q u = 0 := fun p q u h => by unfold W3 Ph; rw [ite_eq_right h, mul_zero]
  rw [← to_real3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have sub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioi 0 := fun _ h => h.1
  rw [enlarge sub measurableSet_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
  have hp : 0 < p := hp
  by_cases p1 : p < 1 / 2
  swap
  · rw [indicator_of_notMem fun h => p1 h.2]
    rw [lintegral_congr fun q => lintegral_congr fun u => zero p q u fun h => p1 h.1.2]; simp
  rw [indicator_of_mem (show p ∈ Ioo (0 : ℝ) (1 / 2) from ⟨hp, p1⟩), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have mW : Measurable fun z : ℝ × ℝ => W3 t s p z.1 z.2 := meas_W3 measurable_const measurable_fst measurable_snd
  rw [lintegral_lintegral_swap mW.aemeasurable, ← setLIntegral_univ, enlarge (subset_univ (Ioo (0 : ℝ) (1 / 2))) measurableSet_Ioo]
  refine setLIntegral_congr_fun MeasurableSet.univ fun u _ => ?_
  by_cases hu : u ∈ Ioo (0 : ℝ) (1 / 2)
  swap
  · rw [indicator_of_notMem hu]
    try dsimp only
    rw [lintegral_congr fun q => zero p q u fun h => hu h.2.1]; simp
  rw [indicator_of_mem hu]
  have m0 : 0 < p * u := mul_pos hp hu.1
  have m1 : p * u < 1 := by nlinarith [hu.2]
  have s2 : Ioo (1 - p * u) 1 ⊆ Ioi 0 := fun q h => by have := h.1; change 0 < q; linarith
  have cut : ∫⁻ q in Ioi (0 : ℝ), W3 t s p q u = ∫⁻ q in Ioo (1 - p * u) 1, W3 t s p q u := by
    rw [enlarge s2 measurableSet_Ioo]
    refine setLIntegral_congr_fun measurableSet_Ioi fun q _ => ?_
    by_cases h : q ∈ Ioo (1 - p * u) 1
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; exact zero p q u fun k => h k.2.2
  try dsimp only
  rw [cut, w_sub _ m0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
  have hz : (p, u, w) ∈ box := ⟨⟨hp, p1⟩, hu, hw⟩
  have qe : 1 - w * (p * u) = qq (p, u, w) := by simp only [qq]; ring
  have D : Dom p (qq (p, u, w)) u := ⟨⟨hp, p1⟩, hu, by rw [← qe]; nlinarith [hw.2], by rw [← qe]; nlinarith [mul_pos hw.1 m0]⟩
  have q0 : 0 < qq (p, u, w) := by have := D.2.2.1; linarith
  have r1 := R_pos p (qq (p, u, w))
  have r2 := R_pos u (vv (p, u, w))
  try dsimp only
  rw [qe]
  unfold W3 Ph
  rw [ite_eq_left D]
  change ENNReal.ofReal (p * u) * (ENNReal.ofReal (1 / (qq (p, u, w) * R p (qq (p, u, w)) ^ 2 * R u (vv (p, u, w)) ^ 2)) *
    ENNReal.ofReal (cnt t p (qq (p, u, w)) u (vv (p, u, w)) * cnt s u (vv (p, u, w)) p (qq (p, u, w)))) = _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp only [i0]; field_simp

/-- **062g section 4**: the chance of a bridge is at most the integral, for some tangents `t`, `s` that depend on the rays. -/
theorem bridge_bound {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) {x y f g h j : E} (x0 : x ≠ 0) (y0 : y ≠ 0) (f0 : f ≠ 0) (g0 : g ≠ 0) (h0 : h ≠ 0)
    (j0 : j ≠ 0) (xy : ⟪x, y⟫_ℝ = 0) (fg : ⟪f, g⟫_ℝ = 0) (hj : ⟪h, j⟫_ℝ = 0) (xf : ⟪x, f⟫_ℝ = 0) (xg : ⟪x, g⟫_ℝ = 0) (yh : ⟪y, h⟫_ℝ = 0)
    (yj : ⟪y, j⟫_ℝ = 0) : ∃ t s : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ (0 ≤ s ∧ s ≤ 1) ∧
      μ.real {e | Same e x y ∧ Same e f g ∧ Same e h j} ≤ 12 / Real.pi ^ 2 * ∫ z in box, i0 t s z := by
  have := hμ.prob
  have T := Real.pi_pos
  obtain ⟨t, s, ht, hs, h1⟩ := reduce hμ x0 y0 f0 g0 h0 j0 xy fg hj xf xg yh yj
  refine ⟨t, s, ht, hs, ?_⟩
  have on : Orthonormal ℝ ![ax 2, ax 0, ax 1] := triple (ax_on.1 _) (ax_on.1 _) (ax_on.1 _) (ax_on.2 (by decide)) (ax_on.2 (by decide)) (ax_on.2 (by decide))
  set S := ∑ σ : Bool, ∑ ω : Bool, nu {g | mv g ax ∈ Om (sg σ * t) (sg ω * s)}
  set I := ∫ z in box, i0 t s z
  have I0 : 0 ≤ I := setIntegral_nonneg box_meas fun z hz => (i0_bounds hz).1
  have h2 : ENNReal.ofReal Real.pi * S ≤ ENNReal.ofReal (2 / Real.pi * (4 * I)) := by
    have mm : ∀ σ ω, Measurable fun g => volume ({θ | tu θ (mv g ax) ∈ Om (sg σ * t) (sg ω * s)} ∩ Ioc 0 Real.pi) := fun σ ω => by
      have hD : MeasurableSet {q : U3 × ℝ | tu q.2 (mv q.1 ax) ∈ Om (sg σ * t) (sg ω * s)} :=
        meas_tu.comp (measurable_snd.prodMk ((meas_mv_left ax).comp measurable_fst)) (meas_Om _ _)
      have := measurable_measure_prodMk_left (ν := volume.restrict (Ioc 0 Real.pi)) hD
      have e : (fun g => volume ({θ | tu θ (mv g ax) ∈ Om (sg σ * t) (sg ω * s)} ∩ Ioc 0 Real.pi)) =
          fun g => volume.restrict (Ioc 0 Real.pi) (Prod.mk g ⁻¹' {q : U3 × ℝ | tu q.2 (mv q.1 ax) ∈ Om (sg σ * t) (sg ω * s)}) := by
        funext g; rw [Measure.restrict_apply' measurableSet_Ioc]; rfl
      rw [e]; exact this
    have e1 : ENNReal.ofReal Real.pi * S = ∫⁻ g, ∑ σ : Bool, ∑ ω : Bool, volume ({θ | tu θ (mv g ax) ∈ Om (sg σ * t) (sg ω * s)} ∩ Ioc 0 Real.pi) ∂nu := by
      rw [lintegral_finsetSum _ fun σ _ => Finset.measurable_sum _ fun ω _ => mm σ ω, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [lintegral_finsetSum _ fun ω _ => mm σ ω, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => spin (meas_Om _ _) T
    have e2 : ∀ g, ![|co (mv g ax 2) 2|, |co (mv g ax 2) 0|, |co (mv g ax 2) 1|] = fun i => |⟪![ax 2, ax 0, ax 1] i, mv g ax 2⟫_ℝ| := fun g => by
      funext i; fin_cases i <;> exact congrArg abs (real_inner_comm _ _)
    rw [e1]
    refine (lintegral_mono fun g => spin_sum ht.1 hs.1 (on_mv g ax_on)).trans (le_of_eq ?_)
    rw [lintegral_congr fun g => by rw [e2 g]]
    have e3 : ∫⁻ g, FF t s (fun i => |⟪![ax 2, ax 0, ax 1] i, mv g ax 2⟫_ℝ|) ∂nu = ∫⁻ p, FF t s (ab ax p) ∂bm := third_axis on (meas_FF t s)
    rw [e3, mean_FF, to_text, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  have St : S ≠ ∞ := (ENNReal.sum_lt_top.2 fun σ _ => ENNReal.sum_lt_top.2 fun ω _ => measure_lt_top _ _).ne
  have h3 : Real.pi * S.toReal ≤ 2 / Real.pi * (4 * I) := by
    rw [← ENNReal.ofReal_toReal St, ← ENNReal.ofReal_mul T.le] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have h4 : 4 * μ.real {e | Same e x y ∧ Same e f g ∧ Same e h j} ≤ 6 * S.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) St) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at this
    exact this
  have h5 : S.toReal ≤ 8 / Real.pi ^ 2 * I := by
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / Real.pi by positivity)
    have a1 : 1 / Real.pi * (Real.pi * S.toReal) = S.toReal := by field_simp
    have a2 : 1 / Real.pi * (2 / Real.pi * (4 * I)) = 8 / Real.pi ^ 2 * I := by field_simp; ring
    rwa [a1, a2] at this
  have a3 : 12 / Real.pi ^ 2 * I = 3 / 2 * (8 / Real.pi ^ 2 * I) := by ring
  rw [a3]; linarith

/-- **The third constant of 062g from the certified integral.** -/
theorem bridgeChance (hB : IntegralB) : BridgeChance := fun μ hμ x y f g h j x0 y0 f0 g0 h0 j0 xy fg hj xf xg yh yj => by
  obtain ⟨t, s, ht, hs, b⟩ := bridge_bound hμ x0 y0 f0 g0 h0 j0 xy fg hj xf xg yh yj
  have : 12 / Real.pi ^ 2 * ∫ z in box, i0 t s z ≤ 0.00028892 := hB t s ht.1 ht.2 hs.1 hs.2
  linarith

/-- **062g, from integrals only**: through 31 rays. -/
theorem through31 (hP : IntegralP) (hQ : IntegralQ) (hF : IntegralF) (hB : IntegralB) : IndependentHoles.Through31 :=
  GapIntegrals.through31 hP hQ hF (bridgeChance hB)

end BridgeIntegral
