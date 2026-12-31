import PromotedCentres.Arch

/-!
# From all positions to the points of a grid

All angles are measured in steps `h = π/n`.  With a common random number `U` in `[0, 1)` every angle `s` is rounded to
`⌊s + U⌋`; the mean of a function of a difference of two rounded angles is its linear interpolation.  So a bound for all
grid points next to the position gives the bound at the position itself (`lattice`), for the probability
together with smooth penalties.
-/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules (E)

namespace FourTiesColour

set_option linter.unusedSectionVars false

open PromotedCentres (glow glow_per continuous_glow loss_le)
open WeightedWinners StarBases PatternRule Polygon Mates Finset

/-! ### The mean over the rounding -/

theorem step_integrable {I : Type*} [Finite I] (s : I → ℝ) (Ψ : (I → ℤ) → ℝ) :
    IntervalIntegrable (fun U : ℝ => Ψ fun i => ⌊s i + U⌋) volume 0 1 := by
  have m1 : Measurable fun U : ℝ => (fun i => ⌊s i + U⌋ : I → ℤ) :=
    measurable_pi_iff.2 fun i => Int.measurable_floor.comp (measurable_const.add measurable_id)
  have m2 : Measurable fun U : ℝ => Ψ fun i => ⌊s i + U⌋ := (measurable_of_countable Ψ).comp m1
  -- finitely many values
  have fin : (Ψ '' (Set.univ.pi fun i => ({⌊s i⌋, ⌊s i⌋ + 1} : Set ℤ))).Finite :=
    (Set.Finite.pi fun i => Set.toFinite _).image Ψ
  obtain ⟨C, hC⟩ := fin.isBounded.exists_norm_le
  refine (intervalIntegrable_const (c := C)).mono_fun' m2.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with U h1 hU
  rw [Set.uIoc_of_le zero_le_one] at hU
  refine hC _ ⟨_, fun i _ => ?_, rfl⟩
  have hU2 : U < 1 := lt_of_le_of_ne hU.2 h1
  have a1 := Int.floor_le (s i)
  have a2 := Int.lt_floor_add_one (s i)
  have b1 : ⌊s i⌋ ≤ ⌊s i + U⌋ := Int.floor_le_floor (by linarith [hU.1])
  have b2 : ⌊s i + U⌋ < ⌊s i⌋ + 2 := by
    rw [Int.floor_lt]; push_cast; linarith
  show _ = _ ∨ _ = _
  omega

/-- The linear interpolation of `g`. -/
noncomputable def lin (g : ℤ → ℝ) (x : ℝ) : ℝ := (1 - Int.fract x) * g ⌊x⌋ + Int.fract x * g (⌊x⌋ + 1)

theorem mean_floor (g : ℤ → ℝ) (x : ℝ) : ∫ U in (0 : ℝ)..1, g ⌊x + U⌋ = lin g x := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun U : ℝ => g ⌊x + U⌋) volume a b → True := fun _ _ _ => trivial
  have t0 := Int.fract_nonneg x
  have t1 := Int.fract_lt_one x
  have hx := Int.floor_add_fract x
  have all := step_integrable (fun _ : Unit => x) (fun v => g (v ()))
  have sub1 : IntervalIntegrable (fun U : ℝ => g ⌊x + U⌋) volume 0 (1 - Int.fract x) :=
    all.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl (by linarith))
  have sub2 : IntervalIntegrable (fun U : ℝ => g ⌊x + U⌋) volume (1 - Int.fract x) 1 :=
    all.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc (by linarith) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals sub1 sub2]
  have e1 : ∫ U in (0 : ℝ)..(1 - Int.fract x), g ⌊x + U⌋ = ∫ U in (0 : ℝ)..(1 - Int.fract x), g ⌊x⌋ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 - Int.fract x)] with U h1 hU
    rw [Set.uIoc_of_le (by linarith)] at hU
    congr 1
    rw [Int.floor_eq_iff]
    have := lt_of_le_of_ne hU.2 h1
    constructor <;> linarith [hU.1]
  have e2 : ∫ U in (1 - Int.fract x)..1, g ⌊x + U⌋ = ∫ U in (1 - Int.fract x)..1, g (⌊x⌋ + 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with U hU
    rw [Set.uIoc_of_le (by linarith)] at hU
    congr 1
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hU.1, hU.2]
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_const, lin]
  simp

theorem mean_diff (g : ℤ → ℝ) (x y : ℝ) : ∫ U in (0 : ℝ)..1, g (⌊x + U⌋ - ⌊y + U⌋) = lin g (x - y) := by
  have per : Function.Periodic (fun V : ℝ => g (⌊x - y + V⌋ - ⌊V⌋)) 1 := by
    intro V
    show g (⌊x - y + (V + 1)⌋ - ⌊V + 1⌋) = g (⌊x - y + V⌋ - ⌊V⌋)
    rw [← add_assoc, Int.floor_add_one, Int.floor_add_one]; congr 1; ring
  have e1 : ∫ U in (0 : ℝ)..1, g (⌊x + U⌋ - ⌊y + U⌋) = ∫ V in y..(y + 1), g (⌊x - y + V⌋ - ⌊V⌋) := by
    have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 1)
      (fun V : ℝ => g (⌊x - y + V⌋ - ⌊V⌋)) y
    rw [add_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun U _ => ?_
    show g (⌊x + U⌋ - ⌊y + U⌋) = g (⌊x - y + (y + U)⌋ - ⌊y + U⌋)
    rw [show x - y + (y + U) = x + U by ring]
  rw [e1, per.intervalIntegral_add_eq y 0, zero_add, ← mean_floor]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with V h1 hV
  rw [Set.uIoc_of_le zero_le_one] at hV
  have : ⌊V⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hV.1.le, lt_of_le_of_ne hV.2 h1⟩
  rw [this, sub_zero]

/-! ### Tables -/

/-- `T` is a table for an upper bound of `g`, for linear interpolation. -/
def Up (g : ℝ → ℝ) (T : ℤ → ℕ) : Prop := ∀ x, g x ≤ lin (fun k => (T k : ℝ)) x

/-- A table for a lower bound. -/
def Dn (g : ℝ → ℝ) (T : ℤ → ℕ) : Prop := ∀ x, lin (fun k => (T k : ℝ)) x ≤ g x

/-- `n`-periodic and even. -/
structure PE (n : ℕ) (T : ℤ → ℕ) : Prop where
  per : ∀ k, T (k + n) = T k
  even : ∀ k, T (-k) = T k

theorem up_of {g : ℝ → ℝ} {T : ℤ → ℕ} {e : ℝ}
    (hi : ∀ a w : ℝ, 0 ≤ w → w ≤ 1 → |g (a + w * 1) - ((1 - w) * g a + w * g (a + 1))| ≤ e)
    (hT : ∀ k : ℤ, g k + e ≤ T k) : Up g T := by
  intro x
  have t0 := Int.fract_nonneg x
  have t1 := (Int.fract_lt_one x).le
  have h := (abs_le.1 (hi ⌊x⌋ (Int.fract x) t0 t1)).2
  rw [mul_one, Int.floor_add_fract] at h
  have h1 := mul_le_mul_of_nonneg_left (hT ⌊x⌋) (sub_nonneg.2 t1)
  have h2 := mul_le_mul_of_nonneg_left (hT (⌊x⌋ + 1)) t0
  push_cast at h2
  unfold lin
  nlinarith

/-! ### The lattice theorem -/

section
variable {κ : Type} [Fintype κ]

/-- The sum over the grid for rounded positions: `d` the second base, `e k` the blockers. -/
def mass (n : ℕ) (T : κ → ℤ → ℕ) (L : ℤ → ℕ) (d : ℤ) (e : κ → ℤ) : ℕ :=
  ∑ j ∈ range n, ((univ.sup fun k => T k (e k - j)) - min (L j) (L (d - j)))

/-- The rounded second base. -/
noncomputable def rd (a s U : ℝ) : ℤ := ⌊a + s + U⌋ - ⌊s + U⌋

/-- `P` is an upper bound of `p` for rounded positions, in the mean. -/
def PenOK (a : ℝ) (t : κ → ℝ) (p : ℝ) (P : ℤ → (κ → ℤ) → ℝ) : Prop :=
  ∀ s : ℝ, p ≤ ∫ U in (0 : ℝ)..1, P (rd a s U) fun k => rd (t k) s U

theorem pen_integrable (a : ℝ) (t : κ → ℝ) (s : ℝ) (P : ℤ → (κ → ℤ) → ℝ) :
    IntervalIntegrable (fun U : ℝ => P (rd a s U) fun k => rd (t k) s U) volume 0 1 :=
  step_integrable (I := Option (Option κ)) (fun i => match i with
    | none => s
    | some none => a + s
    | some (some k) => t k + s)
    fun v => P (v (some none) - v none) fun k => v (some (some k)) - v none

variable {a : ℝ} {t : κ → ℝ}

theorem PenOK.add {p q : ℝ} {P Q : ℤ → (κ → ℤ) → ℝ} (h : PenOK a t p P) (h' : PenOK a t q Q) :
    PenOK a t (p + q) fun d e => P d e + Q d e := fun s => by
  rw [intervalIntegral.integral_add (pen_integrable a t s P) (pen_integrable a t s Q)]
  exact add_le_add (h s) (h' s)

theorem PenOK.sum {ι : Type*} {p : ι → ℝ} {P : ι → ℤ → (κ → ℤ) → ℝ} (S : Finset ι) (h : ∀ i ∈ S, PenOK a t (p i) (P i)) :
    PenOK a t (∑ i ∈ S, p i) fun d e => ∑ i ∈ S, P i d e := fun s => by
  rw [intervalIntegral.integral_finsetSum fun i _ => pen_integrable a t s (P i)]
  exact Finset.sum_le_sum fun i hi => h i hi s

theorem PenOK.mul {p c : ℝ} {P : ℤ → (κ → ℤ) → ℝ} (hc : 0 ≤ c) (h : PenOK a t p P) :
    PenOK a t (c * p) fun d e => c * P d e := fun s => by
  rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left (h s) hc

theorem PenOK.mono {p q : ℝ} {P : ℤ → (κ → ℤ) → ℝ} (h : PenOK a t p P) (hq : q ≤ p) : PenOK a t q P :=
  fun s => hq.trans (h s)

theorem PenOK.const (c : ℝ) : PenOK a t c fun _ _ => c := fun s => by simp

theorem PenOK.base {g : ℝ → ℝ} {T : ℤ → ℕ} (h : Up g T) : PenOK a t (g a) fun d _ => (T d : ℝ) := fun s => by
  have := mean_diff (fun k => (T k : ℝ)) (a + s) s
  rw [add_sub_cancel_right] at this
  exact (h a).trans_eq this.symm

theorem PenOK.pos {g : ℝ → ℝ} {T : ℤ → ℕ} (h : Up g T) (k : κ) : PenOK a t (g (t k)) fun _ e => (T (e k) : ℝ) :=
  fun s => by
    have := mean_diff (fun k => (T k : ℝ)) (t k + s) s
    rw [add_sub_cancel_right] at this
    exact (h _).trans_eq this.symm

theorem PenOK.rel {g : ℝ → ℝ} {T : ℤ → ℕ} (h : Up g T) (k : κ) :
    PenOK a t (g (t k - a)) fun d e => (T (e k - d) : ℝ) := fun s => by
  have := mean_diff (fun k => (T k : ℝ)) (t k + s) (a + s)
  rw [add_sub_add_right_eq_sub] at this
  refine (h _).trans_eq (this.symm.trans (intervalIntegral.integral_congr fun U _ => ?_))
  simp only [rd, sub_sub_sub_cancel_right]

theorem PenOK.two {g : ℝ → ℝ} {T : ℤ → ℕ} (h : Up g T) (k l : κ) :
    PenOK a t (g (t k - t l)) fun _ e => (T (e k - e l) : ℝ) := fun s => by
  have := mean_diff (fun k => (T k : ℝ)) (t k + s) (t l + s)
  rw [add_sub_add_right_eq_sub] at this
  refine (h _).trans_eq (this.symm.trans (intervalIntegral.integral_congr fun U _ => ?_))
  simp only [rd, sub_sub_sub_cancel_right]

theorem rd_near (a s U : ℝ) : |(rd a s U : ℝ) - a| < 1 := by
  have a1 := Int.floor_le (a + s + U)
  have a2 := Int.lt_floor_add_one (a + s + U)
  have b1 := Int.floor_le (s + U)
  have b2 := Int.lt_floor_add_one (s + U)
  rw [rd, abs_lt]; push_cast
  constructor <;> linarith

theorem wave_even (r u : ℝ) : |wave r (-u)| = |wave r u| := by
  unfold wave; rw [Real.cos_neg]

theorem glow_even (ρ σ u : ℝ) : glow ρ σ (-u) = glow ρ σ u := by
  unfold glow
  rw [wave_even]
  congr 1
  rw [← wave_even, neg_add_rev, neg_neg, show -(Real.pi / 2) + u = u - Real.pi / 2 by ring]
  refine wave_congr σ ?_
  rw [Real.cos_sub_pi_div_two, Real.cos_add_pi_div_two, abs_neg]

variable [Nonempty κ]

/-- **The lattice theorem.**  `10⁷ P + p ≤ C` for a position, if `mass + n · P̂ ≤ n C` at all grid points next to it. -/
theorem lattice {ρ σ : ℝ} {n : ℕ} (hn : 0 < n) {r : κ → ℝ} {T : κ → ℤ → ℕ} {L : ℤ → ℕ} (pT : ∀ k, PE n (T k)) (pL : PE n L)
    (hT : ∀ k, Up (fun x => 10 ^ 7 * |wave (r k) (x * hh n)|) (T k)) (hL : Dn (fun x => 10 ^ 7 * glow ρ σ (x * hh n)) L)
    {ι : Type} [Finite ι] {f g h : E} (hF : Frame f g h) (Φ : ι → ℝ) {α : ℝ} (hΦ : ∀ i, Φ i = 0 ∨ Φ i = α) (θ : κ → ℝ)
    {p C : ℝ} {P : ℤ → (κ → ℤ) → ℝ} (hP : PenOK (α / hh n) (fun k => θ k / hh n) p P)
    (hC : ∀ (d : ℤ) (e : κ → ℤ), |(d : ℝ) - α / hh n| < 1 → (∀ k, |(e k : ℝ) - θ k / hh n| < 1) →
      (mass n T L d e : ℝ) + n * P d e ≤ n * C) :
    10 ^ 7 * dir.real (PromotedCentres.Loss f g h ρ σ Φ θ r) + p ≤ C := by
  have h0 := hh_pos hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have cT := continuous_top r θ
  have cl := continuous_glow ρ σ
  have h1 := loss_le hF Φ θ r (B := top r θ) (M := fun u => min (glow ρ σ u) (glow ρ σ (u - α))) cT (by fun_prop) (top_per r θ)
    (fun u => by
      show min (glow ρ σ (u + Real.pi)) (glow ρ σ (u + Real.pi - α)) = min (glow ρ σ u) (glow ρ σ (u - α))
      rw [glow_per, show u + Real.pi - α = u - α + Real.pi by ring, glow_per])
    (fun u i => by
      rcases hΦ i with h | h <;> rw [h]
      · rw [sub_zero]; exact min_le_left _ _
      · exact min_le_right _ _)
    (fun u k => Finset.le_sup' (fun k => |wave (r k) (u - θ k)|) (mem_univ k))
  have h2 := mean_le (f := fun u => max (top r θ u - min (glow ρ σ u) (glow ρ σ (u - α))) 0) (by fun_prop)
    (fun u => by
      simp only [top_per]; rw [glow_per, show u + Real.pi - α = u - α + Real.pi by ring, glow_per]) hn
    (K := (C - p) / 10 ^ 7) (fun u => ?_)
  · have := le_of_mul_le_mul_left (h1.trans h2) Real.pi_pos
    rw [le_div_iff₀ (by norm_num)] at this
    linarith
  -- one shift `u` of the grid
  set s : ℝ := -(u / hh n) with hs
  rw [mul_div_assoc', le_div_iff₀ (by norm_num), sum_mul]
  let D : ℝ → ℤ := rd (α / hh n) s
  let e : ℝ → κ → ℤ := fun U k => rd (θ k / hh n) s U
  let Z : ℕ → ℝ → ℝ := fun j U =>
    (((univ.sup fun k => T k (⌊θ k / hh n + s + U⌋ - j)) - min (L (⌊s + U⌋ - j)) (L (⌊α / hh n + s + U⌋ - j)) : ℕ) : ℝ)
  have iZ : ∀ j, IntervalIntegrable (Z j) volume 0 1 := fun j =>
    step_integrable (I := Option (Option κ)) (fun i => match i with
      | none => s
      | some none => α / hh n + s
      | some (some k) => θ k / hh n + s)
      fun v => (((univ.sup fun k => T k (v (some (some k)) - j)) - min (L (v none - j)) (L (v (some none) - j)) : ℕ) : ℝ)
  have step : ∀ j ∈ range n, max (top r θ (u + j * (Real.pi / n)) -
      min (glow ρ σ (u + j * (Real.pi / n))) (glow ρ σ (u + j * (Real.pi / n) - α))) 0 * 10 ^ 7 ≤ ∫ U in (0 : ℝ)..1, Z j U := by
    intro j _
    have hh' : Real.pi / n = hh n := rfl
    rw [hh', max_mul_of_nonneg _ _ (by norm_num), zero_mul]
    refine max_le ?_ (intervalIntegral.integral_nonneg zero_le_one fun U _ => Nat.cast_nonneg _)
    obtain ⟨k, hk⟩ := top_att r θ (u + j * hh n)
    -- the three estimates
    have i1 : IntervalIntegrable (fun U : ℝ => (T k (⌊θ k / hh n + s + U⌋ - j) : ℝ)) volume 0 1 :=
      step_integrable (fun _ : Unit => θ k / hh n + s) fun v => (T k (v () - j) : ℝ)
    have i2 : IntervalIntegrable (fun U : ℝ => (L (⌊s + U⌋ - j) : ℝ)) volume 0 1 :=
      step_integrable (fun _ : Unit => s) fun v => (L (v () - j) : ℝ)
    have i3 : IntervalIntegrable (fun U : ℝ => (L (⌊α / hh n + s + U⌋ - j) : ℝ)) volume 0 1 :=
      step_integrable (fun _ : Unit => α / hh n + s) fun v => (L (v () - j) : ℝ)
    have sh : ∀ (R : ℤ → ℝ) (y : ℝ), ∫ U in (0 : ℝ)..1, R (⌊y + U⌋ - j) = lin R (y - j) := by
      intro R y
      rw [← mean_floor]
      refine intervalIntegral.integral_congr fun U _ => ?_
      show R (⌊y + U⌋ - j) = R ⌊y - j + U⌋
      rw [show y - (j : ℝ) + U = y + U - (j : ℕ) by ring, Int.floor_sub_natCast]
    have e1 : 10 ^ 7 * |wave (r k) (u + j * hh n - θ k)| ≤ ∫ U in (0 : ℝ)..1, (T k (⌊θ k / hh n + s + U⌋ - j) : ℝ) := by
      have := hT k (θ k / hh n + s - j)
      rw [← sh] at this
      refine le_trans (le_of_eq ?_) this
      simp only
      rw [← wave_even]
      congr 3; rw [hs]; field_simp; ring
    have e2 : ∫ U in (0 : ℝ)..1, (L (⌊s + U⌋ - j) : ℝ) ≤ 10 ^ 7 * glow ρ σ (u + j * hh n) := by
      have := hL (s - j)
      rw [← sh] at this
      refine this.trans (le_of_eq ?_)
      simp only
      rw [← glow_even]
      congr 2; rw [hs]; field_simp; ring
    have e3 : ∫ U in (0 : ℝ)..1, (L (⌊α / hh n + s + U⌋ - j) : ℝ) ≤ 10 ^ 7 * glow ρ σ (u + j * hh n - α) := by
      have := hL (α / hh n + s - j)
      rw [← sh] at this
      refine this.trans (le_of_eq ?_)
      simp only
      rw [← glow_even]
      congr 2; rw [hs]; field_simp; ring
    have pt : ∀ (R : ℝ → ℝ), IntervalIntegrable R volume 0 1 →
        (∀ U, (T k (⌊θ k / hh n + s + U⌋ - j) : ℝ) - R U ≤ Z j U) →
        (∫ U in (0 : ℝ)..1, (T k (⌊θ k / hh n + s + U⌋ - j) : ℝ)) - ∫ U in (0 : ℝ)..1, R U ≤ ∫ U in (0 : ℝ)..1, Z j U := by
      intro R iR hR
      rw [← intervalIntegral.integral_sub i1 iR]
      exact intervalIntegral.integral_mono_on zero_le_one (i1.sub iR) (iZ j) fun U _ => hR U
    have nat : ∀ {x y z w : ℕ}, x ≤ y → w ≤ z → (x : ℝ) - z ≤ ((y - w : ℕ) : ℝ) := by
      intro x y z w hxy hwz
      have : x ≤ (y - w) + z := by omega
      rw [sub_le_iff_le_add]; exact_mod_cast this
    have ks : ∀ U : ℝ, T k (⌊θ k / hh n + s + U⌋ - j) ≤ univ.sup fun k => T k (⌊θ k / hh n + s + U⌋ - j) :=
      fun U => Finset.le_sup (f := fun k => T k (⌊θ k / hh n + s + U⌋ - j)) (mem_univ k)
    have p1 := pt _ i2 fun U => nat (ks U) (min_le_left _ _)
    have p2 := pt _ i3 fun U => nat (ks U) (min_le_right _ _)
    rcases min_choice (glow ρ σ (u + j * hh n)) (glow ρ σ (u + j * hh n - α)) with h | h <;> rw [h] <;> linarith
  refine (sum_le_sum step).trans ?_
  rw [← intervalIntegral.integral_finsetSum fun j _ => iZ j]
  have eq : ∀ U, ∑ j ∈ range n, Z j U = (mass n T L (D U) (e U) : ℝ) := by
    intro U
    simp only [Z]
    rw [← Nat.cast_sum]
    congr 1
    have := sum_shift (n := n) (f := fun j : ℤ => (univ.sup fun k => T k (e U k - j)) - min (L j) (L (D U - j)))
      (fun j => ?_) (-⌊s + U⌋)
    · unfold mass
      rw [← this]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      · congr 1; funext k; congr 1; simp only [e, rd]; ring
      · congr 1
        · rw [← pL.even]; congr 1; ring
        · congr 1; simp only [D, rd]; ring
    · congr 1
      · congr 1; funext k
        rw [← (pT k).per (e U k - (j + n))]; congr 1; ring
      · rw [pL.per, ← pL.per (D U - (j + n))]; congr 2; ring
  have iM : IntervalIntegrable (fun U => (mass n T L (D U) (e U) : ℝ)) volume 0 1 :=
    pen_integrable (α / hh n) (fun k => θ k / hh n) s fun d e => (mass n T L d e : ℝ)
  have iP := pen_integrable (α / hh n) (fun k => θ k / hh n) s P
  have m1 : ∫ U in (0 : ℝ)..1, ∑ j ∈ range n, Z j U ≤ ∫ U in (0 : ℝ)..1, ((n : ℝ) * C - n * P (D U) (e U)) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ (intervalIntegrable_const.sub (iP.const_mul _)) fun U _ => ?_
    · simp only [eq]; exact iM
    · rw [eq]
      have := hC (D U) (e U) (rd_near _ _ _) fun k => rd_near _ _ _
      linarith
  refine m1.trans ?_
  rw [intervalIntegral.integral_sub intervalIntegrable_const (iP.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul]
  have := mul_le_mul_of_nonneg_left (hP s) n0.le
  simp only [sub_zero, one_smul]
  nlinarith

end

end FourTiesColour
