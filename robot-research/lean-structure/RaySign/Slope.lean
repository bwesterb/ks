import RaySign.Conic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # The slope of a leaf is algebraic (072f)

If the slope `s` of the leaf `u` is transcendental over `K`, every equation over `K` for `x` holds for all real and **complex** slopes, in particular at the
null point of the conic of `x`. -/

open Polynomial

namespace RaySign

variable {K : Subfield ℝ}

/-- The real triple of a triple over `K`. -/
def rl (k : Fin 3 → K) : Fin 3 → ℝ := fun i => (k i : ℝ)

/-- The leaf with slope `X`: `p + X q`. -/
noncomputable def leaf (p q : Fin 3 → K) : Fin 3 → K[X] := fun i => C (p i) + X * C (q i)

/-- Evaluation at a real slope. -/
noncomputable def evR (s : ℝ) : K[X] →+* ℝ := eval₂RingHom K.subtype s
/-- Evaluation at a complex slope. -/
noncomputable def evC (ζ : ℂ) : K[X] →+* ℂ := eval₂RingHom (Complex.ofRealHom.comp K.subtype) ζ

theorem evR_C (s : ℝ) (c : Fin 3 → K) : evR s ∘ (fun i => C (c i)) = rl c := by funext i; simp [evR, rl]
theorem evC_C (ζ : ℂ) (c : Fin 3 → K) : evC ζ ∘ (fun i => C (c i)) = cx (rl c) := by funext i; simp [evC, rl, cx]
theorem evR_leaf (s : ℝ) (p q : Fin 3 → K) : evR s ∘ leaf p q = fun i => rl p i + s * rl q i := by funext i; simp [evR, rl, leaf]; ring
theorem evC_leaf (ζ : ℂ) (p q : Fin 3 → K) : evC ζ ∘ leaf p q = fun i => (rl p i : ℂ) + ζ * (rl q i : ℝ) := by funext i; simp [evC, rl, leaf]; ring

/-- An equation at a transcendental slope holds at every complex slope. -/
theorem transfer {s : ℝ} (hs : ¬IsAlgebraic K s) {F : K[X]} (h : evR s F = 0) (ζ : ℂ) : evC ζ F = 0 := by
  have : F = 0 := by
    by_contra h0
    exact hs ⟨F, h0, h⟩
  rw [this, map_zero]

/-! ### Real geometry -/

section Real
variable {a b g u v w x y : Fin 3 → ℝ}

theorem dt_pos (h : a ≠ 0) : 0 < dt a a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have := mul_self_pos.2 hi
  have h0 := mul_self_nonneg (a 0); have h1 := mul_self_nonneg (a 1); have h2 := mul_self_nonneg (a 2)
  simp only [dt]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this <;> linarith

theorem cr_ne (h0 : a ≠ 0) (h : Dif a b) : cr a b ≠ 0 := fun h1 => by
  have A := dt_pos h0
  refine h (dt a b / dt a a) (funext fun i => ?_)
  have k0 := congrFun h1 0; have k1 := congrFun h1 1; have k2 := congrFun h1 2
  simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at k0 k1 k2
  rw [div_mul_eq_mul_div, eq_div_iff A.ne']
  fin_cases i <;> simp only [dt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination a 2 * k1 - a 1 * k2
  · linear_combination a 0 * k2 - a 2 * k0
  · linear_combination a 1 * k0 - a 0 * k1

/-- A vector at right angles to two different rays is a multiple of the cross product. -/
theorem eq_cr (h0 : a ≠ 0) (h : Dif a b) (h1 : dt a w = 0) (h2 : dt b w = 0) : ∃ r : ℝ, w = fun i => r * cr a b i := by
  have C0 := dt_pos (cr_ne h0 h)
  refine ⟨dt (cr a b) w / dt (cr a b) (cr a b), funext fun i => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff C0.ne']
  simp only [dt] at h1 h2
  fin_cases i <;> simp [dt, cr]
  · linear_combination -1 * ((-(b 0 * a 2 ^ 2) - b 0 * a 1 ^ 2 + a 0 * (a 1 * b 1 + a 2 * b 2)) * h2 - (a 0 * b 2 ^ 2 + a 0 * b 1 ^ 2 - b 0 * (a 1 * b 1 + a 2 * b 2)) * h1)
  · linear_combination -1 * ((-(b 1 * a 2 ^ 2) - b 1 * a 0 ^ 2 + a 1 * (a 0 * b 0 + a 2 * b 2)) * h2 - (a 1 * b 2 ^ 2 + a 1 * b 0 ^ 2 - b 1 * (a 0 * b 0 + a 2 * b 2)) * h1)
  · linear_combination -1 * ((-(b 2 * a 1 ^ 2) - b 2 * a 0 ^ 2 + a 2 * (a 0 * b 0 + a 1 * b 1)) * h2 - (a 2 * b 1 ^ 2 + a 2 * b 0 ^ 2 - b 2 * (a 0 * b 0 + a 1 * b 1)) * h1)

/-- The plane at right angles to `b` is spanned by `g` and `b × g`. -/
theorem in_plane (b0 : b ≠ 0) (g0 : g ≠ 0) (bg : dt b g = 0) (bw : dt b w = 0) : ∃ s t : ℝ, w = fun i => s * g i + t * cr b g i := by
  have B := dt_pos b0; have G := dt_pos g0
  refine ⟨dt w g / dt g g, dt w (cr b g) / (dt b b * dt g g), funext fun i => ?_⟩
  field_simp
  have : (dt b b * dt g g - dt b g ^ 2) * w i = (dt g g * dt b w - dt b g * dt w g) * b i + (dt b b * dt w g - dt b g * dt b w) * g i +
      dt w (cr b g) * cr b g i := by
    fin_cases i <;> simp [dt, cr] <;> ring
  rw [bg, bw] at this; linear_combination this

theorem con_par (h : dt a u = 0) : con a b (par b u) = 0 := by
  have : con a b (par b u) = dt a u * (-dt b u * dt b (par b u)) := by simp only [con, par, dt]; ring
  rw [this, h, zero_mul]

/-- Every `y ⊥ x` is `x × w` with `w` in the plane of `g` and `b × g`. -/
theorem cross_from (x0 : x ≠ 0) (bx : dt b x ≠ 0) (b0 : b ≠ 0) (g0 : g ≠ 0) (bg : dt b g = 0) (y0 : y ≠ 0) (xy : dt x y = 0) :
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ y = fun i => s * cr x g i + t * cr x (cr b g) i := by
  have P := dt_pos x0
  let w : Fin 3 → ℝ := fun i => (dt x x)⁻¹ * cr y x i + (-(dt b (cr y x)) / (dt x x * dt b x)) * x i
  have bw : dt b w = 0 := by
    have : dt b w = (dt x x)⁻¹ * dt b (cr y x) + (-(dt b (cr y x)) / (dt x x * dt b x)) * dt b x := by simp only [dt, w]; ring
    rw [this]; field_simp; ring
  obtain ⟨s, t, h⟩ := in_plane b0 g0 bg bw
  have e : cr x w = y := by
    rw [show cr x w = fun i => (dt x x)⁻¹ * cr x (cr y x) i + (-(dt b (cr y x)) / (dt x x * dt b x)) * cr x x i from cr_comb x _ _ _ _]
    funext i
    have h1 : cr x (cr y x) i = dt x x * y i - dt x y * x i := by fin_cases i <;> simp [cr, dt] <;> ring
    have h2 : cr x x i = 0 := by fin_cases i <;> simp [cr] <;> ring
    simp only [h1, h2, xy]; field_simp; ring
  refine ⟨s, t, ?_, by rw [← e, h, cr_comb]⟩
  by_contra hc
  push Not at hc
  apply y0
  rw [← e, h, cr_comb, hc.1, hc.2]; funext i; simp

end Real

/-! ### One wing -/

/-- A wing in coordinates: `a`, `b` over `K`; the slope `s` of `u`. -/
structure Param (a b p : Fin 3 → K) (s : ℝ) (u v x : Fin 3 → ℝ) : Prop where
  a0 : rl a ≠ 0
  p0 : rl p ≠ 0
  ap : dt (rl a) (rl p) = 0
  ab : Dif (rl a) (rl b)
  hu : ∃ c : ℝ, u = fun i => c * (rl p i + s * rl (cr a p) i)
  hv : ∃ c : ℝ, v = fun i => c * cr (rl b) (fun i => rl p i + s * rl (cr a p) i) i
  hx : ∃ c : ℝ, c ≠ 0 ∧ x = fun i => c * par (rl b) (fun i => rl p i + s * rl (cr a p) i) i
  bx : dt (rl b) x ≠ 0
  b0 : rl b ≠ 0

theorem rl_cr (a p : Fin 3 → K) : rl (cr a p) = cr (rl a) (rl p) := (cr_map K.subtype a p)
theorem rl_dt (a p : Fin 3 → K) : ((dt a p : K) : ℝ) = dt (rl a) (rl p) := dt_map K.subtype a p

/-- Some vector over `K` at right angles to a vector over `K`. -/
theorem exists_perp (a : Fin 3 → K) : ∃ p : Fin 3 → K, rl p ≠ 0 ∧ dt (rl a) (rl p) = 0 := by
  by_cases h : a 0 = 0
  · refine ⟨![1, 0, 0], fun h1 => by simpa [rl] using congrFun h1 0, by simp [dt, rl, h]⟩
  · refine ⟨![a 1, -a 0, 0], fun h1 => h ?_, by simp [dt, rl]; ring⟩
    have := congrFun h1 1
    simp only [rl, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, ZeroMemClass.coe_eq_zero, neg_eq_zero] at this
    exact this

theorem exists_param {a b : Fin 3 → K} {u v x : Fin 3 → ℝ} (a0 : rl a ≠ 0) (b0 : rl b ≠ 0) (ab : Dif (rl a) (rl b)) (u0 : u ≠ 0) (v0 : v ≠ 0)
    (x0 : x ≠ 0) (xu : dt x u = 0) (xv : dt x v = 0) (uv : dt u v = 0) (ua : dt u (rl a) = 0) (vb : dt v (rl b) = 0)
    (uK : ∀ (k : Fin 3 → K) (c : ℝ), u ≠ fun i => c * rl k i) : ∃ p s, Param a b p s u v x := by
  obtain ⟨p, p0, ap⟩ := exists_perp a
  obtain ⟨α, β, hu⟩ := in_plane (w := u) a0 p0 ap (by rw [dt_comm]; exact ua)
  have α0 : α ≠ 0 := by
    rintro rfl
    exact uK (cr a p) β (by rw [hu, rl_cr]; funext i; ring)
  set u' : Fin 3 → ℝ := fun i => rl p i + β / α * rl (cr a p) i with hu'
  have eu : u = fun i => α * u' i := by rw [hu, hu', rl_cr]; funext i; field_simp
  have b1 : Dif (rl b) u' := fun r h => uK b (α * r) (by rw [eu, h]; funext i; ring)
  have dv : dt u' v = 0 := by
    have : dt u v = α * dt u' v := by rw [eu]; simp only [dt]; ring
    rw [uv] at this; exact (mul_eq_zero.1 this.symm).resolve_left α0
  have du : dt u' x = 0 := by
    have : dt x u = α * dt u' x := by rw [eu]; simp only [dt]; ring
    rw [xu] at this; exact (mul_eq_zero.1 this.symm).resolve_left α0
  obtain ⟨γ, hv⟩ := eq_cr (w := v) b0 b1 (by rw [dt_comm]; exact vb) dv
  have γ0 : γ ≠ 0 := by rintro rfl; exact v0 (by rw [hv]; funext i; simp)
  have u'0 : u' ≠ 0 := fun h => u0 (by rw [eu, h]; funext i; simp)
  have n0 := cr_ne b0 b1
  have pn : Dif u' (cr (rl b) u') := fun r h => n0 (by
    have h1 : dt u' (cr (rl b) u') = 0 := by simp [dt, cr]; ring
    rw [h, show dt u' (fun i => r * u' i) = r * dt u' u' by simp only [dt]; ring] at h1
    have : r = 0 := (mul_eq_zero.1 h1).resolve_right (dt_pos u'0).ne'
    rw [h, this]; funext i; simp)
  obtain ⟨m, hm⟩ := eq_cr (w := x) u'0 pn du (by
    have : dt x v = γ * dt (cr (rl b) u') x := by rw [hv]; simp only [dt]; ring
    rw [xv] at this; exact (mul_eq_zero.1 this.symm).resolve_left γ0)
  have hm : x = fun i => m * par (rl b) u' i := by
    rw [hm]; funext i; congr 1; fin_cases i <;> simp [cr, par, dt] <;> ring
  have m0 : m ≠ 0 := by rintro rfl; exact x0 (by rw [hm]; funext i; simp)
  refine ⟨p, β / α, a0, p0, ap, ab, ⟨α, eu⟩, ⟨γ, hv⟩, ⟨m, m0, hm⟩, ?_, b0⟩
  rw [show dt (rl b) x = m * dt (cr (rl b) u') (cr (rl b) u') by rw [hm]; simp [dt, par, cr]; ring]
  exact mul_ne_zero m0 (dt_pos n0).ne'

variable {a b c d e f p : Fin 3 → K} {s : ℝ} {u v x : Fin 3 → ℝ}

theorem Param.con (h : Param a b p s u v x) : con (rl a) (rl b) x = 0 := by
  obtain ⟨m, -, hm⟩ := h.hx
  rw [hm, con_smul, con_par, mul_zero]
  have : dt (rl a) (fun i => rl p i + s * rl (cr a p) i) = dt (rl a) (rl p) + s * dt (rl a) (cr (rl a) (rl p)) := by rw [rl_cr]; simp only [dt]; ring
  rw [this, h.ap, show dt (rl a) (cr (rl a) (rl p)) = 0 by simp [dt, cr]; ring]; ring

/-- The complex slope of the null vector. -/
theorem Param.null (h : Param a b p s u v x) : ∃ ζ : ℂ, Null (rl a) (evC ζ ∘ leaf p (cr a p)) := by
  obtain ⟨ζ, hζ⟩ := exists_null h.a0 h.p0 h.ap
  exact ⟨ζ, by rw [evC_leaf, rl_cr]; exact hζ⟩

/-- **`x` on the conic of two other fixed rays**: the slope is algebraic. -/
theorem Param.alg_of_con (h : Param a b p s u v x) (hc : Dif (rl a) (rl c)) (hd : Dif (rl a) (rl d)) (h1 : RaySign.con (rl c) (rl d) x = 0) :
    IsAlgebraic K s := by
  by_contra hs
  obtain ⟨ζ, hn⟩ := h.null
  obtain ⟨m, m0, hm⟩ := h.hx
  have F := transfer hs (F := RaySign.con (fun i => C (c i)) (fun i => C (d i)) (par (fun i => C (b i)) (leaf p (cr a p)))) (by
    rw [con_map, par_map, evR_C, evR_C, evR_C, evR_leaf]
    rw [hm, con_smul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)) ζ
  rw [con_map, par_map, evC_C, evC_C, evC_C, hn.par, con_smul] at F
  exact (mul_eq_zero.1 F).elim (fun k => (pow_ne_zero 2 (neg_ne_zero.2 (hn.dt_ne h.ab))) k) (hn.con_ne hc hd)

/-- **`y ⊥ x` on the conic of `c, d`, and `x × y` on the conic of `e, f`**: the slope is algebraic. -/
theorem Param.alg_of_base (h : Param a b p s u v x) (x0 : x ≠ 0) (hc : Dif (rl a) (rl c)) (hd : Dif (rl a) (rl d)) (he : Dif (rl a) (rl e))
    (hf : Dif (rl a) (rl f)) {y : Fin 3 → ℝ} (y0 : y ≠ 0) (xy : dt x y = 0) (h1 : RaySign.con (rl c) (rl d) y = 0)
    (h2 : RaySign.con (rl e) (rl f) (cr x y) = 0) : IsAlgebraic K s := by
  by_contra hs
  obtain ⟨ζ, hn⟩ := h.null
  obtain ⟨m, m0, hm⟩ := h.hx
  obtain ⟨g, g0, bg⟩ := exists_perp b
  -- the same condition for the vector of the parametrization
  set x' := par (rl b) (fun i => rl p i + s * rl (cr a p) i) with hx'
  have x'0 : x' ≠ 0 := fun h => x0 (by rw [hm, h]; funext i; simp)
  have xy' : dt x' y = 0 := by
    have : dt x y = m * dt x' y := by rw [hm]; simp only [dt]; ring
    rw [xy] at this; exact (mul_eq_zero.1 this.symm).resolve_left m0
  have bx' : dt (rl b) x' ≠ 0 := fun h0 => h.bx (by
    rw [show dt (rl b) x = m * dt (rl b) x' by rw [hm]; simp only [dt]; ring, h0, mul_zero])
  have h2 : RaySign.con (rl e) (rl f) (cr x' y) = 0 := by
    have : cr x y = fun i => m * cr x' y i := by rw [hm]; simpa using cr_smul x' y m 1
    rw [this, con_smul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by positivity)
  obtain ⟨α, β, st, ey⟩ := cross_from x'0 bx' h.b0 g0 bg y0 xy'
  have R : cond (rl c) (rl d) (rl e) (rl f) (rl g) (rl (cr b g)) x' = 0 := by
    refine res_of_common st ?_ ?_
    · rw [← con_comb, rl_cr, ← ey]; exact h1
    · rw [← con_comb, ← cr_comb, rl_cr, ← ey]; exact h2
  have F := transfer hs (F := cond (fun i => C (c i)) (fun i => C (d i)) (fun i => C (e i)) (fun i => C (f i)) (fun i => C (g i)) (fun i => C (cr b g i))
    (par (fun i => C (b i)) (leaf p (cr a p)))) (by
      rw [cond_map, par_map, evR_C, evR_C, evR_C, evR_C, evR_C, evR_C, evR_C, evR_leaf]; exact R) ζ
  rw [cond_map, par_map, evC_C, evC_C, evC_C, evC_C, evC_C, evC_C, evC_C, hn.par] at F
  refine hn.cond_ne h.ab hc hd he hf bg (by rw [rl_cr]; simp [dt, cr]; ring) (fun s t hst => ?_) (neg_ne_zero.2 (hn.dt_ne h.ab)) F
  -- `g` and `b × g` are independent
  have o : dt (rl g) (rl (cr b g)) = 0 := by rw [rl_cr]; simp [dt, cr]; ring
  have k0 := hst 0; have k1 := hst 1; have k2 := hst 2
  have G : dt (cx (rl g)) (cx (rl g)) ≠ 0 := by
    have := (dt_pos g0).ne'
    intro h; apply this; have : ((dt (rl g) (rl g) : ℝ) : ℂ) = 0 := by rw [← h]; simp [dt, cx]
    exact_mod_cast this
  have q0 : rl (cr b g) ≠ 0 := by
    rw [rl_cr]
    refine cr_ne h.b0 fun r hr => g0 ?_
    rw [hr, show dt (rl b) (fun i => r * rl b i) = r * dt (rl b) (rl b) by simp only [dt]; ring] at bg
    have : r = 0 := (mul_eq_zero.1 bg).resolve_right (dt_pos h.b0).ne'
    rw [hr, this]; funext i; simp
  have H : dt (cx (rl (cr b g))) (cx (rl (cr b g))) ≠ 0 := by
    have := (dt_pos q0).ne'
    intro h; apply this; have : ((dt (rl (cr b g)) (rl (cr b g)) : ℝ) : ℂ) = 0 := by rw [← h]; simp [dt, cx]
    exact_mod_cast this
  have o' : dt (cx (rl g)) (cx (rl (cr b g))) = 0 := by
    rw [show dt (cx (rl g)) (cx (rl (cr b g))) = ((dt (rl g) (rl (cr b g)) : ℝ) : ℂ) by simp [dt, cx], o]; simp
  constructor
  · have : s * dt (cx (rl g)) (cx (rl g)) + t * dt (cx (rl g)) (cx (rl (cr b g))) = 0 := by
      simp only [dt, cx]; linear_combination (rl g 0 : ℂ) * k0 + (rl g 1 : ℂ) * k1 + (rl g 2 : ℂ) * k2
    rw [o', mul_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right G
  · have : s * dt (cx (rl g)) (cx (rl (cr b g))) + t * dt (cx (rl (cr b g))) (cx (rl (cr b g))) = 0 := by
      simp only [dt, cx]; linear_combination (rl (cr b g) 0 : ℂ) * k0 + (rl (cr b g) 1 : ℂ) * k1 + (rl (cr b g) 2 : ℂ) * k2
    rw [o', mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_right H

end RaySign
