import FlexibleEighteen.Colour
import Mathlib.Algebra.QuadraticAlgebra.Defs

/-! # Section 2: the curve of placements.  Exact arithmetic in `ℚ(√211)` at `t = 5/4`, then continuity -/

open scoped InnerProductSpace Topology
open TriangleRules ThreeSquares Filter QuadraticAlgebra
open SevenAndThree (RealRays)
open RigidFifteen (cosSq_inner cosSq_copy)

namespace FlexibleEighteen

/-! ### The table over any ring -/

theorem map_tab {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (x y z : R) (i : Fin 18) (k : Fin 3) : g (tab x y z i k) = tab (g x) (g y) (g z) i k := by
  fin_cases i <;> fin_cases k <;> simp [tab]

theorem cont_tab {x y z : ℝ → ℝ} {a : ℝ} (hx : ContinuousAt x a) (hy : ContinuousAt y a) (hz : ContinuousAt z a) (i : Fin 18) (k : Fin 3) : ContinuousAt (fun t => tab (x t) (y t) (z t) i k) a := by
  fin_cases i <;> fin_cases k <;> simp [tab] <;> fun_prop

/-- **All 32 edge products vanish** as soon as `y = x/(x+1)` and equation (1) hold: thirty identically, `13 14` is `-y(xy - x + y)` and `7 8` is `x` times the bracket of the text. -/
theorem edge_form {R : Type} [CommRing R] (x y z : R) (h1 : x * y - x + y = 0) (h2 : (x - 1) ^ 2 + y * (x ^ 2 - x + 1) * z ^ 2 + x * y * z = 0) :
    ∀ e ∈ edges18, form x y (tab x y z (Fin.ofNat 18 e.1)) (tab x y z (Fin.ofNat 18 e.2)) = 0 := by
  simp only [edges18, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, forall_const, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [form, tab, Fin.ofNat] <;> first | ring1 | linear_combination (-y) * h1 | linear_combination x * h2

theorem form_comm {R : Type} [CommRing R] (x y : R) (u v : Fin 3 → R) : form x y u v = form x y v u := by unfold form; ring

theorem adj_form {R : Type} [CommRing R] (x y z : R) (h1 : x * y - x + y = 0) (h2 : (x - 1) ^ 2 + y * (x ^ 2 - x + 1) * z ^ 2 + x * y * z = 0) (i j : Fin 18) (h : graph18.Adj i j) :
    form x y (tab x y z i) (tab x y z j) = 0 := by
  have r : ∀ i : Fin 18, Fin.ofNat 18 i.val = i := by decide
  rcases h.2 with m | m
  · have := edge_form x y z h1 h2 _ m
    rwa [r, r] at this
  · have := edge_form x y z h1 h2 _ m
    rw [r, r] at this
    rw [form_comm]; exact this

/-! ### The point `x = 4/5` in `ℚ(√211)` -/

/-- `ℚ(√211)`: pairs `a + b√211` of rationals. -/
abbrev Qw := QuadraticAlgebra ℚ 211 0

/-- `x = 4/5`, `y = 4/9`, `z = (-20 + √211)/42`. -/
def x0 : Qw := ⟨4/5, 0⟩
def y0 : Qw := ⟨4/9, 0⟩
def z0 : Qw := ⟨-20/42, 1/42⟩

/-- **At `x = 4/5`: the right angles are exactly the 32 edges, and no two rays are parallel** (exact arithmetic in `ℚ(√211)`, by the kernel). -/
theorem check0 : ∀ i j : Fin 18, i ≠ j → ((form x0 y0 (tab x0 y0 z0 i) (tab x0 y0 z0 j) = 0) ↔ graph18.Adj i j) ∧
    form x0 y0 (tab x0 y0 z0 i) (tab x0 y0 z0 j) ^ 2 ≠ form x0 y0 (tab x0 y0 z0 i) (tab x0 y0 z0 i) * form x0 y0 (tab x0 y0 z0 j) (tab x0 y0 z0 j) := by decide +kernel

theorem sq211 : √(211 : ℝ) * √211 = 211 := Real.mul_self_sqrt (by norm_num)

/-- The real value of `a + b√211`. -/
noncomputable def phi : Qw →+* ℝ where
  toFun p := p.re + p.im * √211
  map_one' := by simp
  map_zero' := by simp
  map_add' p q := by simp only [re_add, im_add]; push_cast; ring
  map_mul' p q := by simp only [re_mul, im_mul]; push_cast; linear_combination (-(p.im : ℝ) * q.im) * sq211

theorem phi_apply (p : Qw) : phi p = p.re + p.im * √211 := rfl

theorem phi_eq_zero {p : Qw} (h : phi p = 0) : p = 0 := by
  rw [phi_apply] at h
  have irr : Irrational (√(211 : ℝ)) := by
    have := Nat.Prime.irrational_sqrt (p := 211) (by norm_num); simpa using this
  by_cases hb : p.im = 0
  · have ha : p.re = 0 := by rw [hb] at h; simpa using h
    exact QuadraticAlgebra.ext (by simpa using ha) (by simpa using hb)
  · exfalso
    have hb' : (p.im : ℝ) ≠ 0 := by exact_mod_cast hb
    refine irr ⟨-p.re / p.im, ?_⟩
    push_cast; field_simp; linarith

/-! ### The real functions -/

/-- The inner product of the rays `i` and `j` at the parameter `t`. -/
noncomputable def F (t : ℝ) (i j : Fin 18) : ℝ := form (xOf t) (yOf t) (tab (xOf t) (yOf t) (zOf t) i) (tab (xOf t) (yOf t) (zOf t) j)

theorem inner_rays {t : ℝ} (ht : 0 < t) (i j : Fin 18) : ⟪rays t i, rays t j⟫_ℝ = F t i j := by
  have hx : √(xOf t) * √(xOf t) = xOf t := Real.mul_self_sqrt (by unfold xOf; positivity)
  have hy : √(yOf t) * √(yOf t) = yOf t := Real.mul_self_sqrt (by unfold yOf; positivity)
  rw [inner_eq]
  simp [rays, F, form]
  linear_combination (tab (xOf t) (yOf t) (zOf t) i 0 * tab (xOf t) (yOf t) (zOf t) j 0) * hx + (tab (xOf t) (yOf t) (zOf t) i 1 * tab (xOf t) (yOf t) (zOf t) j 1) * hy

theorem f_at : f (5 / 4) = 211 / 256 := by norm_num [f]

theorem sqrt_f_at : √(f (5 / 4)) = √211 / 16 := by
  rw [f_at, show (211 / 256 : ℝ) = 211 / 16 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

theorem x_at : xOf (5 / 4) = phi x0 := by simp [xOf, phi_apply, x0]
theorem y_at : yOf (5 / 4) = phi y0 := by simp [yOf, phi_apply, y0]; norm_num
theorem z_at : zOf (5 / 4) = phi z0 := by rw [zOf, sqrt_f_at]; simp [phi_apply, z0]; ring

theorem F_at (i j : Fin 18) : F (5 / 4) i j = phi (form x0 y0 (tab x0 y0 z0 i) (tab x0 y0 z0 j)) := by
  simp only [F, form, map_add, map_mul, map_tab, x_at, y_at, z_at]

theorem q_pos (t : ℝ) : 0 < 1 - t + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]

theorem cont_x {a : ℝ} (ha : 0 < a) : ContinuousAt xOf a := by unfold xOf; exact continuousAt_const.div continuousAt_id ha.ne'
theorem cont_y {a : ℝ} (ha : 0 < a) : ContinuousAt yOf a := by unfold yOf; exact continuousAt_const.div (by fun_prop) (by positivity)
theorem cont_f : Continuous f := by unfold f; fun_prop
theorem cont_z (a : ℝ) : ContinuousAt zOf a := by
  unfold zOf
  exact (cont_f.continuousAt.sqrt.sub continuousAt_id).div (by fun_prop) (by have := q_pos a; positivity)

theorem cont_F {a : ℝ} (ha : 0 < a) (i j : Fin 18) : ContinuousAt (fun t => F t i j) a := by
  have T := fun i k => cont_tab (cont_x ha) (cont_y ha) (cont_z a) i k
  simp only [F, form]
  exact ((((cont_x ha).mul (T i 0)).mul (T j 0)).add (((cont_y ha).mul (T i 1)).mul (T j 1))).add ((T i 2).mul (T j 2))

/-! ### The strict conditions -/

/-- **The strict conditions at `t`**: `t > 0`, `f(t) > 0`, every pair that is no edge has a nonzero product, and no two rays are parallel (Cauchy–Schwarz is strict). -/
def Good (t : ℝ) : Prop := 0 < t ∧ 0 < f t ∧ ∀ i j : Fin 18, i ≠ j → (¬graph18.Adj i j → F t i j ≠ 0) ∧ F t i j ^ 2 ≠ F t i i * F t j j

theorem good_at : Good (5 / 4) := by
  refine ⟨by norm_num, by rw [f_at]; norm_num, fun i j hij => ?_⟩
  obtain ⟨c1, c2⟩ := check0 i j hij
  simp only [F_at]
  refine ⟨fun na e => na (c1.1 (phi_eq_zero e)), fun e => c2 ?_⟩
  exact sub_eq_zero.1 (phi_eq_zero (by rw [map_sub, map_pow, map_mul, e, sub_self]))

theorem good_eventually : ∀ᶠ t in 𝓝 (5 / 4 : ℝ), Good t := by
  have h := good_at
  have ha : (0 : ℝ) < 5 / 4 := by norm_num
  refine (lt_mem_nhds ha).and ((cont_f.continuousAt.eventually (lt_mem_nhds h.2.1)).and ?_)
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun t k => absurd hij k
  have EA : ∀ᶠ t in 𝓝 (5 / 4 : ℝ), ¬graph18.Adj i j → F t i j ≠ 0 := by
    by_cases adj : graph18.Adj i j
    · exact Eventually.of_forall fun t na => absurd adj na
    · exact ((cont_F ha i j).eventually_ne ((h.2.2 i j hij).1 adj)).mono fun t k _ => k
  have EB : ∀ᶠ t in 𝓝 (5 / 4 : ℝ), F t i j ^ 2 - F t i i * F t j j ≠ 0 :=
    (((cont_F ha i j).pow 2).sub ((cont_F ha i i).mul (cont_F ha j j))).eventually_ne (sub_ne_zero.2 (h.2.2 i j hij).2)
  exact (EA.and EB).mono fun t k _ => ⟨k.1, sub_ne_zero.1 k.2⟩

/-- **The strict conditions hold on an open interval about `t = 5/4`** (that is `x = 4/5`). -/
theorem good_nhds : ∃ ε > 0, ∀ t : ℝ, |t - 5 / 4| < ε → Good t := by
  obtain ⟨ε, ε0, h⟩ := Metric.eventually_nhds_iff.1 good_eventually
  exact ⟨ε, ε0, fun t ht => h (by rwa [Real.dist_eq])⟩

/-! ### What they give -/

theorem rel1 {t : ℝ} (ht : 0 < t) : xOf t * yOf t - xOf t + yOf t = 0 := by unfold xOf yOf; field_simp; ring

/-- **Equation (1)**, from `v² = f(t)`. -/
theorem rel2 {t : ℝ} (ht : 0 < t) (hf : 0 ≤ f t) : (xOf t - 1) ^ 2 + yOf t * (xOf t ^ 2 - xOf t + 1) * zOf t ^ 2 + xOf t * yOf t * zOf t = 0 := by
  have hv : √(f t) ^ 2 = t ^ 2 - 4 * (1 + t ^ 3) * (1 - t) ^ 2 := Real.sq_sqrt hf
  have q := q_pos t
  have key : ((xOf t - 1) ^ 2 + yOf t * (xOf t ^ 2 - xOf t + 1) * zOf t ^ 2 + xOf t * yOf t * zOf t) * (4 * (1 - t + t ^ 2) * t ^ 2 * (1 + t)) =
      √(f t) ^ 2 - (t ^ 2 - 4 * (1 + t ^ 3) * (1 - t) ^ 2) := by
    unfold xOf yOf zOf; field_simp; ring
  rw [hv, sub_self] at key
  exact (mul_eq_zero.1 key).resolve_right (by positivity)

theorem good_orth {t : ℝ} (h : Good t) : orthGraph (rays t) = graph18 := by
  ext i j
  rw [orthGraph_adj, inner_rays h.1]
  constructor
  · rintro ⟨hij, e⟩; by_contra na; exact (h.2.2 i j hij).1 na e
  · intro adj; exact ⟨adj.ne, adj_form _ _ _ (rel1 h.1) (rel2 h.1 h.2.1.le) i j adj⟩

theorem good_rays {t : ℝ} (h : Good t) : RealRays (rays t) := by
  have ne : ∀ i j : Fin 18, i ≠ j → ⟪rays t i, rays t j⟫_ℝ ^ 2 ≠ ⟪rays t i, rays t i⟫_ℝ * ⟪rays t j, rays t j⟫_ℝ := fun i j hij => by
    simp only [inner_rays h.1]; exact (h.2.2 i j hij).2
  refine ⟨fun v e => ?_, fun v w hvw r e => ?_⟩
  · obtain ⟨w, hw⟩ := exists_ne v
    exact ne v w hw.symm (by rw [e]; simp)
  · exact ne v w hvw (by rw [e, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left]; ring)

/-- **The squared cosine between 9 and 1 is `x/(1+x) = 1/(1+t)`.** -/
theorem cos_nine_one {t : ℝ} (ht : 0 < t) : cosSq (rays t 9) (rays t 1) = 1 / (1 + t) := by
  rw [cosSq_inner, inner_rays ht, inner_rays ht, inner_rays ht]
  simp [F, form, tab, xOf]
  field_simp

/-- Different parameters give different shapes. -/
theorem shape_ne {t s : ℝ} (ht : Good t) (hs : Good s) (h : SameShape (rays t) (rays s)) : t = s := by
  obtain ⟨U, hU⟩ := h
  choose r hr using hU
  have r0 : ∀ i, r i ≠ 0 := fun i k => (good_rays ht).1 i (by rw [hr, k, zero_smul])
  have e := cos_nine_one ht.1
  rw [hr 9, hr 1, cosSq_copy U (r0 9) (r0 1), cos_nine_one hs.1] at e
  have := ht.1; have := hs.1
  field_simp at e
  linarith

theorem vec3 (a b c : ℝ) : (!₂[a, b, c] : E) = a • (!₂[1, 0, 0] : E) + b • (!₂[0, 1, 0] : E) + c • (!₂[0, 0, 1] : E) := by
  ext k; fin_cases k <;> simp

theorem cont_rays {a : ℝ} (ha : 0 < a) (i : Fin 18) : ContinuousAt (fun t => rays t i) a := by
  have T := fun k => cont_tab (cont_x ha) (cont_y ha) (cont_z a) i k
  have e : (fun t => rays t i) = fun t => (√(xOf t) * tab (xOf t) (yOf t) (zOf t) i 0) • (!₂[1, 0, 0] : E) + (√(yOf t) * tab (xOf t) (yOf t) (zOf t) i 1) • (!₂[0, 1, 0] : E) +
      (tab (xOf t) (yOf t) (zOf t) i 2) • (!₂[0, 0, 1] : E) := by funext t; rw [rays, vec3]
  rw [e]
  exact ((((cont_x ha).sqrt.mul (T 0)).smul continuousAt_const).add (((cont_y ha).sqrt.mul (T 1)).smul continuousAt_const)).add ((T 2).smul continuousAt_const)

end FlexibleEighteen
