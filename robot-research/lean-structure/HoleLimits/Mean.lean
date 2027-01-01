import HoleLimits.Arc
import HoleLimits.Circle
import FrameCover.Exists

/-!
# The chance that a ray is erased (062d §§1-2)
-/

open MeasureTheory Finset TriangleRules FrameCover
open scoped InnerProductSpace ENNReal
namespace HoleLimits

/-- The coordinates of `y` in the frame `e`. -/
noncomputable def coo (e : Fin 3 → E) (y : E) : Fin 3 → ℝ := fun i => ⟪y, e i⟫_ℝ

/-- **The averaged cost of a gap `a`** (radians): the mean of `min(a, L)/π`, where `L = ell p` is
the length of the erasing arc and `p` is uniform in the unit ball (so its ray is uniform). -/
noncomputable def Q (a : ℝ) : ℝ :=
  (∫ p in Metric.ball (0 : E) 1, min a (ell fun i => p i)) / (volume.real (Metric.ball (0 : E) 1) * Real.pi)

/-! ### Simple facts -/

theorem mx_smul (c : Fin 3 → ℝ) (k : ℝ) : mx (fun i => k * c i) = |k| * mx c :=
  mx_perm (Equiv.refl _) (abs_nonneg k) fun i => abs_mul _ _
theorem nn_smul (c : Fin 3 → ℝ) (k : ℝ) : nn (fun i => k * c i) = |k| * nn c :=
  nn_perm (Equiv.refl _) fun i => abs_mul _ _
theorem lo_smul (c : Fin 3 → ℝ) (k : ℝ) : lo (fun i => k * c i) = |k| * lo c := by
  simp only [lo, abs_mul, mul_min_of_nonneg _ _ (abs_nonneg k)]

theorem ell_smul (c : Fin 3 → ℝ) {k : ℝ} (hk : k ≠ 0) : ell (fun i => k * c i) = ell c := by
  have := (abs_pos.2 hk).ne'
  unfold ell
  rw [mx_smul, nn_smul, lo_smul, mul_div_mul_left _ _ this,
    show |k| * nn c - |k| * lo c - |k| * mx c = |k| * (nn c - lo c - mx c) by ring,
    mul_div_mul_left _ _ this]

theorem ell_abs (c : Fin 3 → ℝ) : ell (fun i => |c i|) = ell c := by
  simp [ell, mx, lo, nn]

theorem ell_ab (e : Fin 3 → E) {u : E} (hu : u ≠ 0) : ell (ab e u) = ell (coo e u) := by
  have h : ab e u = fun i => ‖u‖⁻¹ * |coo e u i| := by
    ext i; unfold ab coo; rw [div_eq_inv_mul]
  rw [h, ell_smul (fun i => |coo e u i|) (inv_ne_zero (norm_ne_zero_iff.2 hu)), ell_abs]

theorem beats_smul {y x : Fin 3 → ℝ} {k : ℝ} (hk : k ≠ 0) :
    Beats (fun i => k * y i) x ↔ Beats y x := by
  have hp := abs_pos.2 hk
  unfold Beats
  rw [mx_smul, nn_smul]
  constructor
  · rintro ⟨⟨i, h1, h2⟩, h3⟩
    rw [abs_mul] at h2
    refine ⟨⟨i, h1, mul_left_cancel₀ hp.ne' h2⟩, le_of_mul_le_mul_left ?_ hp⟩; linarith
  · rintro ⟨⟨i, h1, h2⟩, h3⟩
    refine ⟨⟨i, h1, by rw [abs_mul, h2]⟩, ?_⟩
    have := mul_le_mul_of_nonneg_left h3 hp.le; linarith

theorem meas_mx : Measurable mx := by unfold mx; fun_prop
theorem meas_lo : Measurable lo := by unfold lo; fun_prop
theorem meas_nn : Measurable nn := by unfold nn; fun_prop

theorem meas_ell : Measurable ell := by
  have h : Measurable fun z : ℝ × ℝ => ellpq z.1 z.2 := by
    unfold ellpq
    refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) ?_ measurable_const
    exact Real.measurable_arctan.comp (by fun_prop)
  exact h.comp ((meas_lo.div meas_mx).prodMk (((meas_nn.sub meas_lo).sub meas_mx).div meas_mx))

theorem meas_beats : MeasurableSet {z : (Fin 3 → ℝ) × (Fin 3 → ℝ) | Beats z.1 z.2} := by
  have h1 : Measurable fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => mx z.1 := meas_mx.comp measurable_fst
  have h2 : Measurable fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => mx z.2 := meas_mx.comp measurable_snd
  have h3 : Measurable fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => nn z.1 := meas_nn.comp measurable_fst
  have h4 : Measurable fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => nn z.2 := meas_nn.comp measurable_snd
  have : {z : (Fin 3 → ℝ) × (Fin 3 → ℝ) | Beats z.1 z.2} =
      (⋃ i, {z | |z.2 i| = mx z.2} ∩ {z | |z.1 i| = mx z.1}) ∩
        {z | nn z.1 * mx z.2 ≤ nn z.2 * mx z.1} := by
    ext z; simp [Beats]
  rw [this]
  refine (MeasurableSet.iUnion fun i => ?_).inter (measurableSet_le (h3.mul h2) (h4.mul h1))
  exact (measurableSet_eq_fun (by fun_prop) h2).inter (measurableSet_eq_fun (by fun_prop) h1)

theorem ell_bounds (c : Fin 3 → ℝ) : ell c ≤ Real.pi := by
  unfold ell ellpq; simp only; split_ifs
  · linarith [Real.arctan_lt_pi_div_two ((min 1 ((((nn c - lo c - mx c) / mx c) * (lo c / mx c +
      (nn c - lo c - mx c) / mx c) - 1) / ((nn c - lo c - mx c) / mx c - lo c / mx c)) -
      (1 - (nn c - lo c - mx c) / mx c) / (lo c / mx c)) * √(1 + (lo c / mx c) ^ 2 +
      ((nn c - lo c - mx c) / mx c) ^ 2) / ((nn c - lo c - mx c) / mx c * (1 + min 1 ((((nn c - lo c
      - mx c) / mx c) * (lo c / mx c + (nn c - lo c - mx c) / mx c) - 1) / ((nn c - lo c - mx c) /
      mx c - lo c / mx c)) * ((1 - (nn c - lo c - mx c) / mx c) / (lo c / mx c))) + 1 - lo c / mx c
      * min 1 ((((nn c - lo c - mx c) / mx c) * (lo c / mx c + (nn c - lo c - mx c) / mx c) - 1) /
      ((nn c - lo c - mx c) / mx c - lo c / mx c)))), Real.pi_pos]
  · exact Real.pi_pos.le

theorem ell_nonneg {c : Fin 3 → ℝ} (h : Gen c) : 0 ≤ ell c := by
  obtain ⟨F, G, -⟩ := arc h
  obtain ⟨σ, h1, h2⟩ := sort3 h
  have hall : ∀ i, |c (σ 0)| ≤ |c i| ∧ |c i| ≤ |c (σ 2)| := by
    intro i
    obtain ⟨j, rfl⟩ := σ.surjective i
    fin_cases j
    · exact ⟨le_rfl, (h1.trans h2).le⟩
    · exact ⟨h1.le, h2.le⟩
    · exact ⟨(h1.trans h2).le, le_rfl⟩
  have e1 := mx_eq fun i => (hall i).2
  have e2 := lo_eq fun i => (hall i).1
  have e3 : nn c = |c (σ 0)| + |c (σ 1)| + |c (σ 2)| := by
    rw [nn_eq, ← Equiv.sum_comp σ, Fin.sum_univ_three]
  have h0 : 0 < |c (σ 0)| := abs_pos.2 (h.1 _)
  have hi := h0.trans (h1.trans h2)
  unfold ell; rw [e1, e2, e3]
  have : |c (σ 0)| + |c (σ 1)| + |c (σ 2)| - |c (σ 0)| - |c (σ 2)| = |c (σ 1)| := by ring
  rw [this]
  exact ellpq_nonneg _ _ (div_pos h0 hi) (div_pos (h0.trans h1) hi) ((div_le_one hi).2 h2.le)
    ((div_le_one hi).2 (h1.trans h2).le)

/-! ### The arc, as angles in the plane perpendicular to `x` -/

/-- An orthonormal frame `f, g, h` with `h` on the ray of `x`. -/
structure Axis (x f g h : E) : Prop where
  on : Orthonormal ℝ ![f, g, h]
  hx : ∃ k : ℝ, k ≠ 0 ∧ x = k • h

theorem Axis.expand {x f g h : E} (H : Axis x f g h) (u w : E) :
    ⟪u, w⟫_ℝ = ⟪u, f⟫_ℝ * ⟪w, f⟫_ℝ + ⟪u, g⟫_ℝ * ⟪w, g⟫_ℝ + ⟪u, h⟫_ℝ * ⟪w, h⟫_ℝ :=
  inner_sum H.on u w

theorem Axis.perp {x f g h : E} (H : Axis x f g h) {y : E} (hy : ⟪x, y⟫_ℝ = 0) : ⟪y, h⟫_ℝ = 0 := by
  obtain ⟨k, hk, rfl⟩ := H.hx
  rw [real_inner_smul_left] at hy
  rw [real_inner_comm]; exact (mul_eq_zero.1 hy).resolve_left hk

/-- The point at angle `β`. -/
noncomputable def pt (f g : E) (β : ℝ) : E := Real.cos β • f + Real.sin β • g

theorem Axis.facts {x f g h : E} (H : Axis x f g h) : ⟪f, f⟫_ℝ = 1 ∧ ⟪g, g⟫_ℝ = 1 ∧ ⟪h, h⟫_ℝ = 1 ∧
    ⟪f, g⟫_ℝ = 0 ∧ ⟪f, h⟫_ℝ = 0 ∧ ⟪g, h⟫_ℝ = 0 := by
  have := orthonormal_iff_ite.1 H.on
  exact ⟨by simpa using this 0 0, by simpa using this 1 1, by simpa using this 2 2,
    by simpa using this 0 1, by simpa using this 0 2, by simpa using this 1 2⟩

theorem arc_angles {e : Fin 3 → E} (he : Orthonormal ℝ e) {x f g h : E} (H : Axis x f g h)
    (hG : Gen (coo e x)) : ∃ α : Cir, ∀ β : ℝ, Beats (coo e (pt f g β)) (coo e x) →
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ ell (coo e x) ∧ (β : Cir) = α + s := by
  obtain ⟨F, G, f1, f2, f3, f4, f5, f6⟩ := arc hG
  obtain ⟨ff, gg, hh, fg, fh, gh⟩ := H.facts
  let F' : E := ∑ i, F i • e i
  let G' : E := ∑ i, G i • e i
  have cF : ∀ (F : Fin 3 → ℝ) i, ⟪∑ i, F i • e i, e i⟫_ℝ = F i := fun F i => by
    have := he.inner_left_fintype F i
    simpa using this
  have ip : ∀ (F : Fin 3 → ℝ) (y : E), ⟪y, ∑ i, F i • e i⟫_ℝ = ds (coo e y) F := by
    intro F y
    rw [inner_sum he, cF, cF, cF, ds, Fin.sum_univ_three]; rfl
  have ii : ∀ F G : Fin 3 → ℝ, ⟪∑ i, F i • e i, ∑ i, G i • e i⟫_ℝ = ds F G := by
    intro F G
    rw [ip]; congr 1; ext i; exact cF F i
  have xF : ⟪F', h⟫_ℝ = 0 := H.perp (by rw [ip]; exact f4)
  have xG : ⟪G', h⟫_ℝ = 0 := H.perp (by rw [ip]; exact f5)
  set a := ⟪F', f⟫_ℝ with ha
  set b := ⟪F', g⟫_ℝ with hb
  set c := ⟪G', f⟫_ℝ with hc
  set d := ⟪G', g⟫_ℝ with hd
  have ea : a = ds (coo e f) F := by rw [ha, real_inner_comm]; exact ip F f
  have eb : b = ds (coo e g) F := by rw [hb, real_inner_comm]; exact ip F g
  have ec : c = ds (coo e f) G := by rw [hc, real_inner_comm]; exact ip G f
  have ed : d = ds (coo e g) G := by rw [hd, real_inner_comm]; exact ip G g
  have n1 : a * a + b * b = 1 := by
    have := H.expand F' F'; rw [ii, f1, xF] at this; linarith
  have n2 : c * c + d * d = 1 := by
    have := H.expand G' G'; rw [ii, f2, xG] at this; linarith
  have n3 : a * c + b * d = 0 := by
    have := H.expand F' G'; rw [ii, f3, xF, xG] at this; linarith
  -- the angle of `F'`
  obtain ⟨θ, c1, s1⟩ : ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
    refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
    · have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, n1, Real.sqrt_one]
      have h0 : (⟨a, b⟩ : ℂ) ≠ 0 := by rintro h; rw [h] at hn; simp at hn
      rw [Complex.cos_arg h0, hn, div_one]
    · have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, n1, Real.sqrt_one]
      rw [Complex.sin_arg, hn, div_one]
  have key : ∀ β, Beats (coo e (pt f g β)) (coo e x) → ∃ ψ, 0 ≤ ψ ∧ ψ ≤ ell (coo e x) ∧
      ∃ r : ℝ, Real.cos β = r * (Real.cos ψ * a + Real.sin ψ * c) ∧
        Real.sin β = r * (Real.cos ψ * b + Real.sin ψ * d) := by
    intro β hβ
    have hp : ⟪x, pt f g β⟫_ℝ = 0 := by
      obtain ⟨k, hk, rfl⟩ := H.hx
      unfold pt
      rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm, fh, real_inner_comm, gh]; ring
    obtain ⟨ψ, h1, h2, r, hr⟩ := f6 _ (by
      rw [← hp, inner_sum he, ds, Fin.sum_univ_three]; rfl) hβ
    refine ⟨ψ, h1, h2, r, ?_, ?_⟩
    · have : Real.cos β = ⟪pt f g β, f⟫_ℝ := by
        unfold pt
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ff, real_inner_comm f g, fg]
        ring
      rw [this, inner_sum he]
      have e1 : ∀ i, ⟪pt f g β, e i⟫_ℝ = r * (Real.cos ψ * F i + Real.sin ψ * G i) := hr
      rw [e1, e1, e1, ea, ec, ds, ds, Fin.sum_univ_three, Fin.sum_univ_three]
      unfold coo; ring
    · have : Real.sin β = ⟪pt f g β, g⟫_ℝ := by
        unfold pt
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, gg, fg]; ring
      rw [this, inner_sum he]
      have e1 : ∀ i, ⟪pt f g β, e i⟫_ℝ = r * (Real.cos ψ * F i + Real.sin ψ * G i) := hr
      rw [e1, e1, e1, eb, ed, ds, ds, Fin.sum_univ_three, Fin.sum_univ_three]
      unfold coo; ring
  have hδ : (a * d - b * c) ^ 2 = 1 := by
    have : (a * d - b * c) ^ 2 = (a * a + b * b) * (c * c + d * d) - (a * c + b * d) ^ 2 := by ring
    rw [this, n1, n2, n3]; norm_num
  have e3 : c = -(a * d - b * c) * b := by linear_combination (-c) * n1 + a * n3
  have e4 : d = (a * d - b * c) * a := by linear_combination (-d) * n1 + b * n3
  have dir : ∀ β γ r : ℝ, Real.cos β = r * Real.cos γ → Real.sin β = r * Real.sin γ →
      (β : Cir) = γ := by
    intro β γ r h1 h2
    have : Real.sin (β - γ) = 0 := by rw [Real.sin_sub, h1, h2]; ring
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 this
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by rw [← hk, zsmul_eq_mul]⟩
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans hδ) with h | h
  · refine ⟨(θ : Cir), fun β hβ => ?_⟩
    obtain ⟨ψ, h1, h2, r, h3, h4⟩ := key β hβ
    rw [h] at e3 e4
    refine ⟨ψ, h1, h2, ?_⟩
    rw [← AddCircle.coe_add]
    refine dir β _ r ?_ ?_
    · rw [h3, e3, Real.cos_add, c1, s1]; ring
    · rw [h4, e4, Real.sin_add, c1, s1]; ring
  · refine ⟨((θ - ell (coo e x) : ℝ) : Cir), fun β hβ => ?_⟩
    obtain ⟨ψ, h1, h2, r, h3, h4⟩ := key β hβ
    rw [h] at e3 e4
    refine ⟨ell (coo e x) - ψ, by linarith, by linarith, ?_⟩
    rw [← AddCircle.coe_add, show θ - ell (coo e x) + (ell (coo e x) - ψ) = θ - ψ by ring]
    refine dir β _ r ?_ ?_
    · rw [h3, e3, Real.cos_sub, c1, s1]; ring
    · rw [h4, e4, Real.sin_sub, c1, s1]; ring

end HoleLimits
