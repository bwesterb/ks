import GapIntegrals.Group
import GapIntegrals.Arcs

/-!
# The chance over the spins for a fixed third axis
-/

open MeasureTheory Set TriangleRules FrameCover
open IndependentHoles (Top Same)
open scoped InnerProductSpace ENNReal
namespace GapIntegrals

/-- The axes of the spin circle. -/
def Ax (α : ℝ) : Set ℝ := {θ | ∃ n : ℤ, θ = α + n * (Real.pi / 2)}

theorem ax_null (α : ℝ) : volume (Ax α) = 0 := by
  have : Ax α = Set.range fun n : ℤ => α + n * (Real.pi / 2) := by ext; simp [Ax, eq_comm]
  rw [this]; exact (Set.countable_range _).measure_zero _

/-- Horizontal coordinates of a unit vector in a turned frame. -/
theorem polar {e : Fin 3 → E} (he : Orthonormal ℝ e) {y : E} (hy : ‖y‖ = 1) : ∃ α, ∀ θ,
    ⟪y, tu θ e 0⟫_ℝ = √(1 - ⟪y, e 2⟫_ℝ ^ 2) * Real.cos (θ - α) ∧ ⟪y, tu θ e 1⟫_ℝ = -(√(1 - ⟪y, e 2⟫_ℝ ^ 2) * Real.sin (θ - α)) := by
  have s := inner_sum he y y
  rw [real_inner_self_eq_norm_sq, hy] at s
  let z : ℂ := ⟨⟪y, e 0⟫_ℝ, ⟪y, e 1⟫_ℝ⟩
  have n : ‖z‖ = √(1 - ⟪y, e 2⟫_ℝ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; congr 1; linarith
  have c := Complex.norm_mul_cos_arg z
  have d := Complex.norm_mul_sin_arg z
  rw [n] at c d
  refine ⟨Complex.arg z, fun θ => ?_⟩
  have e0 : ⟪y, e 0⟫_ℝ = √(1 - ⟪y, e 2⟫_ℝ ^ 2) * Real.cos (Complex.arg z) := c.symm
  have e1 : ⟪y, e 1⟫_ℝ = √(1 - ⟪y, e 2⟫_ℝ ^ 2) * Real.sin (Complex.arg z) := d.symm
  have t0 : tu θ e 0 = Real.cos θ • e 0 + Real.sin θ • e 1 := rfl
  have t1 : tu θ e 1 = -Real.sin θ • e 0 + Real.cos θ • e 1 := rfl
  rw [t0, t1, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, e0, e1,
    Real.cos_sub, Real.sin_sub]
  constructor <;> ring

theorem near_shift {α m θ : ℝ} (h : Near (Real.pi / 4) m (θ - α)) : Near (α + Real.pi / 4) m θ := by
  obtain ⟨n, h⟩ := h; exact ⟨n, by rwa [show θ - (α + Real.pi / 4) - n * (Real.pi / 2) = θ - α - Real.pi / 4 - n * (Real.pi / 2) by ring]⟩

theorem ab_unit {e : Fin 3 → E} {y : E} (hy : ‖y‖ = 1) (i : Fin 3) : ab e y i = |⟪y, e i⟫_ℝ| := by unfold ab; rw [hy, div_one]

theorem tu_two (θ : ℝ) (e : Fin 3 → E) : tu θ e 2 = e 2 := rfl

theorem top_near {e : Fin 3 → E} {y : E} (hy : ‖y‖ = 1) (h1 : ⟪y, e 2⟫_ℝ ^ 2 < 1) {α : ℝ} (hα : ∀ θ,
    ⟪y, tu θ e 0⟫_ℝ = √(1 - ⟪y, e 2⟫_ℝ ^ 2) * Real.cos (θ - α) ∧ ⟪y, tu θ e 1⟫_ℝ = -(√(1 - ⟪y, e 2⟫_ℝ ^ 2) * Real.sin (θ - α)))
    {θ : ℝ} (t : Top (tu θ e) y 2) (a : θ ∉ Ax α) : Near (α + Real.pi / 4) (M |⟪y, e 2⟫_ℝ|) θ := by
  have p0 : 0 < √(1 - ⟪y, e 2⟫_ℝ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have t0 := t 0 (by decide)
  have t1 := t 1 (by decide)
  rw [ab_unit hy, ab_unit hy, tu_two, (hα θ).1, abs_mul, abs_of_pos p0] at t0
  rw [ab_unit hy, ab_unit hy, tu_two, (hα θ).2, abs_neg, abs_mul, abs_of_pos p0] at t1
  refine near_shift (near_M (abs_nonneg _) p0 (by rw [Real.sq_sqrt (by linarith), sq_abs]) t0 t1 fun n hn => a ⟨n, by linarith⟩)

theorem gp_near {e : Fin 3 → E} {y : E} (hy : ‖y‖ = 1) {α : ℝ} (hα : ∀ θ,
    ⟪y, tu θ e 0⟫_ℝ = √(1 - ⟪y, e 2⟫_ℝ ^ 2) * Real.cos (θ - α) ∧ ⟪y, tu θ e 1⟫_ℝ = -(√(1 - ⟪y, e 2⟫_ℝ ^ 2) * Real.sin (θ - α)))
    {θ : ℝ} (t : Gp (ab (tu θ e) y)) : Near (α + Real.pi / 4) (U |⟪y, e 2⟫_ℝ|) θ := by
  have t0 := t 0
  have t1 := t 1
  have t2 := t 2
  rw [ab_unit hy, tu_two, sq_abs] at t2
  have p0 : 0 < √(1 - ⟪y, e 2⟫_ℝ ^ 2) := Real.sqrt_pos.2 (by linarith)
  rw [ab_unit hy, (hα θ).1, abs_mul, abs_of_pos p0] at t0
  rw [ab_unit hy, (hα θ).2, abs_neg, abs_mul, abs_of_pos p0] at t1
  exact near_shift (near_U p0 (by rw [Real.sq_sqrt (by linarith), sq_abs]) (by rw [sq_abs]; linarith) t0 t1)

/-- The centres for two rays of an orthonormal triple. -/
theorem centres' {e : Fin 3 → E} (he : Orthonormal ℝ e) {y z w : E} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hyz : ⟪y, z⟫_ℝ = 0)
    (sum : ⟪y, e 2⟫_ℝ ^ 2 + ⟪z, e 2⟫_ℝ ^ 2 + ⟪w, e 2⟫_ℝ ^ 2 = 1) (w0 : ⟪w, e 2⟫_ℝ ≠ 0) {α β : ℝ}
    (hα : ∀ θ, ⟪y, tu θ e 0⟫_ℝ = √(1 - ⟪y, e 2⟫_ℝ ^ 2) * Real.cos (θ - α) ∧ ⟪y, tu θ e 1⟫_ℝ = -(√(1 - ⟪y, e 2⟫_ℝ ^ 2) * Real.sin (θ - α)))
    (hβ : ∀ θ, ⟪z, tu θ e 0⟫_ℝ = √(1 - ⟪z, e 2⟫_ℝ ^ 2) * Real.cos (θ - β) ∧ ⟪z, tu θ e 1⟫_ℝ = -(√(1 - ⟪z, e 2⟫_ℝ ^ 2) * Real.sin (θ - β))) :
    ∃ k : ℤ, (α + Real.pi / 4) - (β + Real.pi / 4) = Real.arctan (|⟪y, e 2⟫_ℝ| * |⟪z, e 2⟫_ℝ| / |⟪w, e 2⟫_ℝ|) + k * (Real.pi / 2) ∨
      (α + Real.pi / 4) - (β + Real.pi / 4) = -Real.arctan (|⟪y, e 2⟫_ℝ| * |⟪z, e 2⟫_ℝ| / |⟪w, e 2⟫_ℝ|) + k * (Real.pi / 2) := by
  have w2 : 0 < ⟪w, e 2⟫_ℝ ^ 2 := by positivity
  have y1 : 0 < 1 - ⟪y, e 2⟫_ℝ ^ 2 := by nlinarith [sq_nonneg ⟪z, e 2⟫_ℝ]
  have z1 : 0 < 1 - ⟪z, e 2⟫_ℝ ^ 2 := by nlinarith [sq_nonneg ⟪y, e 2⟫_ℝ]
  have d := inner_sum (tu_on 0 he) y z
  rw [hyz, tu_two, (hα 0).1, (hα 0).2, (hβ 0).1, (hβ 0).2] at d
  rw [show (α + Real.pi / 4) - (β + Real.pi / 4) = α - β by ring]
  refine centres w0 (Real.sqrt_pos.2 y1) (Real.sqrt_pos.2 z1) (Real.sq_sqrt y1.le) (Real.sq_sqrt z1.le) sum ?_
  have c : Real.cos (α - β) = Real.cos (0 - α) * Real.cos (0 - β) + Real.sin (0 - α) * Real.sin (0 - β) := by
    rw [← Real.cos_sub, ← Real.cos_neg]; congr 1; ring
  rw [c]; linarith

theorem null_add {S N : Set ℝ} {A B : Set ℝ} (h : ∀ θ ∈ S, θ ∉ A → θ ∉ B → θ ∈ N) (hA : volume A = 0) (hB : volume B = 0) (W : Set ℝ) :
    volume (S ∩ W) ≤ volume (N ∩ W) := by
  have sub : S ∩ W ⊆ (N ∩ W) ∪ (A ∪ B) := fun θ hθ => by
    by_cases a : θ ∈ A
    · exact Or.inr (Or.inl a)
    by_cases b : θ ∈ B
    · exact Or.inr (Or.inr b)
    exact Or.inl ⟨h θ hθ.1 a b, hθ.2⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [measure_union_null hA hB, add_zero]

theorem gamma_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.arctan x ∧ Real.arctan x ≤ Real.pi / 2 :=
  ⟨Real.arctan_nonneg.2 hx, (Real.arctan_lt_pi_div_two x).le⟩

variable {e : Fin 3 → E} {u v w : E}

/-- Both rays have their largest coordinate at the third axis. -/
theorem spin_both (he : Orthonormal ℝ e) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (sum : ⟪u, e 2⟫_ℝ ^ 2 + ⟪v, e 2⟫_ℝ ^ 2 + ⟪w, e 2⟫_ℝ ^ 2 = 1) (w0 : ⟪w, e 2⟫_ℝ ≠ 0) :
    volume ({θ | Top (tu θ e) u 2 ∧ Top (tu θ e) v 2} ∩ Ioc 0 (Real.pi / 2)) ≤
      ENNReal.ofReal (H |⟪u, e 2⟫_ℝ| |⟪v, e 2⟫_ℝ| |⟪w, e 2⟫_ℝ|) := by
  have w2 : 0 < ⟪w, e 2⟫_ℝ ^ 2 := by positivity
  obtain ⟨α, hα⟩ := polar he hu
  obtain ⟨β, hβ⟩ := polar he hv
  refine (null_add (N := {θ | Near (α + Real.pi / 4) (M |⟪u, e 2⟫_ℝ|) θ ∧ Near (β + Real.pi / 4) (M |⟪v, e 2⟫_ℝ|) θ}) (fun θ hθ a b => ?_)
    (ax_null α) (ax_null β) _).trans ?_
  · exact ⟨top_near hu (by nlinarith [sq_nonneg ⟪v, e 2⟫_ℝ]) hα hθ.1 a, top_near hv (by nlinarith [sq_nonneg ⟪u, e 2⟫_ℝ]) hβ hθ.2 b⟩
  · obtain ⟨g0, g1⟩ := gamma_bounds (x := |⟪u, e 2⟫_ℝ| * |⟪v, e 2⟫_ℝ| / |⟪w, e 2⟫_ℝ|) (by positivity)
    exact two_arcs (M_bounds _).2 (M_bounds _).2 g0 g1 (centres' he hu hv huv sum w0 hα hβ)

/-- Only the second ray is tested. -/
theorem spin_one (he : Orthonormal ℝ e) (hv : ‖v‖ = 1) (h1 : ⟪v, e 2⟫_ℝ ^ 2 < 1) :
    volume ({θ | Top (tu θ e) u 2 ∧ Top (tu θ e) v 2} ∩ Ioc 0 (Real.pi / 2)) ≤ ENNReal.ofReal (2 * M |⟪v, e 2⟫_ℝ|) := by
  obtain ⟨β, hβ⟩ := polar he hv
  exact (null_add (N := {θ | Near (β + Real.pi / 4) (M |⟪v, e 2⟫_ℝ|) θ}) (fun θ hθ a b => top_near hv h1 hβ hθ.2 a)
    (ax_null β) (ax_null β) _).trans (one_arc (M_bounds _).2 (M_bounds _).1)

theorem third (t : Top e u 2) (he : Orthonormal ℝ e) (hu : ‖u‖ = 1) : 1 < 3 * ⟪u, e 2⟫_ℝ ^ 2 := by
  have s := inner_sum he u u
  rw [real_inner_self_eq_norm_sq, hu] at s
  have t0 := t 0 (by decide)
  have t1 := t 1 (by decide)
  rw [ab_unit hu, ab_unit hu] at t0 t1
  have := sq_lt_sq.2 t0
  have := sq_lt_sq.2 t1
  nlinarith

/-- The flagged conflict: `v` has its largest coordinate at the third axis and all coordinates of `w` are small. -/
theorem spin_flag (he : Orthonormal ℝ e) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0)
    (sum : ⟪u, e 2⟫_ℝ ^ 2 + ⟪v, e 2⟫_ℝ ^ 2 + ⟪w, e 2⟫_ℝ ^ 2 = 1) (u0 : ⟪u, e 2⟫_ℝ ≠ 0) (le : |⟪v, e 2⟫_ℝ| ≤ |⟪u, e 2⟫_ℝ|) :
    volume ({θ | (Top (tu θ e) u 2 ∧ Top (tu θ e) v 2) ∧ Gp (ab (tu θ e) w)} ∩ Ioc 0 (Real.pi / 2)) ≤
      if 3 * |⟪w, e 2⟫_ℝ| ^ 2 < 1 then
        ENNReal.ofReal (L (U |⟪w, e 2⟫_ℝ|) (M |⟪v, e 2⟫_ℝ|) (Real.arctan (|⟪w, e 2⟫_ℝ| * (|⟪v, e 2⟫_ℝ| / |⟪u, e 2⟫_ℝ|)))) else 0 := by
  have T := Real.pi_pos
  split_ifs with h3
  swap
  · refine le_of_eq ?_
    rw [show {θ | (Top (tu θ e) u 2 ∧ Top (tu θ e) v 2) ∧ Gp (ab (tu θ e) w)} = ∅ from ?_, empty_inter, measure_empty]
    refine eq_empty_of_forall_notMem fun θ hθ => h3 ?_
    have a := third hθ.1.1 (tu_on θ he) hu
    have b := third hθ.1.2 (tu_on θ he) hv
    rw [tu_two] at a b
    rw [sq_abs]; linarith
  rw [sq_abs] at h3
  obtain ⟨α, hα⟩ := polar he hw
  obtain ⟨β, hβ⟩ := polar he hv
  have u2 : 0 < ⟪u, e 2⟫_ℝ ^ 2 := by positivity
  have ua : 0 < |⟪u, e 2⟫_ℝ| := abs_pos.2 u0
  have hwv : ⟪w, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hvw
  have C := centres' he hw hv hwv (w := u) (by linarith) u0 hα hβ
  rw [mul_div_assoc] at C
  set x := |⟪w, e 2⟫_ℝ| * (|⟪v, e 2⟫_ℝ| / |⟪u, e 2⟫_ℝ|) with hx
  have x0 : 0 ≤ x := by positivity
  have s3 : |⟪w, e 2⟫_ℝ| ≤ (√3)⁻¹ := by
    refine Real.abs_le_sqrt (y := 1 / 3) (by linarith) |>.trans (le_of_eq ?_)
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
  have x1 : x ≤ (√3)⁻¹ := by
    have : |⟪v, e 2⟫_ℝ| / |⟪u, e 2⟫_ℝ| ≤ 1 := (div_le_one ua).2 le
    calc x ≤ |⟪w, e 2⟫_ℝ| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact s3
  have g6 : Real.arctan x ≤ Real.pi / 6 := by rw [← Real.arctan_inv_sqrt_three]; exact Real.arctan_strictMono.monotone x1
  obtain ⟨g0, g1⟩ := gamma_bounds x0
  have U6 : U |⟪w, e 2⟫_ℝ| ≤ Real.pi / 12 := by
    have : Real.pi / 6 ≤ Real.arctan √(1 - 2 * |⟪w, e 2⟫_ℝ| ^ 2) := by
      rw [← Real.arctan_inv_sqrt_three]
      refine Real.arctan_strictMono.monotone (Real.le_sqrt_of_sq_le ?_)
      rw [inv_pow, Real.sq_sqrt (by norm_num), sq_abs]; linarith
    unfold U; linarith
  refine (null_add (N := {θ | Near (α + Real.pi / 4) (U |⟪w, e 2⟫_ℝ|) θ ∧ Near (β + Real.pi / 4) (M |⟪v, e 2⟫_ℝ|) θ}) (fun θ hθ a b => ?_)
    (ax_null β) (ax_null β) _).trans ?_
  · exact ⟨gp_near hw hα hθ.2, top_near hv (by nlinarith [sq_nonneg ⟪w, e 2⟫_ℝ]) hβ hθ.1.2 a⟩
  · refine (two_arcs (by linarith) (M_bounds _).2 g0 g1 C).trans (le_of_eq ?_)
    have z : L (U |⟪w, e 2⟫_ℝ|) (M |⟪v, e 2⟫_ℝ|) (Real.pi / 2 - Real.arctan x) = 0 := by
      unfold L
      refine max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
      have := (M_bounds |⟪v, e 2⟫_ℝ|).2
      linarith
    rw [z, add_zero]

end GapIntegrals
