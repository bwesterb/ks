import StarsApart.Realise
import StarsApart.Nine

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace StarsApart.Examples

open StarsApart

/-- **The hypotheses can be met, with infinitely many bases**: all bases of space through exactly one of two lines `X`, `Y` form two stars. -/
theorem met {X Y : Line} (h : X ≠ Y) : Stars vec X Y {t | IsBase vec t ∧ (X ∈ t ∨ Y ∈ t) ∧ ¬(X ∈ t ∧ Y ∈ t)} :=
  ⟨rays_all, h, fun _ h => h.1, fun _ h => h.2.1, fun _ h => h.2.2⟩

/-- **Every order `m` occurs, for every pair of rays that are not at a right angle** (section 2): two disjoint stars of `m` bases each and a ray `f` outside
them that cannot be selected with `X = Y = 0`, while (1) holds for this `m`. -/
theorem every_order {X Y : Line} (hXY : X ≠ Y) (hn : ⟪vec X, vec Y⟫_ℝ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (f : Line) (TX TY : Finset (Finset Line)), f ≠ X ∧ f ≠ Y ∧ TX.card = m ∧ TY.card = m ∧ (∀ t ∈ TX, IsBase vec t ∧ X ∈ t) ∧
      (∀ t ∈ TY, IsBase vec t ∧ Y ∈ t) ∧ (∀ s ∈ TX, ∀ t ∈ TY, Disjoint s t) ∧ (∀ t ∈ TX, f ∉ t) ∧ (∀ t ∈ TY, f ∉ t) ∧
      ¬CanSelect vec ((TX : Set (Finset Line)) ∪ TY) X Y f ∧ ⟪vec f, chain (vec X) (vec Y) (vec f) (2 * m - 1)⟫_ℝ = 0 := by
  have x0 : vec X ≠ 0 := X.rep_nonzero
  have y0 : vec Y ≠ 0 := Y.rep_nonzero
  obtain ⟨H, U, W, A⟩ := exists_axes x0 y0 (ray_ne rays_all hXY)
  have p1 := A.lt_one x0 y0 (ray_ne rays_all hXY)
  have p0 : 0 < ⟪U, W⟫_ℝ := by
    rw [A.cos x0 y0]; have := norm_pos_iff.2 x0; have := norm_pos_iff.2 y0; have := abs_pos.2 hn; positivity
  set p := ⟪U, W⟫_ℝ with hp
  let c := Real.sqrt (p ^ (2 * m - 1))
  have hc : c ^ 2 = p ^ (2 * m - 1) := Real.sq_sqrt (pow_pos p0 _).le
  have c0 : c ≠ 0 := (Real.sqrt_pos.2 (pow_pos p0 _)).ne'
  have q0 : 1 - p ≠ 0 := by linarith
  let v : E := c • H + (1 - p)⁻¹ • U - (1 - p)⁻¹ • W
  have UU : ⟪U, U⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, A.nU]; norm_num
  have WW : ⟪W, W⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, A.nW]; norm_num
  have HH : ⟪H, H⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, A.nH]; norm_num
  have WU : ⟪W, U⟫_ℝ = p := by rw [real_inner_comm]
  have vH : ⟪v, H⟫_ℝ = c := by simp only [v, inner_add_left, inner_sub_left, real_inner_smul_left, HH, A.UH, A.WH]; ring
  have vU : ⟪v, U⟫_ℝ = 1 := by simp only [v, inner_add_left, inner_sub_left, real_inner_smul_left, sy A.UH, UU, WU]; field_simp; ring
  have vW : ⟪v, W⟫_ℝ = -1 := by simp only [v, inner_add_left, inner_sub_left, real_inner_smul_left, sy A.WH, WW, ← hp]; field_simp; ring
  have v0 : v ≠ 0 := fun h => c0 (by rw [← vH, h, inner_zero_left])
  obtain ⟨r, r0, hr⟩ := vec_mk v0
  set f : Line := Projectivization.mk ℝ v v0
  have fH : ⟪vec f, H⟫_ℝ = r * c := by rw [hr, real_inner_smul_left, vH]
  have fX : f ≠ X := by intro h; rw [h, A.XH] at fH; exact mul_ne_zero r0 c0 fH.symm
  have fY : f ≠ Y := by intro h; rw [h, A.YH] at fH; exact mul_ne_zero r0 c0 fH.symm
  have e : ⟪vec f, H⟫_ℝ ^ 2 + ⟪U, W⟫_ℝ ^ (2 * m - 1) * (⟪vec f, U⟫_ℝ * ⟪vec f, W⟫_ℝ) = 0 := by
    rw [fH, hr, real_inner_smul_left, real_inner_smul_left, vU, vW, ← hp]; linear_combination r ^ 2 * hc
  obtain ⟨TX, TY, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := realised hXY fX fY A p0 hm e
  exact ⟨f, TX, TY, fX, fY, h1, h2, h3, h4, h5, h6, h7, h8, by rw [equation x0 y0 A hm]; exact e⟩

/-! ### A base through both centres is not allowed -/

/-- `X`, `Y`, their common perpendicular, and two rays halfway between `X` and `Y`. -/
noncomputable def five : Fin 5 → E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 1, 0], !₂[1, -1, 0]]

theorem five_rays : IsRays five := by
  constructor
  · intro i h
    have h0 := congrArg (fun z : E => z 0) h
    have h1 := congrArg (fun z : E => z 1) h
    have h2 := congrArg (fun z : E => z 2) h
    fin_cases i <;> simp [five] at h0 h1 h2
  · intro i j n r h
    have h0 := congrArg (fun z : E => z 0) h
    have h1 := congrArg (fun z : E => z 1) h
    have h2 := congrArg (fun z : E => z 2) h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl n | (simp [five] at h0 h1 h2 <;> first | done | linarith)

/-- **`notBoth` is needed.**  One base `{X, Y, H}` through both centres: the rays `f = (1,1,0)`, `g = (1,-1,0)` have the same angle (90 degrees) as `X`, `Y`,
and neither can be selected with `X = Y = 0`. -/
theorem both_centres : IsRays five ∧ IsBase five {0, 1, 2} ∧ rayAngle (five 0) (five 1) ≤ rayAngle (five 3) (five 4) ∧
    ¬CanSelect five {{0, 1, 2}} 0 1 3 ∧ ¬CanSelect five {{0, 1, 2}} 0 1 4 := by
  have o : ∀ i j : Fin 5, ⟪five i, five j⟫_ℝ = five i 0 * five j 0 + five i 1 * five j 1 + five i 2 * five j 2 := fun i j => inner_eq _ _
  have no : ∀ f : Fin 5, ⟪five f, five 2⟫_ℝ = 0 → ¬CanSelect five {{0, 1, 2}} 0 1 f := by
    rintro f hf ⟨c, nr, h1, h2, h3, h4⟩
    obtain ⟨a, ha, hc⟩ := h4 _ rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact h2 hc
    · exact h3 hc
    · exact nr f h1 2 hc (by rintro rfl; exact five_rays.ne_zero _ (inner_self_eq_zero.1 hf)) hf
  refine ⟨five_rays, ?_, ?_, no 3 (by rw [o]; simp [five]), no 4 (by rw [o]; simp [five])⟩
  · refine SimpleGraph.is3Clique_iff.2 ⟨0, 1, 2, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, rfl⟩ <;> rw [o] <;> simp [five]
  · rw [rayAngle_orth (u := five 0) (by rw [o]; simp [five]), rayAngle_orth (u := five 3) (by rw [o]; simp [five])]

end StarsApart.Examples
