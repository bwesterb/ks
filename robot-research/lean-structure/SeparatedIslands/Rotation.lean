import SeparatedIslands.Diameter
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # 038d, section 2: a turn below 45 degrees about a common axis is the unique shortest rotation between two frames -/

open scoped InnerProductSpace
open TriangleRules
open FrameRings (lineAngle SameLine IsAxes)
open Real (arccos sin cos pi)

namespace SeparatedIslands

/-- Two unit vectors on one line. -/
lemma line_unit {a b : E} (h : SameLine a b) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ a = s • b := by
  obtain ⟨r, r0, e⟩ := h
  have : r ^ 2 = 1 := by rw [e, norm_smul, ha, mul_one, Real.norm_eq_abs] at hb; rw [← sq_abs, hb]; norm_num
  have h2 := TouchingIslands.sq_eq_one_iff_of_side this
  refine ⟨r, h2, ?_⟩
  rw [e, smul_smul, ← pow_two, this, one_smul]

lemma sl_trans {a b c : E} (h : SameLine a b) (h' : SameLine b c) : SameLine a c := by
  obtain ⟨r, r0, rfl⟩ := h
  obtain ⟨s, s0, rfl⟩ := h'
  exact ⟨s * r, mul_ne_zero s0 r0, by rw [smul_smul]⟩

/-- **The unique shortest turn.**  Two frames `f`, `g` with a common axis `f 0`, `g 0`, the lines of `f 1`, `g 1` at an angle below 45 degrees.  Then among
all rotations of space that take the three lines of `f` to those of `g`, in any order, exactly one has the least angle: it keeps the common axis
(the vector `f 0` itself), takes each axis `f i` to the line of `g i`, and its angle is that of `f 1` and `g 1`. -/
theorem unique_shortest {f g : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g) (h0 : SameLine (f 0) (g 0)) (h1 : lineAngle (f 1) (g 1) < pi / 4) :
    ∃ R₀, TakesFrame f g R₀ ∧ R₀ (f 0) = f 0 ∧ (∀ i, SameLine (R₀ (f i)) (g i)) ∧ rotAngle R₀ = lineAngle (f 1) (g 1) ∧
      ∀ R, TakesFrame f g R → R ≠ R₀ → rotAngle R₀ < rotAngle R := by
  obtain ⟨e, he⟩ := axes_basis hf
  obtain ⟨g', hg'⟩ := axes_basis hg
  have fe : ∀ i, SameLine (f i) (e i) := fun i => by rw [he]; exact sameLine_un (hf.ne_zero i)
  have ge : ∀ i, SameLine (g i) (g' i) := fun i => by rw [hg']; exact sameLine_un (hg.ne_zero i)
  have en : ∀ i, ‖e i‖ = 1 := e.norm_eq_one
  have gn : ∀ i, ‖g' i‖ = 1 := g'.norm_eq_one
  have eo : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j h => e.orthonormal.2 h
  have go : ∀ i j, i ≠ j → ⟪g' i, g' j⟫_ℝ = 0 := fun i j h => g'.orthonormal.2 h
  set c := cos (lineAngle (f 1) (g 1)) with hc
  have pi0 := Real.pi_pos
  have t0 := FrameRings.lineAngle_nonneg (f 1) (g 1)
  have c1 : c ≤ 1 := Real.cos_le_one _
  have cbig : 1 / √2 < c := by
    have : 1 / √2 = cos (pi / 4) := by
      rw [← arccos_c, Real.cos_arccos (by linarith [show (0:ℝ) ≤ 1 / √2 by positivity])
        (by rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 (by norm_num))]
    rw [hc, this]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi t0 (by linarith) h1
  have c0 : 0 < c := lt_trans (by positivity) cbig
  have c2 : 1 / 2 < c ^ 2 := by rw [← half_eq]; exact pow_lt_pow_left₀ cbig (by positivity) (by norm_num)
  -- signs
  have sg : ∀ i, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ⟪e i, s • g' i⟫_ℝ = |⟪e i, g' i⟫_ℝ| := fun i => by
    rcases le_total 0 ⟪e i, g' i⟫_ℝ with k | k
    · exact ⟨1, .inl rfl, by rw [one_smul, abs_of_nonneg k]⟩
    · exact ⟨-1, .inr rfl, by rw [real_inner_smul_right, abs_of_nonpos k]; ring⟩
  choose s hs hs' using sg
  let hv : Fin 3 → E := fun i => s i • g' i
  have hn : ∀ i, ‖hv i‖ = 1 := fun i => by
    change ‖s i • g' i‖ = 1; rw [norm_smul, gn]; rcases hs i with k | k <;> rw [k] <;> simp
  have ho : ∀ i j, i ≠ j → ⟪hv i, hv j⟫_ℝ = 0 := fun i j h => by
    change ⟪s i • g' i, s j • g' j⟫_ℝ = 0; rw [real_inner_smul_left, real_inner_smul_right, go i j h]; ring
  have hl : ∀ i, SameLine (g' i) (hv i) := fun i => ⟨s i, by rcases hs i with k | k <;> rw [k] <;> norm_num, rfl⟩
  have hax : IsAxes hv := ⟨fun i => norm_ne_zero_iff.1 (by rw [hn]; norm_num), ho⟩
  obtain ⟨h, hh⟩ := axes_basis hax
  have hh : ∀ i, h i = hv i := fun i => by rw [hh, StarBases.un, hn, inv_one, one_smul]
  have gh : ∀ i, SameLine (g i) (h i) := fun i => by rw [hh]; exact sl_trans (ge i) (hl i)
  -- the matrix
  have e0 : e 0 = h 0 := by
    obtain ⟨r, hr, k⟩ := line_unit (sl_trans (sl_trans (fe 0).symm h0) (ge 0)) (en 0) (gn 0)
    have h3 := hs' 0
    have g1 : ⟪g' 0, g' 0⟫_ℝ = 1 := self_inner (gn 0)
    rw [k, real_inner_smul_right, real_inner_smul_left, g1] at h3
    rw [hh, k]
    change r • g' 0 = s 0 • g' 0
    congr 1
    rcases hr with rfl | rfl <;> rcases hs 0 with q | q <;> rw [q] at h3 ⊢ <;> norm_num at h3
  have n11 : ⟪e 1, h 1⟫_ℝ = c := by
    rw [hh, hc, lineAngle_congr2 (fe 1) (ge 1) (hf.ne_zero 1) (hg.ne_zero 1), line_lang (en 1) (gn 1), lang,
      Real.cos_arccos (by linarith [abs_nonneg ⟪e 1, g' 1⟫_ℝ]) (abs_le_one (en 1) (gn 1))]
    exact hs' 1
  have p22 : 0 ≤ ⟪e 2, h 2⟫_ℝ := by rw [hh]; change 0 ≤ ⟪e 2, s 2 • g' 2⟫_ℝ; rw [hs' 2]; exact abs_nonneg _
  have z1 : ∀ j, j ≠ 0 → ⟪e 0, h j⟫_ℝ = 0 := fun j hj => by rw [e0]; exact h.orthonormal.2 hj.symm
  have z2 : ∀ j, j ≠ 0 → ⟪e j, h 0⟫_ℝ = 0 := fun j hj => by rw [← e0]; exact eo j 0 hj
  have z0 : ⟪e 0, h 0⟫_ℝ = 1 := by rw [← e0]; exact self_inner (en 0)
  have r1 : ⟪e 1, h 1⟫_ℝ ^ 2 + ⟪e 1, h 2⟫_ℝ ^ 2 = 1 := by
    have := sum_coord h (en 1); rw [Fin.sum_univ_three, z2 1 (by decide)] at this; linarith
  have r2 : ⟪e 1, h 1⟫_ℝ ^ 2 + ⟪e 2, h 1⟫_ℝ ^ 2 = 1 := by
    have := sum_coord e (h.norm_eq_one 1)
    rw [Fin.sum_univ_three, real_inner_comm (e 0), real_inner_comm (e 1), real_inner_comm (e 2), z1 1 (by decide)] at this; linarith
  have r3 : ⟪e 2, h 1⟫_ℝ ^ 2 + ⟪e 2, h 2⟫_ℝ ^ 2 = 1 := by
    have := sum_coord h (en 2); rw [Fin.sum_univ_three, z2 2 (by decide)] at this; linarith
  have r4 : ⟪e 1, h 1⟫_ℝ * ⟪e 2, h 1⟫_ℝ + ⟪e 1, h 2⟫_ℝ * ⟪e 2, h 2⟫_ℝ = 0 := by
    have := sum_mul_coord h (eo 1 2 (by decide)); rw [Fin.sum_univ_three, z2 1 (by decide)] at this; linarith
  have n22 : ⟪e 2, h 2⟫_ℝ = c := by
    rw [n11] at r2
    exact (sq_eq_sq₀ p22 c0.le).1 (by linarith)
  rw [n11] at r1 r2 r4
  rw [n22] at r3 r4
  have n21 : ⟪e 2, h 1⟫_ℝ = -⟪e 1, h 2⟫_ℝ := by
    have : c * (⟪e 2, h 1⟫_ℝ + ⟪e 1, h 2⟫_ℝ) = 0 := by linarith
    rcases mul_eq_zero.1 this with k | k <;> linarith
  -- the off-diagonal entries are smaller than `c`
  have m12 : |⟪e 1, h 2⟫_ℝ| < c := abs_lt_of_sq_lt_sq (by linarith) c0.le
  have m21 : |⟪e 2, h 1⟫_ℝ| < c := by rw [n21, abs_neg]; exact m12
  let R₀ : E ≃ₗᵢ[ℝ] E := e.equiv h (Equiv.refl _)
  have R0 : ∀ i, R₀ (e i) = h i := fun i => by simp [R₀]
  have tr : ∀ R : E ≃ₗᵢ[ℝ] E, LinearMap.trace ℝ E R.toLinearMap = ⟪e 0, R (e 0)⟫_ℝ + ⟪e 1, R (e 1)⟫_ℝ + ⟪e 2, R (e 2)⟫_ℝ := fun R => by
    rw [LinearMap.trace_eq_sum_inner _ e, Fin.sum_univ_three]; rfl
  have t1 : LinearMap.trace ℝ E R₀.toLinearMap = 1 + 2 * c := by rw [tr, R0, R0, R0, z0, n11, n22]; ring
  have a1 : rotAngle R₀ = lineAngle (f 1) (g 1) := by
    rw [rotAngle, t1, show (1 + 2 * c - 1) / 2 = c by ring, hc, Real.arccos_cos t0 (by linarith)]
  have lines : ∀ i, SameLine (R₀ (f i)) (g i) := fun i => by
    obtain ⟨r, r0, k⟩ := (fe i).symm
    rw [k, map_smul, R0]
    exact sl_trans ⟨r⁻¹, inv_ne_zero r0, by rw [smul_smul, inv_mul_cancel₀ r0, one_smul]⟩ (gh i).symm
  have det : LinearMap.det R₀.toLinearMap = 1 := by
    rw [← LinearMap.det_toMatrix e.toBasis, Matrix.det_fin_three]
    have en : ∀ i j, LinearMap.toMatrix e.toBasis e.toBasis R₀.toLinearMap i j = ⟪e i, h j⟫_ℝ := fun i j => by
      rw [LinearMap.toMatrix_apply]
      simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      rw [← R0 j]; rfl
    simp only [en, z0, n11, n22, z1 1 (by decide), z1 2 (by decide), z2 1 (by decide), z2 2 (by decide), n21]
    linarith
  refine ⟨R₀, ⟨det, Equiv.refl _, lines⟩, ?_, lines, a1, fun R hR hne => ?_⟩
  · obtain ⟨r, r0, k⟩ := (fe 0).symm
    rw [k, map_smul, R0, ← e0]
  obtain ⟨-, π, hπ⟩ := hR
  -- `R (e i) = ε i • h (π i)`
  have im : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ R (e i) = ε • h (π i) := fun i => by
    refine line_unit ?_ (by rw [R.norm_map, en]) (h.norm_eq_one _)
    obtain ⟨r, r0, k⟩ := fe i
    refine sl_trans ⟨r⁻¹, inv_ne_zero r0, ?_⟩ (sl_trans (hπ i) (gh _))
    rw [k, map_smul, smul_smul, inv_mul_cancel₀ r0, one_smul]
  choose ε hε hR using im
  have term : ∀ i, ⟪e i, R (e i)⟫_ℝ ≤ |⟪e i, h (π i)⟫_ℝ| := fun i => by
    rw [hR, real_inner_smul_right]
    rcases hε i with k | k <;> rw [k]
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have small : LinearMap.trace ℝ E R.toLinearMap < 1 + 2 * c := by
    rw [tr]
    have i01 : π 0 ≠ π 1 := fun k => absurd (π.injective k) (by decide)
    have i02 : π 0 ≠ π 2 := fun k => absurd (π.injective k) (by decide)
    have i12 : π 1 ≠ π 2 := fun k => absurd (π.injective k) (by decide)
    have T0 := term 0; have T1 := term 1; have T2 := term 2
    have Z1 := z1 1 (by decide); have Z2 := z1 2 (by decide); have Y1 := z2 1 (by decide); have Y2 := z2 2 (by decide)
    have three : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases three (π 0) with p0 | p0 | p0 <;> rcases three (π 1) with p1 | p1 | p1 <;> rcases three (π 2) with p2 | p2 | p2 <;>
      first
      | exact absurd (p0.trans p1.symm) i01
      | exact absurd (p0.trans p2.symm) i02
      | exact absurd (p1.trans p2.symm) i12
      | skip
    · -- the identity: some sign is negative
      have q0 := hR 0; have q1 := hR 1; have q2 := hR 2
      rw [p0] at q0; rw [p1] at q1; rw [p2] at q2
      rw [q0, q1, q2, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, z0, n11, n22]
      by_contra hn
      have all : ε 0 = 1 ∧ ε 1 = 1 ∧ ε 2 = 1 := by
        rcases hε 0 with k0 | k0 <;> rcases hε 1 with k1 | k1 <;> rcases hε 2 with k2 | k2 <;> rw [k0, k1, k2] at hn ⊢ <;>
          first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; linarith)
      refine hne (e.toBasis.ext_linearIsometryEquiv fun i => ?_)
      rw [OrthonormalBasis.coe_toBasis, R0]
      match i with
      | 0 => rw [q0, all.1, one_smul]
      | 1 => rw [q1, all.2.1, one_smul]
      | 2 => rw [q2, all.2.2, one_smul]
    all_goals
      rw [p0] at T0; rw [p1] at T1; rw [p2] at T2
      simp only [z0, n11, n22, Z1, Z2, Y1, Y2, abs_zero, abs_one, abs_of_pos c0] at T0 T1 T2
      linarith
  rw [a1, rotAngle]
  by_cases k : -1 ≤ (LinearMap.trace ℝ E R.toLinearMap - 1) / 2
  · have := Real.arccos_lt_arccos k (show (LinearMap.trace ℝ E R.toLinearMap - 1) / 2 < c by linarith) c1
    rwa [hc, Real.arccos_cos t0 (by linarith)] at this
  · rw [Real.arccos_of_le_neg_one (not_le.1 k).le]; linarith

end SeparatedIslands
