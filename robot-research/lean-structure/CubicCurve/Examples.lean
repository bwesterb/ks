import CubicCurve.Main

/-!
# Controls

* `xyz_petersen` etc.: the cubic `x y z` has ten special directions forming a Petersen graph, so the
  hypotheses of 067e can be met.
* `boundary_needed`: with equal weights there is a zero frame none of whose rays is strictly inside
  the curve, and two perpendicular rays on the curve.  So the choice on the curve is needed.
* `zero_needed`: an orthogonal basis with `E(fgh) ≠ 0` that contains no selected ray.
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace CubicCurve.Examples

/-! ### The cubic `x y z` -/

/-- The polarised cubic `x y z`. -/
def xyz (x y z : E) : ℝ :=
  x 0 * (y 1 * z 2 + y 2 * z 1) + x 1 * (y 0 * z 2 + y 2 * z 0) + x 2 * (y 0 * z 1 + y 1 * z 0)

theorem xyz_cubic : IsCubic xyz where
  add x x' y z := by simp [xyz]; ring
  smul t x y z := by simp [xyz]; ring
  swap x y z := by simp only [xyz]; ring
  swap' x y z := by simp only [xyz]; ring

theorem xyz_harmonic : IsHarmonic xyz := by
  intro z
  simp [xyz, Fin.sum_univ_three]

theorem xyz_ne_zero : ∃ x y z, xyz x y z ≠ 0 :=
  ⟨!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], by simp [xyz]⟩

/-- The four body diagonals and the six face diagonals. -/
def tenZ (S : Finset (Fin 5)) : Fin 3 → ℤ :=
  if S = {0, 1} then ![1, 1, 1] else if S = {0, 2} then ![1, -1, -1] else
  if S = {0, 3} then ![-1, 1, -1] else if S = {0, 4} then ![-1, -1, 1] else
  if S = {1, 2} then ![0, 1, 1] else if S = {1, 3} then ![1, 0, 1] else
  if S = {1, 4} then ![1, 1, 0] else if S = {2, 3} then ![1, -1, 0] else
  if S = {2, 4} then ![1, 0, -1] else ![0, 1, -1]

noncomputable def ten (S : Finset (Fin 5)) : E := !₂[(tenZ S 0 : ℝ), (tenZ S 1 : ℝ), (tenZ S 2 : ℝ)]

theorem tenZ_check : ∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 5)),
    ∀ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 5)),
    (tenZ S 0 * tenZ T 0 + tenZ S 1 * tenZ T 1 + tenZ S 2 * tenZ T 2 = 0 ↔ Disjoint S T) := by
  decide +kernel

theorem mem2 {S : Finset (Fin 5)} (h : S.card = 2) :
    S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 5)) :=
  Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, h⟩

theorem xyz_petersen : IsPetersen ten := by
  intro S T hS hT
  rw [← tenZ_check S (mem2 hS) T (mem2 hT), ip]
  simp only [ten]
  simp
  norm_cast

theorem tenZ_cases : ∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 5)),
    tenZ S = ![1, 1, 1] ∨ tenZ S = ![1, -1, -1] ∨ tenZ S = ![-1, 1, -1] ∨ tenZ S = ![-1, -1, 1] ∨
    tenZ S = ![0, 1, 1] ∨ tenZ S = ![1, 0, 1] ∨ tenZ S = ![1, 1, 0] ∨ tenZ S = ![1, -1, 0] ∨
    tenZ S = ![1, 0, -1] ∨ tenZ S = ![0, 1, -1] := by
  decide +kernel

theorem xyz_special (S : Finset (Fin 5)) (hS : S.card = 2) : Special xyz (ten S) := by
  intro y z h1 h2 h3
  rw [ip] at h1 h2 h3
  simp only [ten, xyz] at *
  rcases tenZ_cases S (mem2 hS) with e | e | e | e | e | e | e | e | e | e <;> rw [e] at h1 h2 ⊢ <;>
    simp at h1 h2 ⊢
  · have a : y 0 = -y 1 - y 2 := by linarith
    have b : z 0 = -z 1 - z 2 := by linarith
    rw [a, b] at h3 ⊢; linarith
  · have a : y 0 = y 1 + y 2 := by linarith
    have b : z 0 = z 1 + z 2 := by linarith
    rw [a, b] at h3 ⊢; linarith
  · have a : y 1 = y 0 + y 2 := by linarith
    have b : z 1 = z 0 + z 2 := by linarith
    rw [a, b] at h3 ⊢; linarith
  · have a : y 2 = y 0 + y 1 := by linarith
    have b : z 2 = z 0 + z 1 := by linarith
    rw [a, b] at h3 ⊢; linarith
  · have a : y 1 = -y 2 := by linarith
    have b : z 1 = -z 2 := by linarith
    rw [a, b]; ring
  · have a : y 0 = -y 2 := by linarith
    have b : z 0 = -z 2 := by linarith
    rw [a, b]; ring
  · have a : y 0 = -y 1 := by linarith
    have b : z 0 = -z 1 := by linarith
    rw [a, b]; ring
  · have a : y 0 = y 1 := by linarith
    have b : z 0 = z 1 := by linarith
    rw [a, b]; ring
  · have a : y 0 = y 2 := by linarith
    have b : z 0 = z 2 := by linarith
    rw [a, b]; ring
  · have a : y 1 = y 2 := by linarith
    have b : z 1 = z 2 := by linarith
    rw [a, b]; ring

/-- The hypotheses of `weights_of_petersen` and `not_ks` can be met. -/
theorem hypotheses_met : ∃ (C : E → E → E → ℝ) (v : Finset (Fin 5) → E), IsCubic C ∧ IsHarmonic C ∧
    (∃ x y z, C x y z ≠ 0) ∧ IsPetersen v ∧ ∀ S : Finset (Fin 5), S.card = 2 → Special C (v S) :=
  ⟨xyz, ten, xyz_cubic, xyz_harmonic, xyz_ne_zero, xyz_petersen, xyz_special⟩

/-! ### Equal weights -/

/-- Four equal weights. -/
noncomputable def quarter : Fin 4 → ℝ := fun _ => 1 / 4

theorem quarter_weight : IsWeight quarter :=
  ⟨fun _ => by norm_num [quarter], by norm_num [quarter]⟩

noncomputable def F : Fin 4 → ℝ := ![2, 0, -1 - Real.sqrt 3, -1 + Real.sqrt 3]
noncomputable def G : Fin 4 → ℝ := ![2, 0, -1 + Real.sqrt 3, -1 - Real.sqrt 3]
def K : Fin 4 → ℝ := ![1, -3, 1, 1]

theorem s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem s3_bounds : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  have := s3
  have h := Real.sqrt_nonneg 3
  constructor <;> nlinarith

theorem isolates_F : Isolates 0 F := by
  have := s3_bounds
  refine ⟨by norm_num [F], fun i hi => ?_⟩
  fin_cases i
  · exact absurd rfl hi
  · norm_num [F]
  · simp [F]; linarith
  · simp [F]; linarith

theorem FG (i : Fin 4) : (F i - 1) * (G i - 1) = 1 := by
  have := s3
  fin_cases i <;> simp [F, G] <;> nlinarith

theorem partner_F : partner F = G := by
  funext i
  have : F i - 1 ≠ 0 := left_ne_zero_of_mul (by rw [FG i]; exact one_ne_zero)
  rw [partner, div_eq_iff this]
  linarith [FG i]

theorem mean_F : mean quarter F = 0 := by simp [mean, quarter, F, Fin.sum_univ_four]; ring
theorem mean_G : mean quarter G = 0 := by simp [mean, quarter, G, Fin.sum_univ_four]; ring

theorem boundary_F : Boundary quarter 0 F := by
  refine ⟨isolates_F, ?_, by rw [partner_F, mean_G]⟩
  have b := s3_bounds
  have e : Real.log |F 2 - 1| + Real.log |F 3 - 1| = 0 := by
    have e2 : |F 2 - 1| = 2 + Real.sqrt 3 := by
      rw [abs_of_neg] <;> simp [F] <;> linarith
    have e3 : |F 3 - 1| = 2 - Real.sqrt 3 := by
      rw [abs_of_neg] <;> simp [F] <;> linarith
    rw [e2, e3, ← Real.log_mul (by linarith) (by linarith)]
    have : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by nlinarith [s3]
    rw [this, Real.log_one]
  have e0 : |F 0 - 1| = 1 := by norm_num [F]
  have e1 : |F 1 - 1| = 1 := by norm_num [F]
  rw [potential, Fin.sum_univ_four, e0, e1, Real.log_one]
  simp only [quarter]
  linarith

theorem base_FGK : IsBase quarter F G K := by
  have := s3
  refine ⟨⟨fun e => ?_, fun e => ?_, fun e => ?_⟩, ⟨mean_F, mean_G, ?_⟩, ?_, ?_, ?_⟩
  · simpa [F] using congrFun e 0
  · simpa [G] using congrFun e 0
  · simpa [K] using congrFun e 0
  all_goals simp [mean, quarter, F, G, K, Fin.sum_univ_four]
  all_goals nlinarith

theorem zero_FGK : mean quarter (F * G * K) = 0 := by
  have := s3
  simp [mean, quarter, F, G, K, Fin.sum_univ_four]
  nlinarith

/-- **The choice on the curve is needed**: `F, G, K` is a zero frame, `F` and `G` lie on the curve,
and no ray of the frame lies strictly inside. -/
theorem boundary_needed : IsBase quarter F G K ∧ mean quarter (F * G * K) = 0 ∧
    OnCurve quarter 0 F ∧ OnCurve quarter 0 G ∧
    ¬Inside quarter 0 F ∧ ¬Inside quarter 0 G ∧ ¬Inside quarter 0 K := by
  have oF : OnCurve quarter 0 F := ⟨1, by rw [one_smul]; exact boundary_F⟩
  have oG : OnCurve quarter 0 G :=
    ⟨1, by rw [one_smul, ← partner_F]; exact (boundary_F.partner mean_F).1⟩
  refine ⟨base_FGK, zero_FGK, oF, oG, fun h => h.not_onCurve quarter_weight mean_F oF,
    fun h => h.not_onCurve quarter_weight mean_G oG, ?_⟩
  rintro ⟨t, ⟨h1, h2⟩, -⟩
  have := h2 2 (by decide)
  simp [K] at h1 this
  linarith

/-- **`E(fgh) = 0` is needed**: an orthogonal basis without a selected ray. -/
theorem zero_needed : ∃ f g h : Fin 4 → ℝ, IsBase quarter f g h ∧ mean quarter (f * g * h) ≠ 0 ∧
    ¬Selected quarter 0 f ∧ ¬Selected quarter 0 g ∧ ¬Selected quarter 0 h := by
  have no : ∀ (f : Fin 4 → ℝ) (i : Fin 4), i ≠ 0 → f i = f 0 → ¬Selected quarter 0 f := by
    intro f i hi e
    have : ∀ t : ℝ, ¬Isolates 0 (t • f) := by
      rintro t ⟨h1, h2⟩
      have := h2 i hi
      simp only [Pi.smul_apply, smul_eq_mul, e] at h1 this
      linarith
    rintro (⟨t, h, -⟩ | ⟨t, h, -⟩)
    · exact this t h
    · exact this t h.isolates
  refine ⟨![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1], ⟨⟨fun e => ?_, fun e => ?_, fun e => ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, no _ 1 (by decide) (by simp), no _ 2 (by decide) (by simp),
    no _ 3 (by decide) (by simp)⟩
  · simpa using congrFun e 0
  · simpa using congrFun e 0
  · simpa using congrFun e 0
  all_goals simp [mean, quarter, Fin.sum_univ_four]
  all_goals norm_num

end CubicCurve.Examples
