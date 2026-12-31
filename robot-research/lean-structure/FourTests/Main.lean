import FourTests.Sharp
import FourTests.Helly
import FourTests.Rays
import FourTests.Poles

/-! # Main theorems (085b).  Statements: `Statement.lean`. -/

open Matrix

namespace FourTests

/-- **One frame passes exactly if an average of frames passes** (1 ⇔ 2). -/
theorem one_frame : OneFrame := oneFrame
/-- The lemma of section 1. -/
theorem exposed_face : ExposedFace := exposedFace
/-- The maximiser of the sum of logarithms is unique and is a frame. -/
theorem log_maximiser : LogMaximiser := logMaximiser
/-- The convex test by positive semidefinite matrices. -/
theorem convex_test : ConvexTest := convexTest
/-- Certificates for averages, any thresholds. -/
theorem failure_averages : FailureAverages := failureAverages
/-- Certificates for frames, thresholds in `[c, 1)`. -/
theorem failure_frames : FailureFrames := failureFrames
/-- Four tests suffice whenever a frame has all scores above `c`; no homology. -/
theorem four_from_45 : FourFrom45 := fourFrom45
/-- Four tests suffice, assuming the case of thresholds exactly `c`. -/
theorem four_suffice (H : FourAt45) : FourSuffice := fourSuffice_of H
/-- That case is all that is missing. -/
theorem four_at_45_iff : FourAt45 ↔ FourSuffice := fourAt45_iff
/-- Ten tests suffice, without hypothesis. -/
theorem ten_suffice : TenSuffice := tenSuffice
/-- Signs and determinant. -/
theorem unoriented_rays : Unoriented := unoriented
/-- Inequality (6). -/
theorem scalar_test : ScalarTest := scalarTest
/-- Four is best possible. -/
theorem four_needed : FourNeeded := fourNeeded
/-- Below 45 degrees both conclusions fail together. -/
theorem below_fails : BelowFails := belowFails

/-- A failure on a sublist gives a certificate with weights on the sublist only. -/
theorem short_certificate {ι : Type} [Fintype ι] {T : ι → Test} (hT : ∀ j, (T j).Good) {J : Finset ι} (h : ¬ ∃ R ∈ SO3, ∀ j ∈ J, (T j).t < (T j).score R) :
    ∃ p, Certificate T p ∧ ∀ j ∉ J, p j = 0 := by
  classical
  obtain ⟨p, hp⟩ := (failureFrames J (fun j => T j) (fun j => hT j)).1 (fun ⟨R, hR, hp⟩ => h ⟨R, hR, fun j hj => hp ⟨j, hj⟩⟩)
  obtain ⟨h0, h1, h2⟩ := (certificate_iff _ _).1 hp
  let q : ι → ℝ := fun j => if hj : j ∈ J then p ⟨j, hj⟩ else 0
  have s : ∀ f : ι → ℝ, ∑ j, q j * f j = ∑ j : J, p j * f j := fun f => by
    rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by simp [q, hj]), ← Finset.sum_coe_sort J]
    exact Finset.sum_congr rfl fun j _ => by simp [q]
  refine ⟨q, (certificate_iff _ _).2 ⟨fun j => ?_, ?_, fun R hR => ?_⟩, fun j hj => by simp [q, hj]⟩
  · by_cases hj : j ∈ J <;> simp [q, hj, h0]
  · have := s (fun _ => 1); simp only [mul_one] at this; rw [this, h1]
  · rw [s, s]; exact h2 R hR

/-- **A failure has a certificate with at most four nonzero weights**, assuming `FourAt45`. -/
theorem certificate_four (H : FourAt45) {ι : Type} [Fintype ι] {T : ι → Test} (hT : ∀ j, (T j).Good) (h : ¬ ∃ R ∈ SO3, Passes T R) :
    ∃ J : Finset ι, J.card ≤ 4 ∧ ∃ p, Certificate T p ∧ ∀ j ∉ J, p j = 0 := by
  by_contra hn; push Not at hn
  refine h (four_suffice H ι T hT fun J hJ => ?_)
  by_contra hJ'
  obtain ⟨p, hp, h0⟩ := short_certificate hT hJ'
  obtain ⟨j, hj, hj'⟩ := hn J hJ p hp
  exact hj' (h0 j hj)

/-- Without the hypothesis: at most ten nonzero weights. -/
theorem certificate_ten {ι : Type} [Fintype ι] {T : ι → Test} (hT : ∀ j, (T j).Good) (h : ¬ ∃ R ∈ SO3, Passes T R) :
    ∃ J : Finset ι, J.card ≤ 10 ∧ ∃ p, Certificate T p ∧ ∀ j ∉ J, p j = 0 := by
  by_contra hn; push Not at hn
  refine h (ten_suffice ι T hT fun J hJ => ?_)
  by_contra hJ'
  obtain ⟨p, hp, h0⟩ := short_certificate hT hJ'
  obtain ⟨j, hj, hj'⟩ := hn J hJ p hp
  exact hj' (h0 j hj)

/-- **A frame of good poles (085) exists exactly if an average of frames fits three classes that miss at most one base each.** -/
theorem good_frame_iff {V : Type} [Fintype V] {x : V → TriangleRules.E} {T : Finset (Finset V)} (hx : ∀ v, x v ≠ 0)
    (hU : ∀ p : TriangleRules.E, p ≠ 0 → (OneMistake.failing T (OneMistake.cap x p)).Nonempty) : (∃ p, ThreePoles.GoodFrame x T p) ↔ AverageFrame x T := goodFrame_iff hx hU

end FourTests
