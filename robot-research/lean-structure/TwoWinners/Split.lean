import TwoWinners.Statement
import WeightedWinners.Single

/-! # One end of a contact; the constants of 026 give a first price -/

open MeasureTheory Set
open scoped InnerProductSpace
open TriangleRules (E)

namespace TwoWinners

open Polygon (Frame)
open WeightedWinners (One)
open PatternRule (dir)

theorem measurable_Win (a m n : E) : MeasurableSet (Win a m n) := by
  unfold Win; rw [ofPred_and]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

/-- Both ends: `J` is a set where exactly one of the two rays wins and is weaker than the other. -/
theorem split_price {a m n b m' n' : E} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) {J : Set E}
    (mJ : MeasurableSet J) (hJ : J ⊆ One a m n b 1 ∪ One b m' n' a 1) (dJ : Disjoint J (Win a m n ∩ Win b m' n')) :
    dir.real (Win a m n ∩ Win b m' n') + dir.real J ≤ dir.real (One a m n b 1) + dir.real (One b m' n' a 1) := by
  have ne : ∀ v : E, ‖v‖ = 1 → v ≠ 0 := fun v h => by rintro rfl; simp at h
  have tie : dir.real {p | TakeOver.share p a = TakeOver.share p b} = 0 := by
    unfold Measure.real
    rw [TakeOver.dir_ac (TakeOver.ties_null (ne a na) (ne b nb) ab)]; rfl
  rw [← measureReal_union dJ.symm mJ]
  have sub : (Win a m n ∩ Win b m' n') ∪ J ⊆
      (One a m n b 1 ∪ One b m' n' a 1) ∪ {p | TakeOver.share p a = TakeOver.share p b} := by
    rintro p (⟨h1, h2⟩ | h)
    · rcases lt_trichotomy (⟪p, a⟫_ℝ ^ 2) (⟪p, b⟫_ℝ ^ 2) with h | h | h
      · exact Or.inl (Or.inl ⟨h1.1, h1.2, by rwa [one_pow, one_mul]⟩)
      · right; simpa [TakeOver.share, na, nb] using h
      · exact Or.inl (Or.inr ⟨h2.1, h2.2, by rwa [one_pow, one_mul]⟩)
    · exact Or.inl (hJ h)
  calc _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by rw [tie, add_zero]; exact measureReal_union_le _ _

/-- A unit vector orthogonal to `a`, in the frame `a, m, n`. -/
theorem in_frame {a m n b : E} (h : Frame a m n) (nb : ‖b‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) :
    b = ⟪b, m⟫_ℝ • m + ⟪b, n⟫_ℝ • n ∧ ⟪b, m⟫_ℝ ^ 2 + ⟪b, n⟫_ℝ ^ 2 = 1 := by
  have h1 := h.norm_sq b
  rw [nb, real_inner_comm, ab] at h1
  refine ⟨?_, by linarith⟩
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, h.norm_sq]
  have mm := Polygon.inner_self_one h.nb
  have nn := Polygon.inner_self_one h.nc
  have ma : ⟪m, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
  have na : ⟪n, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have nm : ⟪n, m⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, mm, nn, ma, na, nm, h.bc, ba]
  ring

/-- **A first price**, from 026: `A = 0.0155525`, `K = 0.00588`. -/
theorem price_weak : ContactPrice (155525 / 10 ^ 7) (58800 / 10 ^ 7) := by
  intro a m n b m' n' h h' ab
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  obtain ⟨e1, s1⟩ := in_frame h h'.na ab
  obtain ⟨e2, s2⟩ := in_frame h' h.na ba
  have h1 := WeightedWinners.sh_one h WeightedWinners.single_one s1
  have h2 := WeightedWinners.sh_one h' WeightedWinners.single_one s2
  rw [← e1] at h1
  rw [← e2] at h2
  have := split_price (m := m) (n := n) (m' := m') (n' := n') h.na h'.na ab MeasurableSet.empty (empty_subset _)
    (empty_disjoint _)
  rw [measureReal_empty] at this
  linarith

end TwoWinners
