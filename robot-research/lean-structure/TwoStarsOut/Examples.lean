import TwoStarsOut.General
import TwoStarsOut.Main
import BowTies.Examples

/-!
# Controls

* `structure_exists`: the hypotheses of the theorem can be met: 29 rays with whole coordinates, two disjoint
  stars and five loose bases.
* `four_attained`: four bases that saturate one star; so "at most four" cannot be improved.
* `joint_exists`: the case 1/2, 1/3, 1/6 occurs: a base with a right angle to its half-turn and one to its
  quarter-turn; so for lists that need not be full the last part of the proof is needed.
All finite checks are `decide +kernel` on whole numbers.
-/

open scoped InnerProductSpace

namespace TwoStarsOut.Examples

open TriangleRules NoFourfold

set_option maxRecDepth 4000
open BowTies.Examples (vec idot Z3 isRays inner_vec)

lemma adj_iff {n : ℕ} {l : Fin n → Z3} {i j : Fin n} :
    (orthGraph fun i => vec (l i)).Adj i j ↔ i ≠ j ∧ idot (l i) (l j) = 0 := by
  rw [orthGraph_adj, inner_vec, Int.cast_eq_zero]

/-- A list of triples of numbers as a list of bases. -/
def bases {n k : ℕ} (b : Fin k → Fin 3 → Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.image fun i => Finset.univ.image (b i)

lemma clique {n k : ℕ} {l : Fin n → Z3} {b : Fin k → Fin 3 → Fin n}
    (h : ∀ i, b i 0 ≠ b i 1 ∧ b i 0 ≠ b i 2 ∧ b i 1 ≠ b i 2 ∧ idot (l (b i 0)) (l (b i 1)) = 0 ∧
      idot (l (b i 0)) (l (b i 2)) = 0 ∧ idot (l (b i 1)) (l (b i 2)) = 0) :
    ∀ t ∈ bases b, (orthGraph fun i => vec (l i)).IsNClique 3 t := by
  intro t ht
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h i
  have : Finset.univ.image (b i) = {b i 0, b i 1, b i 2} := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Finset.mem_insert,
      Finset.mem_singleton]
    simp [eq_comm]
  rw [this]
  exact SimpleGraph.is3Clique_triple_iff.2 ⟨adj_iff.2 ⟨h1, h4⟩, adj_iff.2 ⟨h2, h5⟩, adj_iff.2 ⟨h3, h6⟩⟩

/-- 29 rays: two stars (centres 0 and 7) and five loose bases. -/
def l29 : Fin 29 → Z3 := ![(0, 0, 1), (3, -1, 0), (1, 3, 0), (-1, -1, 0), (1, -1, 0), (3, -2, 0), (2, 3, 0),
  (1, 2, 2), (-2, 0, 1), (2, -5, 4), (-6, -4, 7), (22, -19, 8), (2, 6, -7), (-26, 11, 2), (-3, -12, 4),
  (4, 3, 12), (-12, 4, 3), (-3, 0, -4), (0, -1, 0), (-4, 0, 3), (-1, -4, -8), (4, 7, -4), (8, -4, 1),
  (1, 0, 0), (0, 3, -4), (0, 4, 3), (-1, 8, 4), (8, -1, 4), (4, 4, -7)]

def b29 : Fin 11 → Fin 3 → Fin 29 := ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![7, 8, 9], ![7, 10, 11],
  ![7, 12, 13], ![14, 15, 16], ![17, 18, 19], ![20, 21, 22], ![23, 24, 25], ![26, 27, 28]]

lemma cover29 : ((bases b29).biUnion id).card = 29 := by decide +kernel
lemma at0 : ((bases b29).filter fun t => (0 : Fin 29) ∈ t).card = 3 := by decide +kernel
lemma at7 : ((bases b29).filter fun t => (7 : Fin 29) ∈ t).card = 3 := by decide +kernel

/-- **The hypotheses can be met.** -/
theorem structure_exists : TwoStars.IsTwoStars (fun i => vec (l29 i)) (bases b29) 0 7 where
  rays := isRays _ (by decide +kernel) (by decide +kernel)
  base := clique (by decide +kernel)
  eleven := by decide +kernel
  cover := by convert cover29
  three₁ := by unfold through; convert at0
  three₂ := by unfold through; convert at7
  apart := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    revert i; decide +kernel

/-- 19 rays: the centre (2,3,6), six leaves, the coordinate base and its images under the quarter-turns. -/
def l19 : Fin 19 → Z3 := ![(2, 3, 6), (0, 2, -1), (-15, 2, 4), (-3, 0, 1), (3, -20, 9), (3, -2, 0),
  (12, 18, -13), (1, 0, 0), (0, 1, 0), (0, 0, 1), (4, 48, -9), (-36, 9, 32), (33, 4, 36), (-41, 12, 24),
  (12, -31, 36), (24, 36, 23), (4, -36, 33), (48, 9, 4), (-9, 32, 36)]

def b19 : Fin 7 → Fin 3 → Fin 19 := ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![7, 8, 9], ![10, 11, 12],
  ![13, 14, 15], ![16, 17, 18]]

/-- The right angles between leaves and loose rays. -/
def p19 : Fin 4 → Finset (Fin 19 × Fin 19) := ![{(1, 7), (3, 8), (5, 9)}, {(2, 10), (4, 11), (6, 12)},
  {(1, 13), (3, 14), (5, 15)}, {(2, 16), (4, 17), (6, 18)}]

lemma at0' : ((bases b19).filter fun t => (0 : Fin 19) ∈ t).card = 3 := by decide +kernel

/-- **Four is attained**: all hypotheses of `AtMostFour`, with four bases. -/
theorem four_attained : ∃ (x : Fin 19 → E) (T S : Finset (Finset (Fin 19))) (c : Fin 19), BowTies.IsRays x ∧
    (∀ t ∈ T, (orthGraph x).IsNClique 3 t) ∧ (through T c).card = 3 ∧ S ⊆ T ∧
    (∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C) ∧ (∀ B ∈ S, ∀ s ∈ through T c, Disjoint s B) ∧
    (∀ B ∈ S, 3 ≤ e (orthGraph x) T (leaves T c) B) ∧ S.card = 4 := by
  let b' : Fin 4 → Fin 3 → Fin 19 := fun i => b19 (i.natAdd 3)
  have thr : ∀ s ∈ through (bases b19) 0, ∃ i, b19 i 0 = 0 ∧ s = Finset.univ.image (b19 i) := fun s hs => by
    obtain ⟨h1, h2⟩ := mem_through.1 hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    refine ⟨i, ?_, rfl⟩
    revert h2; clear * -; revert i; decide +kernel
  refine ⟨fun i => vec (l19 i), bases b19, bases b', 0, isRays _ (by decide +kernel) (by decide +kernel),
    clique (by decide +kernel), by unfold through; convert at0', ?_, ?_, ?_, ?_, by decide +kernel⟩
  · intro B hB
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    exact Finset.mem_image.2 ⟨i.natAdd 3, Finset.mem_univ _, rfl⟩
  · intro B hB C hC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hC
    clear * -; revert i j; decide +kernel
  · intro B hB s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨j, hj, rfl⟩ := thr s hs
    revert hj; clear * -; revert i j; decide +kernel
  intro B hB
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
  have h1 : ∀ i, ∀ q ∈ p19 i, (∃ j, b19 j 0 = 0 ∧ q.1 ≠ 0 ∧ q.1 ∈ Finset.univ.image (b19 j)) ∧
      q.2 ∈ Finset.univ.image (b' i) ∧ q.1 ≠ q.2 ∧ idot (l19 q.1) (l19 q.2) = 0 ∧
      ∀ j, q.1 ∈ Finset.univ.image (b19 j) → q.2 ∉ Finset.univ.image (b19 j) := by decide +kernel
  have h2 : ∀ i, (p19 i).card = 3 := by decide
  have inj : ∀ q ∈ p19 i, Extra (orthGraph fun i => vec (l19 i)) (bases b19) q.1 q.2 := fun q hq => by
    obtain ⟨-, -, a3, a4, a5⟩ := h1 i q hq
    refine ⟨adj_iff.2 ⟨a3, a4⟩, fun t ht => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    exact a5 j
  classical
  have hs : p19 i ⊆ (leaves (bases b19) 0 ×ˢ Finset.univ.image (b' i)).filter fun q =>
      Extra (orthGraph fun i => vec (l19 i)) (bases b19) q.1 q.2 := by
    intro q hq
    obtain ⟨⟨j, j0, q0, qj⟩, a2, -⟩ := h1 i q hq
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨mem_leaves.2 ⟨q0, _,
      Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, ?_, qj⟩, a2⟩, inj q hq⟩
    exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, j0⟩
  have h3 := Finset.card_le_card hs
  rw [h2, Finset.card_filter, Finset.sum_product] at h3
  unfold e; convert h3

/-- **1/2, 1/3, 1/6 occurs.** -/
theorem joint_exists : ∃ (e : Fin 3 → E) (v : E), ON e ∧ ⟪v, v⟫_ℝ = 1 ∧ (∀ i, ⟪v, e i⟫_ℝ ≠ 0) ∧
    ⟪e 0, half v (e 0)⟫_ℝ = 0 ∧ ⟪e 0, turn v (e 1)⟫_ℝ = 0 := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1:ℝ) / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3 : (√3)⁻¹ * (√3)⁻¹ = (1:ℝ) / 3 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have p2 : (0:ℝ) < (√2)⁻¹ := by positivity
  have p3 : (0:ℝ) < (√3)⁻¹ := by positivity
  refine ⟨fun i => EuclideanSpace.single i 1, !₂[(√2)⁻¹, (√3)⁻¹, (√2)⁻¹ * (√3)⁻¹], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have := orthonormal_iff_ite.1 (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)) i j
    convert this
  · rw [ic]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (1 + (√3)⁻¹ * (√3)⁻¹) * h2 + (3 / 2 : ℝ) * h3
  · intro i; rw [ic]; fin_cases i <;> simp
  · unfold half
    rw [ic, ic]; simp
    linear_combination 2 * h2
  · unfold turn
    rw [ic, ic]; simp [cr0]; ring

end TwoStarsOut.Examples
