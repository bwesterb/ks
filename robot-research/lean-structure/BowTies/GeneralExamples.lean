import BowTies.General
import BowTies.Examples

/-! # Controls for the general forms -/

open scoped InnerProductSpace
open TriangleRules BowTies.Examples

namespace BowTies.General.Examples

/-- Two fans with three bases each. -/
def l14 : Fin 14 → Z3 := ![(0,0,1), (3,7,0), (7,-3,0), (27,175,0), (175,-27,0), (243,4375,0), (4375,-243,0),
  (0,4,-3), (9,21,28), (175,-27,-36), (81,525,700), (4375,-243,-324), (729,13125,17500), (109375,-2187,-2916)]

/-- Places of the arms of the first and second fan. -/
def arm (k : ℕ) (hk : k + 7 ≤ 14) (s : Fin 3 × Bool) : Fin 14 :=
  ⟨k + 1 + 2 * s.1.val + s.2.toNat, by have := s.1.2; have := Bool.toNat_le s.2; omega⟩

/-- **The bound `k + l - 1` is attained for `k = l = 3`**: 14 different rays of ℝ³, two fans with
three bases each, five right angles between them. -/
theorem fans_three_three : ∃ (x : Fin 14 → E) (c f : Fin 14) (a d : Fin 3 × Bool → Fin 14),
    Rays ℝ x ∧ Fan ℝ x c a ∧ Fan ℝ x f d ∧ (∀ o o', rays c a o ≠ rays f d o') ∧
    (perps ℝ x (rays c a) (rays f d)).card = 5 := by
  have hr : IsRays (fun i => vec (l14 i)) := isRays _ (by decide +kernel) (by decide +kernel)
  have o : ∀ i j, idot (l14 i) (l14 j) = 0 → Perp ℝ (fun i => vec (l14 i)) i j :=
    fun i j h => orth_iff.2 h
  refine ⟨fun i => vec (l14 i), 0, 7, arm 0 (by decide), arm 7 (by decide),
    ⟨hr.ne_zero, hr.not_parallel⟩, ⟨fun s => o _ _ ?_, fun s => o _ _ ?_, by decide +kernel⟩,
    ⟨fun s => o _ _ ?_, fun s => o _ _ ?_, by decide +kernel⟩, by decide +kernel, ?_⟩
  · revert s; decide +kernel
  · revert s; decide +kernel
  · revert s; decide +kernel
  · revert s; decide +kernel
  · have e : perps ℝ (fun i => vec (l14 i)) (rays 0 (arm 0 (by decide))) (rays 7 (arm 7 (by decide))) =
        Finset.univ.filter (fun ij => idot (l14 (rays 0 (arm 0 (by decide)) ij.1))
          (l14 (rays 7 (arm 7 (by decide)) ij.2)) = 0) := by
      ext ij
      simp only [perps, Finset.mem_filter, Finset.mem_univ, true_and]
      exact orth_iff
    rw [e]; decide +kernel

/-- ℝ³ has the dimension that the theorems ask for. -/
theorem dim : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin

/-- Bow-tie `0 1 2 3 4` and bases `5 6 7`, `8 9 10`. -/
def l11 : Fin 11 → Z3 := ![(0,0,1), (1,0,0), (0,-1,0), (-3,-1,0), (1,-3,0), (0,1,-3), (1,-3,-1), (-10,-3,-1), (1,0,-3), (3,1,1), (3,-10,1)]

/-- **The second centre is needed**: a bow-tie and two bases without a common ray (eleven different
rays) can have four right angles, one from each base of the bow-tie to each of the two bases. -/
theorem two_bases_four : ∃ (x : Fin 11 → E) (W : Fin 5 → Fin 11) (A B : Fin 3 → Fin 11), IsRays x ∧
    IsBowTie x W ∧ IsBase x A ∧ IsBase x B ∧ Apart A W ∧ Apart B W ∧ Apart A B ∧
    (pairs x A W).card = 2 ∧ (pairs x B W).card = 2 := by
  refine ⟨fun i => vec (l11 i), ![0,1,2,3,4], ![5,6,7], ![8,9,10],
    isRays _ (by decide) (by decide +kernel),
    ⟨by decide, isBase (by decide), isBase (by decide)⟩, isBase (by decide), isBase (by decide),
    by unfold Apart; decide, by unfold Apart; decide, by unfold Apart; decide, ?_, ?_⟩
  · rw [pairs_eq]; decide +kernel
  · rw [pairs_eq]; decide +kernel

end BowTies.General.Examples
