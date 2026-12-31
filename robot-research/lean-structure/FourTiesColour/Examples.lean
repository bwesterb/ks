import FourTiesColour.Final
import BowTies.System36

/-!
# Controls

1. The hypotheses can be met: 29 rays with whole coordinates whose bases are exactly those of four bow-ties and three
   loose bases (found by `gen/example29.py`).  They have a colouring, as the theorem says.
2. `NoSystem` is about the pattern: Kochen-Specker systems exist.
3. The checker can say no: with the same stream and a smaller entry of the table it fails.
-/

set_option maxRecDepth 100000

open BowTies BowTies.Examples TriangleRules

namespace FourTiesColour.Examples

def l29 : Fin 29 → Z3 := ![(1, 3, -1), (3, -2, -3), (-1, 0, -1), (3, 2, 2), (2, -3, 0), (6, 4, -13), (2, 2, -3), (3, 0, 2), (4, -13, -6), (3, -1, 2), (2, 0, -3), (3, 13, 2), (1, 3, 0), (-3, 1, 5), (1, -3, -3), (3, 1, 0), (3, -9, 10), (0, 1, -1), (6, 1, 1), (1, 3, -2), (1, -1, -1), (-5, -1, -4), (3, 1, 3), (11, -9, -8), (1, 0, -2), (2, -1, 1), (-2, -5, -1), (2, -2, 1), (-4, -5, -2)]

noncomputable def x29 : Fin 29 → E := fun i => vec (l29 i)

def L29 : Fin 3 → Fin 3 → Fin 29 := ![![0, 1, 2], ![3, 4, 5], ![6, 7, 8]]
def W29 : Fin 4 → Fin 5 → Fin 29 := ![![9, 10, 11, 12, 13], ![14, 15, 16, 17, 18], ![19, 20, 21, 22, 23], ![24, 25, 26, 27, 28]]

theorem isRays29 : IsRays x29 := isRays l29 (by decide +kernel) (by decide +kernel)

theorem only29 : ∀ a b, idot (l29 a) (l29 b) = 0 → ∀ c, idot (l29 a) (l29 c) = 0 → idot (l29 b) (l29 c) = 0 →
    (∃ j, ∀ i, ∃ a', ![a, b, c] i = L29 j a') ∨ ∃ i h, ∀ k, ∃ a', InHalf h a' ∧ ![a, b, c] k = W29 i a' := by
  unfold InHalf; decide +kernel

/-- **The hypotheses can be met.** -/
theorem pieces29 : ThreeLoose.Pieces x29 L29 W29 where
  base j := isBase (by revert j; decide +kernel)
  bowtie i := ⟨by revert i; decide +kernel, isBase (by revert i; decide +kernel), isBase (by revert i; decide +kernel)⟩
  apart_LL := by unfold Apart; decide +kernel
  apart_LW := by unfold Apart; decide +kernel
  apart_WW := by unfold Apart; decide +kernel
  cover := by decide +kernel
  only T hT := by
    have e : T = ![T 0, T 1, T 2] := by ext i; fin_cases i <;> rfl
    have := only29 (T 0) (T 1) (orth_iff.1 (hT 0 1 (by decide))) (T 2) (orth_iff.1 (hT 0 2 (by decide))) (orth_iff.1 (hT 1 2 (by decide)))
    rwa [← e] at this

open Classical in
theorem clique_colouring {V : Type} [Fintype V] {x : V → E} (hx : IsRays x) {L : Fin 3 → Fin 3 → V} {W : Fin 4 → Fin 5 → V}
    (h : ThreeLoose.Pieces x L W) : ∃ S : Set V, (∀ v ∈ S, ∀ u ∈ S, ¬(orthGraph x).Adj v u) ∧
      ∀ t, (orthGraph x).IsNClique 3 t → ∃ v ∈ t, v ∈ S := by
  obtain ⟨S, h1, h2⟩ := hasColouring x hx L W h
  exact ⟨S, h1, fun t ht => h2 t (SimpleGraph.mem_cliqueFinset_iff.2 ht)⟩

/-- So these 29 rays have a colouring: a set of rays without two at a right angle that meets every base. -/
theorem coloured29 : ∃ S : Set (Fin 29), (∀ v ∈ S, ∀ u ∈ S, ¬(orthGraph x29).Adj v u) ∧
    ∀ t, (orthGraph x29).IsNClique 3 t → ∃ v ∈ t, v ∈ S :=
  clique_colouring isRays29 pieces29

/-- They are not a Kochen-Specker system. -/
theorem notKS29 : ¬IsKS x29 := fun h => noSystem x29 h L29 W29 pieces29

/-- **The pattern is needed**: Kochen-Specker systems exist. -/
theorem pattern_needed : ∃ (n : ℕ) (x : Fin n → E), IsKS x := ⟨36, x36, isKS36⟩

/-- **The checker can fail**: the entry 159700 (a loose ray with one extra neighbour) lowered to 150000. -/
theorem checker_fails : Task.piece { l10 with cap := 384 * 150000 + 931392 * 1 } [0] [(0, 0, 9)] 0xa0a00000a0a000a0a0500000000 = false := by decide +kernel

/-- The same call with the entry of the table. -/
theorem checker_passes : Task.piece l10 [0] [(0, 0, 9)] 0xa0a00000a0a000a0a0500000000 = true := by decide +kernel

end FourTiesColour.Examples
