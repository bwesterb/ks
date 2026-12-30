import JoinedStars.Common
import BowTies.System36

/-!
# Controls

* `structure_exists`: 29 rays with whole coordinates satisfy every hypothesis of the theorem.
* `more_bases`: the Kochen-Specker system on 36 rays is uncolourable, its bases cover 29 or more rays, and two rays lie
  in three bases each and in one common base: so "eleven" is needed.
* `rows_occur`: the five rows of the text satisfy all inequalities of `rows`: the arithmetic alone does not
  suffice, the angular loss is needed.
All finite checks are `decide +kernel` on whole numbers.
-/

open scoped InnerProductSpace

namespace JoinedStars.Examples

open TriangleRules NoFourfold
open BowTies.Examples (Z3 idot vec x36 orthB orth36 isRays36 isKS36)

set_option maxRecDepth 4000

/-- `v, w, y`, the private leaves of `v`, those of `w`, and six loose bases. -/
def l29 : Fin 29 → Z3 := ![(0, 0, 1), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, -1, 0), (1, 2, 0), (2, -1, 0),
  (0, 1, 1), (0, 1, -1), (0, 1, 2), (0, 2, -1), (2, 2, -1), (2, -1, 2), (1, -2, -2), (2, -1, -2), (1, -2, 2),
  (2, 2, 1), (9, -2, -6), (2, -9, 6), (6, 6, 7), (7, -4, -4), (4, -1, 8), (4, 8, -1), (6, -2, -3), (2, -3, 6),
  (3, 6, 2), (9, -6, -2), (6, 7, 6), (2, 6, -9)]

def b29 : Fin 11 → Fin 3 → Fin 29 := ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![1, 7, 8], ![1, 9, 10],
  ![11, 12, 13], ![14, 15, 16], ![17, 18, 19], ![20, 21, 22], ![23, 24, 25], ![26, 27, 28]]

def T29 : Finset (Finset (Fin 29)) := Finset.univ.image fun i => {b29 i 0, b29 i 1, b29 i 2}

lemma card29 : T29.card = 11 := by decide +kernel
lemma cover29 : (T29.biUnion id).card = 29 := by decide +kernel
lemma at0 : (T29.filter fun t => (0 : Fin 29) ∈ t).card = 3 := by decide +kernel
lemma at1 : (T29.filter fun t => (1 : Fin 29) ∈ t).card = 3 := by decide +kernel
lemma mem012 : ({0, 1, 2} : Finset (Fin 29)) ∈ T29 := by decide +kernel

open Classical in
/-- **The hypotheses can be met.** -/
theorem structure_exists : IsJoinedStars (fun i => vec (l29 i)) T29 0 1 2 := by
  refine ⟨BowTies.Examples.isRays l29 (by decide +kernel) (by decide +kernel), ?_, card29, ?_, ?_, ?_, by decide, ?_⟩
  · have h : ∀ i, b29 i 0 ≠ b29 i 1 ∧ b29 i 0 ≠ b29 i 2 ∧ b29 i 1 ≠ b29 i 2 ∧
        idot (l29 (b29 i 0)) (l29 (b29 i 1)) = 0 ∧ idot (l29 (b29 i 0)) (l29 (b29 i 2)) = 0 ∧
        idot (l29 (b29 i 1)) (l29 (b29 i 2)) = 0 := by decide +kernel
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h i
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨h1, BowTies.Examples.orth_iff.2 h4⟩,
      ⟨h2, BowTies.Examples.orth_iff.2 h5⟩, ⟨h3, BowTies.Examples.orth_iff.2 h6⟩, by congr!⟩
  · refine cover29.symm.le.trans (le_of_eq ?_); congr!
  · refine at0.symm.le.trans (le_of_eq ?_); unfold through; congr!
  · refine at1.symm.le.trans (le_of_eq ?_); unfold through; congr!
  · convert mem012

lemma tri {a b c : Fin 36} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (h4 : orthB a b = true) (h5 : orthB a c = true)
    (h6 : orthB b c = true) : (orthGraph x36).IsNClique 3 {a, b, c} :=
  SimpleGraph.is3Clique_iff.2 ⟨a, b, c, ⟨h1, orth36.2 h4⟩, ⟨h2, orth36.2 h5⟩, ⟨h3, orth36.2 h6⟩, rfl⟩

lemma tri_mem {a b c : Fin 36} [DecidableRel (orthGraph x36).Adj] (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (h4 : orthB a b = true) (h5 : orthB a c = true) (h6 : orthB b c = true) :
    ({a, b, c} : Finset (Fin 36)) ∈ (orthGraph x36).cliqueFinset 3 :=
  SimpleGraph.mem_cliqueFinset_iff.2 (tri h1 h2 h3 h4 h5 h6)

open Classical in
lemma three_through {v : Fin 36} (g : Fin 3 → Fin 36 × Fin 36)
    (inj : ∀ i j, (g i).1 = v ∨ (g i).1 = (g j).1 ∨ (g i).1 = (g j).2 → i = j)
    (o : ∀ i, v ≠ (g i).1 ∧ v ≠ (g i).2 ∧ (g i).1 ≠ (g i).2 ∧ orthB v (g i).1 = true ∧
      orthB v (g i).2 = true ∧ orthB (g i).1 (g i).2 = true) :
    3 ≤ (through ((orthGraph x36).cliqueFinset 3) v).card := by
  have c : (Finset.univ.image fun i => ({v, (g i).1, (g i).2} : Finset (Fin 36))).card = 3 := by
    rw [Finset.card_image_of_injective _ fun i j h => inj i j ?_]
    · simp
    · have : (g i).1 ∈ ({v, (g j).1, (g j).2} : Finset (Fin 36)) := by
        rw [← show ({v, (g i).1, (g i).2} : Finset (Fin 36)) = {v, (g j).1, (g j).2} from h]; simp
      simpa using this
  rw [← c]
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := o i
  exact NoFourfold.mem_through.2 ⟨by convert tri_mem h1 h2 h3 h4 h5 h6, by simp⟩

open Classical in
/-- **"Eleven" is needed**: all other hypotheses hold for the bases of a system on 36 rays, and there is no
colouring. -/
theorem more_bases : ∃ (T : Finset (Finset (Fin 36))) (v w : Fin 36), BowTies.IsRays x36 ∧
    (∀ t ∈ T, (orthGraph x36).IsNClique 3 t) ∧ 29 ≤ (T.biUnion id).card ∧ v ≠ w ∧ 3 ≤ (through T v).card ∧
    3 ≤ (through T w).card ∧ (∃ t ∈ T, v ∈ t ∧ w ∈ t) ∧ GraphUncolourable (orthGraph x36) T := by
  have a1 : 3 ≤ (through ((orthGraph x36).cliqueFinset 3) 12).card :=
    three_through ![(9, 17), (2, 3), (32, 33)] (by decide +kernel) (by decide +kernel)
  have a2 : 3 ≤ (through ((orthGraph x36).cliqueFinset 3) 9).card :=
    three_through ![(12, 17), (10, 11), (4, 21)] (by decide +kernel) (by decide +kernel)
  have a3 : ({12, 9, 17} : Finset (Fin 36)) ∈ (orthGraph x36).cliqueFinset 3 := by
    convert tri_mem (a := 12) (b := 9) (c := 17) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have a4 : 29 ≤ (((orthGraph x36).cliqueFinset 3).biUnion id).card := by
    have all : ∀ i : Fin 36, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ orthB i j = true ∧ orthB i k = true ∧
        orthB j k = true := by decide +kernel
    have : ((orthGraph x36).cliqueFinset 3).biUnion id = Finset.univ := by
      ext i
      obtain ⟨j, k, h1, h2, h3, h4, h5, h6⟩ := all i
      simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, id]
      exact ⟨{i, j, k}, by convert tri_mem h1 h2 h3 h4 h5 h6, by simp⟩
    rw [this, Finset.card_univ, Fintype.card_fin]; norm_num
  have a5 : GraphUncolourable (orthGraph x36) ((orthGraph x36).cliqueFinset 3) := by
    convert isKS36.uncol
  have a6 : ∀ t ∈ (orthGraph x36).cliqueFinset 3, (orthGraph x36).IsNClique 3 t :=
    fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht
  generalize (orthGraph x36).cliqueFinset 3 = T at a1 a2 a3 a4 a5 a6
  exact ⟨T, 12, 9, isRays36, a6, a4, by decide, a1, a2, ⟨_, a3, by simp, by simp⟩, a5⟩

/-- The five rows `(m, t, u, d, d', J)` pass the count before the angular loss. -/
theorem rows_occur : 10 ^ 8 ≤ tot 1 2 2 9 8 30 (Pn 4 8) ∧ 10 ^ 8 ≤ tot 1 2 2 9 8 28 (Pn 4 8) ∧
    10 ^ 8 ≤ tot 1 2 2 8 8 30 (Pn 4 8) ∧ 10 ^ 8 ≤ tot 2 2 1 8 8 30 (Pn 4 8) ∧
    10 ^ 8 ≤ tot 2 2 2 7 8 30 (Pn 4 8) := by decide

end JoinedStars.Examples
