import SharedMate.Main
import BowTies.System36

/-!
# Controls

* `eleven_apart`, `eleven_joined`: two families of 29 rays with whole coordinates and exactly eleven bases (all of them
  listed); ray `0` lies in three bases, two other rays in two, these two apart or in one base; no mate of ray `0` lies in
  two.  So the hypotheses of the theorem except "no colouring" can be met, in both configurations.
* `colouring_needed`: therefore the theorem is false without the hypothesis "no colouring".
All finite checks are `decide +kernel` on whole numbers.
-/

open scoped InnerProductSpace

namespace SharedMate.Examples

open TriangleRules NoFourfold
open BowTies.Examples (Z3 idot vec)

set_option maxRecDepth 4000

def lA : Fin 29 → Z3 := ![(2, 2, 1), (6, -5, -2), (1, 10, -22), (2, -5, 6), (17, -10, -14), (5, -6, 2), (10, 1,
  -22), (0, 1, -2), (6, 2, 1), (5, -12, -6), (1, 0, 0), (0, -2, -1), (1, 0, -2), (6, 5, 3), (2, -3, 1), (2, 5, 1),
  (2, -1, 1), (0, 3, -1), (3, -1, -3), (-10, -3, -9), (2, -1, -2), (1, 2, 0), (4, -2, 5), (1, 3, 0), (3, -1, 2),
  (3, -1, -5), (0, 1, 1), (5, 2, -2), (-4, 5, -5)]
def bA : Fin 11 → Fin 3 → Fin 29 := ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![7, 8, 9], ![7, 10, 11], ![12, 13,
  14], ![12, 15, 16], ![17, 18, 19], ![20, 21, 22], ![23, 24, 25], ![26, 27, 28]]
def lJ : Fin 29 → Z3 := ![(1, -2, 1), (5, 1, -3), (5, 8, 11), (2, 1, 0), (-1, 2, 5), (3, 4, 5), (-7, -1, 5), (1,
  2, 0), (2, -1, -3), (-6, 3, -5), (0, 0, 1), (2, -1, 0), (1, -4, 2), (-2, -1, -1), (1, -2, -1), (4, 1, 2), (-1,
  -2, 3), (1, -1, 1), (1, -4, -5), (3, 2, -1), (1, 1, -1), (1, 1, 2), (1, -1, 0), (1, 0, -1), (5, 3, 5), (3, -10,
  3), (2, 2, 1), (5, -4, -2), (0, 1, -2)]
def bJ : Fin 11 → Fin 3 → Fin 29 := ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![7, 8, 9], ![7, 10, 11], ![8, 12,
  13], ![14, 15, 16], ![17, 18, 19], ![20, 21, 22], ![23, 24, 25], ![26, 27, 28]]

def TT (b : Fin 11 → Fin 3 → Fin 29) : Finset (Finset (Fin 29)) := Finset.univ.image fun i => {b i 0, b i 1, b i 2}

open Classical in
/-- A list of eleven triples that is complete. -/
theorem isEleven (l : Fin 29 → Z3) (b : Fin 11 → Fin 3 → Fin 29) (h0 : ∀ i, idot (l i) (l i) ≠ 0)
    (h1 : ∀ i j, i ≠ j → (l i).1 * (l j).2.1 ≠ (l i).2.1 * (l j).1 ∨
      (l i).1 * (l j).2.2 ≠ (l i).2.2 * (l j).1 ∨ (l i).2.1 * (l j).2.2 ≠ (l i).2.2 * (l j).2.1)
    (hb : ∀ i, b i 0 ≠ b i 1 ∧ b i 0 ≠ b i 2 ∧ b i 1 ≠ b i 2 ∧ idot (l (b i 0)) (l (b i 1)) = 0 ∧
      idot (l (b i 0)) (l (b i 2)) = 0 ∧ idot (l (b i 1)) (l (b i 2)) = 0)
    (all : ∀ i j, idot (l i) (l j) = 0 → ∀ k, idot (l i) (l k) = 0 → idot (l j) (l k) = 0 → {i, j, k} ∈ TT b)
    (h11 : (TT b).card = 11) (h29 : ((TT b).biUnion id).card = 29) : IsEleven (fun i => vec (l i)) (TT b) := by
  refine ⟨BowTies.Examples.isRays l h0 h1, fun t => ⟨fun ht => ?_, fun ht => ?_⟩, h11, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb i
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨h1, BowTies.Examples.orth_iff.2 h4⟩,
      ⟨h2, BowTies.Examples.orth_iff.2 h5⟩, ⟨h3, BowTies.Examples.orth_iff.2 h6⟩, by congr!⟩
  · obtain ⟨i, j, k, a1, a2, a3, e⟩ := SimpleGraph.is3Clique_iff.1 ht
    have := all i j (BowTies.Examples.orth_iff.1 a1.2) k (BowTies.Examples.orth_iff.1 a2.2) (BowTies.Examples.orth_iff.1 a3.2)
    rw [e]; convert this
  · convert h29

theorem eleven_apart : IsEleven (fun i => vec (lA i)) (TT bA) :=
  isEleven lA bA (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem eleven_joined : IsEleven (fun i => vec (lJ i)) (TT bJ) :=
  isEleven lJ bJ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The number of triples of the list that contain `u`. -/
def cnt (b : Fin 11 → Fin 3 → Fin 29) (u : Fin 29) : ℕ :=
  (Finset.univ.filter fun i : Fin 11 => b i 0 = u ∨ b i 1 = u ∨ b i 2 = u).card

/-- Ray `0` in three bases, no mate of it in two, the rays `7`, `12` (`7`, `8`) in two; these apart (in one base). -/
lemma countsA : cnt bA 0 = 3 ∧ (∀ i u, (∃ j, bA i j = 0) → (∃ j, bA i j = u) → u ≠ 0 → cnt bA u ≠ 2) ∧
    cnt bA 7 = 2 ∧ cnt bA 12 = 2 ∧ ∀ i, ¬((∃ j, bA i j = 7) ∧ ∃ j, bA i j = 12) := by decide +kernel
lemma countsJ : cnt bJ 0 = 3 ∧ (∀ i u, (∃ j, bJ i j = 0) → (∃ j, bJ i j = u) → u ≠ 0 → cnt bJ u ≠ 2) ∧
    cnt bJ 7 = 2 ∧ cnt bJ 8 = 2 ∧ ∃ i, (∃ j, bJ i j = 7) ∧ ∃ j, bJ i j = 8 := by decide +kernel

lemma mem_tri {b : Fin 11 → Fin 3 → Fin 29} {i : Fin 11} {u : Fin 29} : u ∈ ({b i 0, b i 1, b i 2} : Finset (Fin 29)) ↔ ∃ j, b i j = u := by
  rw [Fin.exists_fin_succ, Fin.exists_fin_two]; simp only [Finset.mem_insert, Finset.mem_singleton, eq_comm]; rfl

open Classical in
lemma through_eq {b : Fin 11 → Fin 3 → Fin 29} (h11 : (TT b).card = 11) (u : Fin 29) : (through (TT b) u).card = cnt b u := by
  have inj : Function.Injective fun i : Fin 11 => ({b i 0, b i 1, b i 2} : Finset (Fin 29)) := by
    have := Finset.card_image_iff.1 (h11.trans (by simp : 11 = (Finset.univ : Finset (Fin 11)).card))
    exact fun i j h => this (by simp) (by simp) h
  have e : through (TT b) u = (Finset.univ.filter fun i : Fin 11 => b i 0 = u ∨ b i 1 = u ∨ b i 2 = u).image
      fun i => ({b i 0, b i 1, b i 2} : Finset (Fin 29)) := by
    ext t
    simp only [through, TT, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, by simpa [eq_comm] using h, by congr!⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, by congr!⟩, by simpa [eq_comm] using h⟩
  rw [e, Finset.card_image_of_injective _ inj]; rfl

/-- **"No colouring" is needed**: every other hypothesis holds and the conclusion fails, in both configurations. -/
theorem colouring_needed : ∃ (x : Fin 29 → E) (T : Finset (Finset (Fin 29))) (v : Fin 29), IsEleven x T ∧
    (through T v).card = 3 ∧ ¬∃ t ∈ T, v ∈ t ∧ ∃ u ∈ t, u ≠ v ∧ (through T u).card = 2 := by
  refine ⟨_, _, 0, eleven_apart, (through_eq (by decide +kernel) _).trans countsA.1, ?_⟩
  rintro ⟨t, ht, h0, u, hu, hne, h2⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
  exact countsA.2.1 i u (mem_tri.1 h0) (mem_tri.1 hu) hne ((through_eq (by decide +kernel) _).symm.trans h2)

theorem colouring_needed_joined : ∃ (x : Fin 29 → E) (T : Finset (Finset (Fin 29))) (v : Fin 29), IsEleven x T ∧
    (through T v).card = 3 ∧ ¬∃ t ∈ T, v ∈ t ∧ ∃ u ∈ t, u ≠ v ∧ (through T u).card = 2 := by
  refine ⟨_, _, 0, eleven_joined, (through_eq (by decide +kernel) _).trans countsJ.1, ?_⟩
  rintro ⟨t, ht, h0, u, hu, hne, h2⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
  exact countsJ.2.1 i u (mem_tri.1 h0) (mem_tri.1 hu) hne ((through_eq (by decide +kernel) _).symm.trans h2)

end SharedMate.Examples
