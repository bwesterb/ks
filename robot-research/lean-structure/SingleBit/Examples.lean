import SingleBit.Main
import ParityBlocks.Examples

/-!
# Controls

* `lone25`, `lone26`: the kinds of families in `SingleSearch.list25`, `list26` exist; so with the empty list these hypotheses are false (`not_empty25`, `not_empty26`), and `NoSingle28` is false for triples without real rays (`needs_rays`).
* `nineteen29`: the profile that is set aside exists as a list of triples, with the shape claimed for its graph of bases; whether three-dimensional rays exist for it is not known to the text.
* `one_basis`: `Bases`, `RealRays` and at most 28 rays are met by the coordinate axes; the boundary has three rays.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used mem_used mult_pos mates numFour)
open ListedSigns (frameGraph Found)
open ParityBlocks

namespace SingleBit.Examples

theorem lone_list {n t r k : ℕ} (l : List (List (Fin n))) (v : Fin n) (three : ∀ s ∈ l, s.toFinset.card = 3) (c : (fam l).card = t) (u : (used (fam l)).card = n) (hv : ∀ w, w = v ↔ Odd (mult (fam l) w)) (r1 : mult (fam l) v = r)
    (m : ∀ w, w ≠ v → mult (fam l) w = 2 ∨ mult (fam l) w = 4) (f : numFour (fam l) = k) (sq : ∀ a b : Fin n, a ≠ b → ((List.finRange n).filter fun c => near l a c && near l b c).length ≤ 1)
    (star : ∀ v, 1 + 6 * (mult (fam l) v : ℤ) + 2 * excess (fam l) v ≤ n ∧ 5 * (mult (fam l) v : ℤ) + 2 * excess (fam l) v ≤ t) : Lone t r k n (fam l) := by
  have e : boundary (fam l) = {v} := by ext w; rw [mem_boundary, mem_singleton, hv]
  refine ⟨fun s hs => by obtain ⟨r, hr, rfl⟩ := mem_fam.1 hs; exact three r hr, c, u, ⟨v, e, r1⟩, fun w _ hw => m w fun k => hw (by rw [e, k]; exact mem_singleton_self v), f, fun a b c d ab cd k => cd ?_, fun v _ => star v⟩
  have hc : c ∈ (List.finRange n).filter fun c => near l a c && near l b c := by simp [Examples.frame_near.1 k.1, Examples.frame_near.1 k.2.1]
  have hd : d ∈ (List.finRange n).filter fun c => near l a c && near l b c := by simp [Examples.frame_near.1 k.2.2.1, Examples.frame_near.1 k.2.2.2]
  have := sq a b ab
  generalize (List.finRange n).filter (fun c => near l a c && near l b c) = L at *
  match L, this with
  | [z], _ => rw [List.mem_singleton] at hc hd; rw [hc, hd]
  | [], _ => exact absurd hc List.not_mem_nil

set_option maxRecDepth 100000

/-- The first of the 689 graphs. -/
def first25 : List (List (Fin 25)) := [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 7, 8], [2, 9, 10], [3, 11, 12], [4, 13, 14], [5, 15, 16], [6, 17, 18], [7, 11, 15], [8, 13, 19], [9, 12, 21], [10, 14, 23], [16, 20, 24], [17, 19, 20], [18, 21, 22], [22, 23, 24]]
/-- Graph 1 of section 3. -/
def first26 : List (List (Fin 26)) := [[0, 1, 8], [1, 2, 3], [2, 4, 5], [3, 6, 7], [4, 9, 10], [5, 11, 12], [6, 9, 23], [7, 13, 14], [8, 17, 25], [10, 13, 21], [11, 19, 24], [12, 21, 22], [14, 15, 16], [15, 17, 18], [16, 19, 20], [18, 23, 24], [20, 22, 25]]
/-- The first of the 13,949 graphs of the profile that is set aside. -/
def first29 : List (List (Fin 29)) := [[0, 1, 8], [1, 2, 3], [2, 4, 5], [3, 6, 7], [4, 9, 10], [5, 11, 12], [6, 9, 13], [7, 11, 25], [8, 10, 27], [12, 13, 14], [14, 15, 16], [15, 17, 18], [16, 19, 20], [17, 21, 22], [18, 23, 24], [19, 21, 28], [20, 23, 26], [22, 25, 26], [24, 27, 28]]

theorem lone25 : LoneRow (17, 3, 0, 25) (fam first25) := lone_list first25 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem lone26 : LoneRow (17, 1, 0, 26) (fam first26) := lone_list first26 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **With the empty list the hypotheses are false.** -/
theorem not_empty25 : ¬∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), LoneRow (17, 3, 0, 25) T → Found 25 50 [] (frameGraph T) := fun h => by
  obtain ⟨l, hl, -⟩ := h _ _ lone25; exact List.not_mem_nil hl
theorem not_empty26 : ¬∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), LoneRow (17, 1, 0, 26) T → Found 26 55 [] (frameGraph T) := fun h => by
  obtain ⟨l, hl, -⟩ := h _ _ lone26; exact List.not_mem_nil hl

/-- **Real rays are needed**: triples, no two rays with two common neighbours, 25 rays, and one ray in an odd number. -/
theorem needs_rays : ∃ T : Finset (Finset (Fin 25)), (∀ t ∈ T, t.card = 3) ∧ (∀ a b c d, a ≠ b → c ≠ d → ¬((frameGraph T).Adj a c ∧ (frameGraph T).Adj b c ∧ (frameGraph T).Adj a d ∧ (frameGraph T).Adj b d)) ∧ (used T).card ≤ 28 ∧ (boundary T).card = 1 := by
  obtain ⟨v, e, -⟩ := lone25.centre
  exact ⟨_, lone25.three, lone25.square, lone25.rays.le.trans (by decide), by rw [e, card_singleton]⟩

/-- **The profile that is set aside exists** as a list of triples. -/
theorem nineteen29 : Nineteen (fam first29) 0 ∧ ∀ a b c d, a ≠ b → c ≠ d → ¬((frameGraph (fam first29)).Adj a c ∧ (frameGraph (fam first29)).Adj b c ∧ (frameGraph (fam first29)).Adj a d ∧ (frameGraph (fam first29)).Adj b d) := by
  have L : Lone 19 1 0 29 (fam first29) := lone_list first29 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t : ∀ w : Fin 29, w ≠ 0 → mult (fam first29) w = 2 := by decide +kernel
  exact ⟨⟨L.card, L.rays, by decide +kernel, fun w _ h => t w h⟩, L.square⟩

/-- The profile of the axes: one basis, three rays in the boundary. -/
theorem one_basis : ∃ (x : Fin 3 → E) (T : Finset (Finset (Fin 3))), RealRays x ∧ Bases x T ∧ (used T).card ≤ 28 ∧ (boundary T).card = 3 := by
  have o : ∀ v w : Fin 3, v ≠ w → ⟪(EuclideanSpace.single v 1 : E), EuclideanSpace.single w 1⟫_ℝ = 0 := fun v w h => by simp [EuclideanSpace.inner_single_left, h]
  have ne : ∀ v : Fin 3, (EuclideanSpace.single v 1 : E) ≠ 0 := fun v => by simp
  refine ⟨fun v => EuclideanSpace.single v 1, {univ}, ⟨ne, fun v w h r e => ?_⟩, fun t ht => ?_, by decide, by decide⟩
  · have k := o v w h
    change EuclideanSpace.single w 1 = r • EuclideanSpace.single v 1 at e
    rw [e, inner_smul_right, mul_eq_zero, inner_self_eq_zero] at k
    rcases k with k | k
    · exact ne w (by rw [e, k, zero_smul])
    · exact ne v k
  · rw [mem_singleton.1 ht]
    exact ⟨fun a _ b _ ab => ⟨ab, o a b ab⟩, rfl⟩

end SingleBit.Examples
