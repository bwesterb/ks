import EndpointCaps.MainA
import FlatFits.Statement

/-!
# The seven lines of `flat11.txt`

The numbers of bases with 0, 1, 2, 3 shared rays for each line, so that the statements of part A can be read
for the lines themselves.  `FlatFits.IsCopyOf C n ts`: `C` is a renamed copy of the listed triples.
-/

namespace EndpointCaps

/-- The seven lines of `flat-data/flat11.txt`. -/
def lines : List (List (ℕ × ℕ × ℕ)) :=
  [[(0,1,2), (0,3,4), (1,5,6), (2,7,8), (3,9,10), (11,12,13), (14,15,16), (17,18,19), (20,21,22), (23,24,25), (26,27,28)],
   [(0,1,2), (0,3,4), (1,5,6), (2,7,8), (9,10,11), (9,12,13), (14,15,16), (17,18,19), (20,21,22), (23,24,25), (26,27,28)],
   [(0,1,2), (0,3,4), (1,5,6), (3,7,8), (5,9,10), (11,12,13), (14,15,16), (17,18,19), (20,21,22), (23,24,25), (26,27,28)],
   [(0,1,2), (0,3,4), (1,5,6), (3,7,8), (9,10,11), (9,12,13), (14,15,16), (17,18,19), (20,21,22), (23,24,25), (26,27,28)],
   [(0,1,2), (0,3,4), (1,5,6), (7,8,9), (7,10,11), (8,12,13), (14,15,16), (17,18,19), (20,21,22), (23,24,25), (26,27,28)],
   [(0,1,2), (0,3,4), (5,6,7), (5,8,9), (10,11,12), (10,13,14), (1,15,16), (17,18,19), (20,21,22), (23,24,25), (26,27,28)],
   [(0,1,2), (0,3,4), (5,6,7), (5,8,9), (10,11,12), (10,13,14), (15,16,17), (15,18,19), (20,21,22), (23,24,25), (26,27,28)]]

/-- The number of listed bases with `i` rays that lie in two of them. -/
def count (D : Finset (Finset (Fin 29))) (i : ℕ) : ℕ :=
  (D.filter fun t => (t.filter fun u => 2 ≤ (D.filter fun s => u ∈ s).card).card = i).card

theorem count_lines : ∀ k < 7, ∀ i < 4, count (FlatFits.triples 29 (lines.getD k [])) i =
    ([[6, 3, 1, 1], [5, 5, 0, 1], [6, 2, 3, 0], [5, 4, 2, 0], [5, 4, 2, 0], [4, 6, 1, 0], [3, 8, 0, 0]].getD k []).getD i 0 := by
  decide +kernel

open Classical TriangleRules
open EndPrices
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

theorem numWith_copy {D : Finset (Finset (Fin 29))} {e : Fin 29 ↪ V}
    (h : bases G = D.map (Finset.mapEmbedding e).toEmbedding) (i : ℕ) : numWith G i = count D i := by
  have hs : ∀ u, IsShared G (e u) ↔ 2 ≤ (D.filter fun s => u ∈ s).card := by
    intro u
    unfold IsShared SharedWinner.Shared SharedWinner.basesAt
    rw [h, Finset.filter_map, Finset.card_map]
    have : D.filter ((fun t : Finset V => e u ∈ t) ∘ ⇑(Finset.mapEmbedding e).toEmbedding) =
        D.filter fun s => u ∈ s := by
      refine Finset.filter_congr fun s _ => ?_
      simp [Finset.mapEmbedding_apply]
    rw [this]
  unfold numWith count
  rw [h, Finset.filter_map, Finset.card_map]
  congr 1
  refine Finset.filter_congr fun t _ => ?_
  have : ({u ∈ (Finset.mapEmbedding e).toEmbedding t | IsShared G u} : Finset V).card =
      (t.filter fun u => 2 ≤ (D.filter fun s => u ∈ s).card).card := by
    change ((t.map e).filter (IsShared G)).card = _
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    exact Finset.filter_congr fun u _ => hs u
  simp only [Function.comp_apply]
  rw [this]

/-- **031 for the lines** (numbered from 1 as in the text; `lines` counts from 0). -/
theorem cap_lines (h : Eleven G x) :
    (FlatFits.IsCopyOf (bases G) 29 (lines.getD 5 []) → numExtra G ≤ 38) ∧
    (FlatFits.IsCopyOf (bases G) 29 (lines.getD 6 []) → numExtra G ≤ 38) ∧
    (FlatFits.IsCopyOf (bases G) 29 (lines.getD 3 []) ∨ FlatFits.IsCopyOf (bases G) 29 (lines.getD 4 []) →
      numExtra G = 39 → ∃ v u, Partner G v u ∧ IsShared G v ∧ IsShared G u) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, e, he⟩
    exact six_graph h.facts (by rw [numWith_copy he, count_lines 5 (by norm_num) 2 (by norm_num)]; decide)
      (by rw [numWith_copy he, count_lines 5 (by norm_num) 3 (by norm_num)]; decide)
  · rintro ⟨_, e, he⟩
    exact six_graph h.facts (by rw [numWith_copy he, count_lines 6 (by norm_num) 2 (by norm_num)]; decide)
      (by rw [numWith_copy he, count_lines 6 (by norm_num) 3 (by norm_num)]; decide)
  · intro hl hE
    by_contra hn
    have hc : NoCentrePair G := fun v u hp hv hu => hn ⟨v, u, hp, hv, hu⟩
    have : numExtra G ≤ 38 := by
      rcases hl with ⟨_, e, he⟩ | ⟨_, e, he⟩
      · exact lineFourFive_theorem G x h
          (by rw [numWith_copy he, count_lines 3 (by norm_num) 2 (by norm_num)]; decide)
          (by rw [numWith_copy he, count_lines 3 (by norm_num) 3 (by norm_num)]; decide) hc
      · exact lineFourFive_theorem G x h
          (by rw [numWith_copy he, count_lines 4 (by norm_num) 2 (by norm_num)]; decide)
          (by rw [numWith_copy he, count_lines 4 (by norm_num) 3 (by norm_num)]; decide) hc
    omega

end EndpointCaps
