import ParityBlocks.Tab_pair16P0
import ParityBlocks.Tab_pair19P0
import ParityBlocks.Tab_pair19S0
import ParityBlocks.Tab_pair22P0
import ParityBlocks.Tab_pair22S0
import ParityBlocks.Tab_pair22T0
import ParityBlocks.Tab_pair23P0
import ParityBlocks.Tab_pair24P0
import ParityBlocks.Tab_pair24S0
import ParityBlocks.Tab_pair24T0
import ParityBlocks.Tab_prism14P0
import ParityBlocks.Tab_prism15P0
import ParityBlocks.Tab_prism17P0
import ParityBlocks.Tab_prism17S0
import ParityBlocks.Tab_prism17S1
import ParityBlocks.Tab_prism17S2
import ParityBlocks.Tab_prism17S3
import ParityBlocks.Tab_prism17S4
import ParityBlocks.Tab_prism17S5
import ParityBlocks.Tab_prism17S6
import ParityBlocks.Tab_prism17S7
import ParityBlocks.Hard
import ParityBlocks.Statement

/-!
# The two searches: the lists of graphs, and the hypotheses that they are complete

READ THIS.  `PairLists` (560 graphs, 057zzay section 3) and `PrismLists` (124 graphs and the prism, 057zzaz section 2) are the only hypotheses for the smallest numbers of rays.  They speak about finite sets of triples
only.  That none of the graphs fits in space is proved (`no_...`) (signs along paths, magnitudes; the last four in `Hard.lean`).
(057zzaz lists 172 graphs with repeats; 48 of them are the prism.)  The graphs are in the files Tab_*.lean, written by search/tables.py.
-/

open TriangleRules PathSigns ListedSigns

namespace ParityBlocks

/-- Graphs with 16 vertices. -/
def pair16 : List (List ℕ) := [pair16P0]
theorem no_pair16 : ∀ l ∈ pair16, Part 16 20 l := by
  unfold pair16
  refine List.forall_mem_cons.2 ⟨pair16P0_no, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

/-- Graphs with 19 vertices. -/
def pair19 : List (List ℕ) := [pair19P0, pair19S0]
theorem no_pair19 : ∀ l ∈ pair19, Part 19 29 l := by
  unfold pair19
  refine List.forall_mem_cons.2 ⟨pair19P0_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨pair19S0_no, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

/-- Graphs with 22 vertices. -/
def pair22 : List (List ℕ) := [pair22P0, pair22S0, pair22T0, hards]
theorem no_pair22 : ∀ l ∈ pair22, Part 22 39 l := by
  unfold pair22
  refine List.forall_mem_cons.2 ⟨pair22P0_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨pair22S0_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨pair22T0_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨⟨hard_refuted.1, hard_refuted.2⟩, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

/-- Graphs with 23 vertices. -/
def pair23 : List (List ℕ) := [pair23P0]
theorem no_pair23 : ∀ l ∈ pair23, Part 23 43 l := by
  unfold pair23
  refine List.forall_mem_cons.2 ⟨pair23P0_no, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

/-- Graphs with 24 vertices. -/
def pair24 : List (List ℕ) := [pair24P0, pair24S0, pair24T0]
theorem no_pair24 : ∀ l ∈ pair24, Part 24 46 l := by
  unfold pair24
  refine List.forall_mem_cons.2 ⟨pair24P0_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨pair24S0_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨pair24T0_no, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

/-- Graphs with 14 vertices. -/
def prism14 : List (List ℕ) := [prism14P0]
theorem no_prism14 : ∀ l ∈ prism14, Part 14 16 l := by
  unfold prism14
  refine List.forall_mem_cons.2 ⟨prism14P0_no, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

/-- Graphs with 15 vertices. -/
def prism15 : List (List ℕ) := [prism15P0]
theorem no_prism15 : ∀ l ∈ prism15, Part 15 18 l := by
  unfold prism15
  refine List.forall_mem_cons.2 ⟨prism15P0_no, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

/-- Graphs with 17 vertices. -/
def prism17 : List (List ℕ) := [prism17P0, prism17S0, prism17S1, prism17S2, prism17S3, prism17S4, prism17S5, prism17S6, prism17S7]
theorem no_prism17 : ∀ l ∈ prism17, Part 17 23 l := by
  unfold prism17
  refine List.forall_mem_cons.2 ⟨prism17P0_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨prism17S0_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨prism17S1_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨prism17S2_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨prism17S3_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨prism17S4_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨prism17S5_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨prism17S6_no, ?_⟩
  refine List.forall_mem_cons.2 ⟨prism17S7_no, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

/-- **The lists of 057zzay, section 3, are complete**; `t` bases, `p` rays of the boundary in one of them.  (The text also has six bases on ten rays; that row is excluded by counting.) -/
structure PairLists : Prop where
  eight : Complete 8 2 2 13 13 []
  ten : Complete 10 2 2 16 20 pair16
  twelve : Complete 12 2 2 19 29 pair19
  fourteen : Complete 14 2 2 22 39 pair22
  one : Complete 16 2 1 24 46 pair24
  zero : Complete 16 2 0 23 43 pair23

/-- **The lists of 057zzaz, section 2, are complete**: three rays with seven or nine bases, four rays with six, eight or ten. -/
structure PrismLists : Prop where
  seven : Complete 7 3 3 12 11 []
  nine : Complete 9 3 3 15 18 prism15
  six : Complete 6 4 4 11 10 []
  eight : Complete 8 4 4 14 16 prism14
  ten : CompleteButPrism 23 prism17

theorem lengths : ([pair16, pair19, pair22, pair23, pair24].map fun L => (L.map List.length).sum) = [1, 9, 95, 25, 430] ∧ ([prism14, prism15, prism17].map fun L => (L.map List.length).sum) = [8, 4, 112] := by decide +kernel

end ParityBlocks
