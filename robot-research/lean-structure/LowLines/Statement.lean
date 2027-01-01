import OrdinaryInteriors.Patterns
import HigherCounts.Statement
import IntegralTurns.Statement
import ExtraPairThirty.Main

/-! # Twelve bases on 29 covered rays need 62 right angles (math-model 066f)

Goal: `IntegralTurns.TwentySix`, which other libraries have as a hypothesis, and the exclusion of the lines 21 and 22 of `flat12.txt` at any number of extra pairs. -/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away side
open TwoThreefold (bases mul Place)
open OrdinaryInteriors (Arranged line outside Form remaining)

namespace LowLines

/-! ### The runs -/

/-- **The restriction of section 2** for a frame `p`: `t` its base, `outside G t` the ordinary rays at a right angle to none of its rays (the *ordinary interiors*).  A base `A`
without a ray of the frame contains an ordinary ray `z` that is a neighbour of an axis, and exactly one ordinary interior `y`; a second base `D` with `y` and without a ray of
the frame contains exactly `d` ordinary interiors. -/
def Restricted {V : Type} [Fintype V] (G : SimpleGraph V) (p : Fin 3 → V) (d : ℕ) : Prop :=
  ∃ A ∈ bases G, ∃ D ∈ bases G, A ≠ D ∧ (∀ i, p i ∉ A) ∧ (∀ i, p i ∉ D) ∧ (∃ z ∈ A, mul G z = 2 ∧ ∃ i, G.Adj (p i) z) ∧
    (∃ y ∈ A, y ∈ D ∧ y ∈ outside G (Finset.univ.image p)) ∧ (A ∩ outside G (Finset.univ.image p)).card = 1 ∧ (D ∩ outside G (Finset.univ.image p)).card = d

/-- **A run of `three_edges.py`**: among the forms of 056av with 29 rays and three ordinary interiors there is none with this restriction. -/
def NoRestricted (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), Form G place p l 29 3 → ¬Restricted G p d

/-- The two rows of the table: line 21 (3,098 forms; 21,858,959 nodes) and line 22 (12,121 forms; 93,176,244 nodes). -/
structure Runs : Prop where
  line21 : NoRestricted 3
  line22 : NoRestricted 2

/-! ### The earlier bounds -/

/-- **The lower bounds of 056r** for the 33 lines that 056av leaves (the table of `blocked_candidates.py` as `three_edges.py` reads it): line, least number of extra pairs. -/
def table : List (ℕ × ℕ) := [(5, 25), (6, 26), (8, 25), (16, 26), (17, 25), (21, 25), (22, 25), (23, 26), (24, 26), (25, 26), (26, 26), (30, 26), (31, 27), (32, 27), (33, 27),
  (35, 26), (36, 26), (37, 26), (38, 26), (39, 26), (40, 27), (41, 27), (43, 26), (44, 27), (45, 28), (46, 26), (47, 26), (48, 27), (49, 28), (50, 27), (51, 27), (52, 28),
  (53, 28)]

/-- **The earlier results.** -/
structure Cited : Prop where
  /-- 056x -/
  twelve : TwelveThroughThirty.TwelveBases
  /-- 056ag -/
  flat : FlatTwelve.Flat
  /-- 056av: what its library uses -/
  searches : OrdinaryInteriors.Searches
  earlier : OrdinaryInteriors.Earlier
  /-- `flat-data/check.py`: the list of 53 lines is complete -/
  complete : OrdinaryInteriors.ListComplete
  /-- 056r, its bounds line by line -/
  bounds : ∀ q ∈ table, HigherCounts.AtLeast q.1 q.2
  /-- 066: a ring of five and a path of two edges, a ring of six and an edge -/
  rings : HigherCounts.AtLeast 5 26 ∧ HigherCounts.AtLeast 8 26
  /-- 066b: a ring of seven -/
  seven : HigherCounts.AtLeast 17 26

end LowLines
