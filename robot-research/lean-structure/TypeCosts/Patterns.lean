import TypeCosts.Statement
import SevenApart.Statement

/-!
# The nine patterns of 057b: definitions

`NinePatterns` is the result of the computer search of 057b, section 1 (`equalities.py`, `equality_search.cpp`,
`equality_patterns.txt`): a statement about finite graphs.  It is only ever a hypothesis.  Letters `A, B, …, Q` are the numbers
`0, 1, …, 16`.
-/

open SevenApart (NoSquare)

namespace TypeCosts

/-- Six triples and the added edges; the points are the numbers below `size`. -/
structure Pattern where
  size : ℕ
  triples : List (ℕ × ℕ × ℕ)
  added : List (ℕ × ℕ)

/-- The first two triples are `ABC`, `ADE` in every pattern. -/
def patterns : List Pattern :=
  [ -- 1: AFG HIJ KLM NOP : BH BK CN DI DO EL FJ GM GP HP IM
    ⟨16, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (7, 8, 9), (10, 11, 12), (13, 14, 15)],
      [(1, 7), (1, 10), (2, 13), (3, 8), (3, 14), (4, 11), (5, 9), (6, 12), (6, 15), (7, 15), (8, 12)]⟩,
    -- 2: AFG HIJ KLM NOP : BH CK CN DL EI EO FJ FM GP JN MO
    ⟨16, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (7, 8, 9), (10, 11, 12), (13, 14, 15)],
      [(1, 7), (2, 10), (2, 13), (3, 11), (4, 8), (4, 14), (5, 9), (5, 12), (6, 15), (9, 13), (12, 14)]⟩,
    -- 3: FGH FIJ KLM KNO : BG BL CI CN DJ DO EH EM FK
    ⟨15, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (5, 8, 9), (10, 11, 12), (10, 13, 14)],
      [(1, 6), (1, 11), (2, 8), (2, 13), (3, 9), (3, 14), (4, 7), (4, 12), (5, 10)]⟩,
    -- 4: FGH FIJ KLM NOP : BG BK CI CN DJ DO EH EL FM FP
    ⟨16, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (5, 8, 9), (10, 11, 12), (13, 14, 15)],
      [(1, 6), (1, 10), (2, 8), (2, 13), (3, 9), (3, 14), (4, 7), (4, 11), (5, 12), (5, 15)]⟩,
    -- 5: FGH IJK LMN OPQ : BF BI CL CO DG DM EJ EP FN GK HQ KO NP
    ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
      [(1, 5), (1, 8), (2, 11), (2, 14), (3, 6), (3, 12), (4, 9), (4, 15), (5, 13), (6, 10), (7, 16), (10, 14), (13, 15)]⟩,
    -- 6: FGH IJK LMN OPQ : BF BI CL CO DM DP EG EJ FN GQ HK IQ JN
    ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
      [(1, 5), (1, 8), (2, 11), (2, 14), (3, 12), (3, 15), (4, 6), (4, 9), (5, 13), (6, 16), (7, 10), (8, 16), (9, 13)]⟩,
    -- 7: FGH IJK LMN OPQ : BF BI CL CO DM DP EG EJ HK NQ
    ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
      [(1, 5), (1, 8), (2, 11), (2, 14), (3, 12), (3, 15), (4, 6), (4, 9), (7, 10), (13, 16)]⟩,
    -- 8: FGH IJK LMN OPQ : BF BI CL CO DM DP EG HJ HL HP KM KO NQ
    ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
      [(1, 5), (1, 8), (2, 11), (2, 14), (3, 12), (3, 15), (4, 6), (7, 9), (7, 11), (7, 15), (10, 12), (10, 14), (13, 16)]⟩,
    -- 9: FGH IJK LMN OPQ : BF BI CL CO DM EG EJ FN GP HK IP JN NQ
    ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
      [(1, 5), (1, 8), (2, 11), (2, 14), (3, 12), (4, 6), (4, 9), (5, 13), (6, 15), (7, 10), (8, 15), (9, 13), (13, 16)]⟩ ]

/-- Pattern 7. -/
def seventh : Pattern :=
  ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
    [(1, 5), (1, 8), (2, 11), (2, 14), (3, 12), (3, 15), (4, 6), (4, 9), (7, 10), (13, 16)]⟩

/-- The names `φ` show the pattern `P` in the graph `G` with the list `F` and the terminals `u, v`: different letters are different points,
`F` consists of the triples of `P`, the terminals are `B, D` in some order, and the added edges are edges.  (More edges are allowed.) -/
structure Shows {W : Type} (G : SimpleGraph W) (F : Finset (Finset W)) (u v : W) (P : Pattern) (φ : ℕ → W) : Prop where
  inj : ∀ i j, i < P.size → j < P.size → φ i = φ j → i = j
  list : ∀ t, t ∈ F ↔ ∃ s ∈ P.triples, ∀ w, w ∈ t ↔ w = φ s.1 ∨ w = φ s.2.1 ∨ w = φ s.2.2
  ends : u = φ 1 ∧ v = φ 3 ∨ u = φ 3 ∧ v = φ 1
  adj : ∀ e ∈ P.added, G.Adj (φ e.1) (φ e.2)

/-- **The computed classification** (057b, section 1): in a graph without a 4-cycle, six triangles that force `u = v`, where `u` can be 1,
show one of the nine patterns. -/
def NinePatterns : Prop :=
  ∀ (W : Type) (G : SimpleGraph W) (F : Finset (Finset W)) (u v : W), NoSquare G → (∀ t ∈ F, G.IsNClique 3 t) → F.card = 6 → u ≠ v →
    ¬Occurs G F u v true false → ¬Occurs G F u v false true → (∃ c, Colours G F c ∧ u ∈ c) → ∃ P ∈ patterns, ∃ φ, Shows G F u v P φ

end TypeCosts
