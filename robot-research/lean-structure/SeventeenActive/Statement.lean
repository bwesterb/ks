import FifteenActive.Main

/-!
# Seventeen active rays: definitions (math-model 030 and 030b, real rays)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.
From `lean-rules`: `E` (Euclidean 3-space), `IsKS x` (a Kochen-Specker system), `orthGraph x`.
From `FifteenActive`: `IsGHZ y p C` (a GHZ proof: rays `y`, state `p`, contexts `C`), `Active y p w`
(the ray `w` is neither on the line of `p` nor at a right angle to it), `bases y` (all sets of three
pairwise orthogonal rays), `Placement` (the graph with fifteen active rays), `Enumeration` (its
computer search), `ex` (its coordinates).
-/

open scoped InnerProductSpace
open TriangleRules FifteenActive

namespace SeventeenActive

/-! ### The graph with sixteen active rays -/

/-- The seven contexts of three rays, labels 0 to 15. -/
def triples16 : Finset (Finset ℕ) :=
  {{0, 2, 4}, {0, 6, 10}, {3, 8, 11}, {10, 11, 12}, {5, 12, 13}, {9, 13, 14}, {7, 14, 15}}

/-- The five contexts of two rays. -/
def pairs16 : Finset (Finset ℕ) := {{0, 1}, {2, 3}, {4, 5}, {6, 7}, {8, 9}}

/-- The vectors `z 0, ..., z 15` with the state `p` are a placement of the graph: different rays, the
right angles in the twelve contexts, and `p` in the plane of each of the five pairs.  Nothing is said
about other right angles.  The text has one more edge, 1-15: it follows (`Placement16.extra`). -/
structure Placement16 (z : ℕ → E) (p : E) : Prop where
  state : p ≠ 0
  ne_zero : ∀ i ∈ Finset.range 16, z i ≠ 0
  not_parallel : ∀ i ∈ Finset.range 16, ∀ j ∈ Finset.range 16, i ≠ j → ∀ r : ℝ, z j ≠ r • z i
  triple : ∀ t ∈ triples16, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪z i, z j⟫_ℝ = 0
  pair : ∀ t ∈ pairs16, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪z i, z j⟫_ℝ = 0
  spans : ∀ t ∈ pairs16, p ∈ Submodule.span ℝ (z '' (t : Set ℕ))

/-! ### The result of the enumeration at sixteen, only ever a hypothesis -/

/-- The contexts that avoid the ray `w`, on the rays other than `w`. -/
def without {W : Type} (C : Set (Finset W)) (w : W) : Set (Finset {u // u ≠ w}) :=
  {t' | ∃ t ∈ C, w ∉ t ∧ ∀ u : {u // u ≠ w}, u ∈ t' ↔ u.1 ∈ t}

/-- "A GHZ proof with exactly sixteen rays, all active, with every orthogonal triple among its
contexts, and which is no longer a proof when any one ray and its contexts are deleted, is a
placement of the graph above."  This is the result of the search `classify 16`, `sixteen.py`. -/
def OnlyOne16 : Prop :=
  ∀ (W : Type) [Fintype W] (y : W → E) (p : E) (C : Set (Finset W)),
    IsGHZ y p C → (∀ w, Active y p w) → Fintype.card W = 16 → bases y ⊆ C →
    (∀ w, ¬IsGHZ (fun u : {u // u ≠ w} => y u.1) p (without C w)) →
    ∃ l : ℕ → W, Set.BijOn l (Finset.range 16) Set.univ ∧ Placement16 (fun i => y (l i)) p

/-! ### Exact coordinates of the graph with sixteen rays: `θ = (1 + √13)/2` -/

/-- `a + b θ` with whole `a`, `b` and `θ² = θ + 3`. -/
structure Zt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

/-- The number `θ = (1 + √13)/2`. -/
noncomputable def theta : ℝ := (1 + Real.sqrt 13) / 2

/-- The value of an element of `Zt`. -/
noncomputable def Zt.val (x : Zt) : ℝ := x.a + x.b * theta

/-- Coordinates for the form `3 x x' + 6 θ y y' + (4 θ - 6) z z'`: labels 0 to 15 the active rays, 16 to
20 the third rays of the five pairs, 21 the state, 22 the third ray for 1 and 15, 23 and 24 the
directions at right angles to the state and to 12, to 15. -/
def grZ : ℕ → Fin 3 → Zt
  | 0 => ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  | 1 => ![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩]
  | 2 => ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  | 3 => ![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]
  | 4 => ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]
  | 5 => ![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  | 6 => ![⟨0, 0⟩, ⟨0, -1⟩, ⟨3, 0⟩]
  | 7 => ![⟨-2, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩]
  | 8 => ![⟨0, -2⟩, ⟨5, -1⟩, ⟨2, 1⟩]
  | 9 => ![⟨-6, -2⟩, ⟨-1, -1⟩, ⟨-4, 1⟩]
  | 10 => ![⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩]
  | 11 => ![⟨0, -2⟩, ⟨-1, -1⟩, ⟨2, 1⟩]
  | 12 => ![⟨0, -2⟩, ⟨1, 0⟩, ⟨1, -1⟩]
  | 13 => ![⟨-6, 2⟩, ⟨-2, 1⟩, ⟨1, 2⟩]
  | 14 => ![⟨-6, -2⟩, ⟨1, 3⟩, ⟨-2, -1⟩]
  | 15 => ![⟨-3, -1⟩, ⟨-1, 0⟩, ⟨2, 1⟩]
  | 16 => ![⟨0, 0⟩, ⟨-1, 0⟩, ⟨2, 1⟩]
  | 17 => ![⟨0, -2⟩, ⟨0, 0⟩, ⟨2, 1⟩]
  | 18 => ![⟨0, -2⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  | 19 => ![⟨-6, -2⟩, ⟨-1, 1⟩, ⟨2, 1⟩]
  | 20 => ![⟨12, -2⟩, ⟨-2, -3⟩, ⟨13, 8⟩]
  | 21 => ![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩]
  | 22 => ![⟨0, -2⟩, ⟨1, 0⟩, ⟨-2, -1⟩]
  | 23 => ![⟨-6, 4⟩, ⟨1, 0⟩, ⟨-5, -1⟩]
  | 24 => ![⟨-12, 2⟩, ⟨-4, 3⟩, ⟨-1, -2⟩]
  | _ => ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]

/-! ### The closure of the example with fifteen rays -/

/-- The coordinates of the 53 rays of the closure; 0 to 19 are those of `FifteenActive.exZ`. -/
def clZ : ℕ → Fin 3 → Z4
  | 20 => ![⟨1, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 0⟩]
  | 21 => ![⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨-1, 0, 0, 0⟩]
  | 22 => ![⟨1, 0, -2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩]
  | 23 => ![⟨0, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | 24 => ![⟨0, 0, 0, 1⟩, ⟨1, 0, 1, 0⟩, ⟨0, 1, 0, 1⟩]
  | 25 => ![⟨1, 0, -1, 0⟩, ⟨0, -1, 0, -1⟩, ⟨-2, 0, -1, 0⟩]
  | 26 => ![⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩]
  | 27 => ![⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 1⟩, ⟨1, 0, 0, 0⟩]
  | 28 => ![⟨1, 0, -1, 0⟩, ⟨0, 3, 0, 0⟩, ⟨0, 0, 1, 0⟩]
  | 29 => ![⟨0, 0, 1, 0⟩, ⟨0, -3, 0, 0⟩, ⟨-1, 0, -2, 0⟩]
  | 30 => ![⟨1, 0, -2, 0⟩, ⟨0, 1, 0, -1⟩, ⟨-2, 0, 0, 0⟩]
  | 31 => ![⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩]
  | 32 => ![⟨3, 0, 1, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, -1, 0⟩]
  | 33 => ![⟨2, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩]
  | 34 => ![⟨1, 0, -2, 0⟩, ⟨0, 0, 0, -6⟩, ⟨1, 0, 0, 0⟩]
  | 35 => ![⟨1, 0, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, 0, 0⟩]
  | 36 => ![⟨0, 1, 0, 0⟩, ⟨2, 0, 1, 0⟩, ⟨0, -3, 0, 1⟩]
  | 37 => ![⟨0, 2, 0, 0⟩, ⟨-4, 0, 1, 0⟩, ⟨0, 2, 0, 3⟩]
  | 38 => ![⟨2, 0, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨-1, 0, 2, 0⟩]
  | 39 => ![⟨0, 1, 0, -1⟩, ⟨2, 0, 7, 0⟩, ⟨0, -5, 0, 0⟩]
  | 40 => ![⟨4, 0, 1, 0⟩, ⟨0, -3, 0, 0⟩, ⟨-2, 0, 6, 0⟩]
  | 41 => ![⟨4, 0, 0, 0⟩, ⟨0, 3, 0, 0⟩, ⟨-4, 0, 5, 0⟩]
  | 42 => ![⟨0, 1, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, 0, 2⟩]
  | 43 => ![⟨-2, 0, -3, 0⟩, ⟨0, 0, 0, -5⟩, ⟨1, 0, 1, 0⟩]
  | 44 => ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨-1, 0, 1, 0⟩]
  | 45 => ![⟨2, 0, -1, 0⟩, ⟨0, -1, 0, -4⟩, ⟨0, 0, 2, 0⟩]
  | 46 => ![⟨-7, 0, -5, 0⟩, ⟨0, 5, 0, -1⟩, ⟨-2, 0, 4, 0⟩]
  | 47 => ![⟨1, 0, 0, 0⟩, ⟨0, -1, 0, -1⟩, ⟨0, 0, 1, 0⟩]
  | 48 => ![⟨1, 0, 2, 0⟩, ⟨0, 1, 0, 3⟩, ⟨0, 0, -3, 0⟩]
  | 49 => ![⟨2, 0, 0, 0⟩, ⟨0, 3, 0, 0⟩, ⟨-2, 0, 1, 0⟩]
  | 50 => ![⟨5, 0, -1, 0⟩, ⟨0, -3, 0, -6⟩, ⟨-1, 0, 6, 0⟩]
  | 51 => ![⟨5, 0, 3, 0⟩, ⟨0, -3, 0, 0⟩, ⟨1, 0, -2, 0⟩]
  | 52 => ![⟨4, 0, -2, 0⟩, ⟨0, 15, 0, 0⟩, ⟨-8, 0, 3, 0⟩]
  | i => exZ i

/-- The rays of the closure. -/
noncomputable def cl (i : ℕ) : E := !₂[(clZ i 0).val, (clZ i 1).val, (clZ i 2).val]

/-- The 26 active labels of the closure: the fifteen and eleven more. -/
def actC : Finset ℕ := actives ∪ {20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30}
/-- The 26 labels at a right angle to the state 19. -/
def horC : Finset ℕ :=
  {8, 10, 15, 18, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52}
/-- The active and the horizontal 1s of a colouring of the closure with the state at 0. -/
def onesC : Finset ℕ := {0, 6, 11, 14, 17}
/-- See `onesC`. -/
def korsC : Finset ℕ := {8, 10, 32, 33, 35, 38, 41, 43, 44, 46, 48, 49, 51}

/-! ### Tables of right angles (row `i`, bit `j`), checked in Lean against the coordinates -/

/-- The table of the closure. -/
def rowsC : List ℕ :=
  [2149580830, 8594128997, 34368133123, 1180049, 274894708745, 1602, 269525026, 2824,
    137439477896, 3232, 1099512152608, 4398080070276, 17592253351940, 49232, 335888,
    2199023788096, 413696, 140737623691272, 70368744783872, 9007197107553536, 562950758858824,
    2147483649, 8589934594, 34359738372, 274877906960, 4398046513152, 17592186048512,
    140737488486400, 2251800888475712, 562949954469888, 2251800082120704, 4297588737,
    2148007936, 17184587778, 8590458880, 68728389636, 34360262656, 524544, 549773115408,
    274878431232, 525312, 557056, 8796127102976, 4398047035392, 35184439726080, 17592186568704,
    786432, 281475111583744, 140737488879616, 1125900445286400, 562949953945600,
    4503600970072064, 2251799814209536]

/-- The table of the graph with sixteen rays. -/
def rowsG : List ℕ :=
  [66646, 4292609, 131097, 133380, 262181, 4468752, 525441, 573504, 1051144, 1073408, 6209,
    5384, 8399904, 21024, 41600, 20988034, 2097155, 2097164, 2097200, 2097344, 2097920,
    27197440, 32802, 2101248, 2129920]

end SeventeenActive
