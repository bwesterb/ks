import TwelveUnknown.Count

/-! # Marked graphs: the finite problem of 072g and 072h

No vectors here.  `W` is the set of the unknown rays of one component.  A *mark* is a vertex with a right angle to a known ray, its *contact*; two adjacent
marks with the same contact are a *crossing pair* (their base contains the contact). -/

namespace TwelveUnknown

/-- A graph with marks and crossing pairs. -/
structure Marked (W : Type) where
  G : SimpleGraph W
  mark : W → Prop
  cross : W → W → Prop

namespace Marked
variable {W : Type} (M : Marked W)

/-- Three pairwise adjacent vertices: a base inside. -/
def Tri (a b c : W) : Prop := M.G.Adj a b ∧ M.G.Adj a c ∧ M.G.Adj b c

/-- **The conditions of 072g, section 1.** -/
structure Shape : Prop where
  conn : M.G.Connected
  /-- no four-cycle -/
  square : ∀ a b u v, a ≠ b → u ≠ v → M.G.Adj a u → M.G.Adj b u → M.G.Adj a v → ¬M.G.Adj b v
  two : ∀ v, ∃ a b, a ≠ b ∧ M.G.Adj v a ∧ M.G.Adj v b
  three : ∀ v, ¬M.mark v → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ M.G.Adj v a ∧ M.G.Adj v b ∧ M.G.Adj v c
  cross_adj : ∀ a b, M.cross a b → M.G.Adj a b
  cross_symm : ∀ a b, M.cross a b → M.cross b a
  cross_mark : ∀ a b, M.cross a b → M.mark a
  cross_unique : ∀ a b c, M.cross a b → M.cross a c → b = c
  cross_private : ∀ a b c, M.cross a b → M.G.Adj a c → ¬M.G.Adj b c
  covered : ∀ v, (∃ a b, M.Tri v a b) ∨ ∃ w, M.cross v w
  /-- no base of three marks -/
  base : ∀ a b c, M.Tri a b c → ¬(M.mark a ∧ M.mark b ∧ M.mark c)
  /-- at least two vertices without a mark -/
  unmarked : ∃ a b, a ≠ b ∧ ¬M.mark a ∧ ¬M.mark b

/-- `S` is a selection inside after the marks `β` have been blocked and the vertices `O` deleted: independent, in every base inside and every crossing pair
that is not blocked; only bases and pairs without deleted vertices count. -/
structure Fits (β O S : Set W) : Prop where
  avoid : ∀ v ∈ S, v ∉ β ∧ v ∉ O
  indep : ∀ v ∈ S, ∀ w ∈ S, ¬M.G.Adj v w
  bases : ∀ a b c, M.Tri a b c → a ∉ O → b ∉ O → c ∉ O → a ∈ S ∨ b ∈ S ∨ c ∈ S
  pairs : ∀ a b, M.cross a b → a ∉ O → b ∉ O → a ∉ β → a ∈ S ∨ b ∈ S

/-- **A bad mask** (072g, section 2): blocked marks, equal on the two ends of a crossing pair, that leave no selection. -/
structure Bad (β : Set W) : Prop where
  marks : ∀ v ∈ β, M.mark v
  equal : ∀ a b, M.cross a b → a ∈ β → b ∈ β
  stuck : ¬∃ S, M.Fits β ∅ S

/-- **The tests of 072g, section 2**, for `m` vertices. -/
structure Tests (m : ℕ) : Prop where
  /-- every vertex is essential for a bad mask -/
  essential : ∀ v, ∃ β, M.Bad β ∧ ∃ S, M.Fits β {v} S
  /-- 057zzg: no contact is forced to one -/
  zero : 8 ≤ m → ∀ i, M.mark i → ∃ β, M.Bad β ∧ i ∉ β
  /-- 051e: no contact is forced to zero -/
  one : 12 ≤ m → ∀ i, M.mark i → ∃ β, M.Bad β ∧ i ∈ β
  /-- 051c: any two contacts can be zero together -/
  zeros : 12 ≤ m → ∀ i j, M.mark i → M.mark j → ∃ β, M.Bad β ∧ i ∉ β ∧ j ∉ β
  /-- 051s: of two different contacts one can be one -/
  ones : m = 11 → ∀ i j u, i ≠ j → M.mark i → M.mark j → M.G.Adj u i → M.G.Adj u j → ∃ β, M.Bad β ∧ (i ∈ β ∨ j ∈ β)
  /-- 051f: 00 is not forbidden on two different pairs -/
  pair : m = 11 → ∀ i j u h, i ≠ j → M.mark i → M.mark j → M.G.Adj u i → M.G.Adj u j → M.mark h → h ≠ i → h ≠ j →
    ∃ β, M.Bad β ∧ h ∉ β ∧ (i ∉ β ∨ j ∉ β)

/-- `M` is, up to the names of the vertices, the marked graph on `0, …, n-1` with the edges `E`, the marks `B` and the crossing pairs `C`. -/
def IsCase (n : ℕ) (E : List (Fin n × Fin n)) (B : List (Fin n)) (C : List (Fin n × Fin n)) : Prop :=
  ∃ e : Fin n ≃ W, (∀ i j, M.G.Adj (e i) (e j) ↔ (i, j) ∈ E ∨ (j, i) ∈ E) ∧ (∀ i, M.mark (e i) ↔ i ∈ B) ∧
    ∀ i j, M.cross (e i) (e j) ↔ (i, j) ∈ C ∨ (j, i) ∈ C

/-- The vertices are in one crossing pair, or equal. -/
def Same (a b : W) : Prop := a = b ∨ M.cross a b

/-- 072h, section 2, first item: a vertex without a mark at the centre of two bases with marked leaves. -/
def Centre : Prop := ∃ x u v u' v', M.Tri x u v ∧ M.Tri x u' v' ∧ u ≠ u' ∧ u ≠ v' ∧ ¬M.mark x ∧ M.mark u ∧ M.mark v ∧ M.mark u' ∧ M.mark v'

/-- 072h, section 2, second item: three groups (single marks or crossing pairs), every two with a contact. -/
def Groups : Prop := ∃ a a' b b' c c', M.mark a ∧ M.mark b ∧ M.mark c ∧ M.Same a a' ∧ M.Same b b' ∧ M.Same c c' ∧ ¬M.Same a b ∧ ¬M.Same a c ∧ ¬M.Same b c ∧
  M.G.Adj a b ∧ M.G.Adj b' c ∧ M.G.Adj c' a'

end Marked

/-! ### The four markings that remain (072g, section 5) -/

/-- **Six** (`EKYW`): the bases `4 1 2` and `5 0 3` with `4` adjacent to `5`; the marks are `0, 1, 2, 3`. -/
def IsSix {W : Type} (M : Marked W) : Prop :=
  M.IsCase 6 [(4, 1), (4, 2), (1, 2), (5, 0), (5, 3), (0, 3), (4, 5)] [0, 1, 2, 3] []

/-- **Nine** (`H@Q@aUF`): the base `6 7 8` and the bases `6 2 3`, `7 1 4`, `8 0 5`. -/
def IsNine {W : Type} (M : Marked W) : Prop :=
  M.IsCase 9 [(6, 7), (6, 8), (7, 8), (6, 2), (6, 3), (2, 3), (7, 1), (7, 4), (1, 4), (8, 0), (8, 5), (0, 5)] [0, 1, 2, 3, 4, 5] []

/-- **Ten** (`IG?Gc?]wW`): `8` adjacent to `9`, the bases `8 4 5`, `8 3 6`, `9 1 2`, `9 0 7`. -/
def IsTen {W : Type} (M : Marked W) : Prop :=
  M.IsCase 10 [(8, 9), (8, 4), (8, 5), (4, 5), (8, 3), (8, 6), (3, 6), (9, 1), (9, 2), (1, 2), (9, 0), (9, 7), (0, 7)] [0, 1, 2, 3, 4, 5, 6, 7] []

/-- **Twelve** (`K@Q?WkiST@WB`): the ring `6 7 9 11 10 8` with the third slots `5 3 1 0 2 4`; the crossing pairs join opposite third slots. -/
def IsTwelve {W : Type} (M : Marked W) : Prop :=
  M.IsCase 12 [(6, 7), (7, 9), (9, 11), (11, 10), (10, 8), (8, 6), (5, 6), (5, 7), (3, 7), (3, 9), (1, 9), (1, 11), (0, 11), (0, 10), (2, 10), (2, 8), (4, 8), (4, 6),
    (0, 5), (1, 4), (2, 3)] [0, 1, 2, 3, 4, 5] [(0, 5), (1, 4), (2, 3)]

/-- What the search of 072g gives for a marked graph with `m` vertices. -/
def Outcome {W : Type} (M : Marked W) (m : ℕ) : Prop :=
  (m = 7 ∧ Generated M.G M.mark 4) ∨ (m = 10 ∧ Generated M.G M.mark 4) ∨ (m = 11 ∧ Generated M.G M.mark 6) ∨ (m = 12 ∧ Generated M.G M.mark 6) ∨
    (m = 6 ∧ IsSix M) ∨ (m = 9 ∧ IsNine M) ∨ (m = 10 ∧ IsTen M) ∨ (m = 12 ∧ IsTwelve M)

/-- **The table of 072g, section 4** (computed outside Lean, only ever a hypothesis): every marked graph with at most twelve vertices, the conditions of section 1
and the tests of section 2 is generated from one mark with the degrees of the table, or is one of the four markings. -/
def TableTwelve : Prop := ∀ (W : Type) [Fintype W] (M : Marked W), Fintype.card W ≤ 12 → M.Shape → M.Tests (Fintype.card W) → Outcome M (Fintype.card W)

/-- **The table of 072h, section 2** (computed outside Lean, only ever a hypothesis): the same with thirteen vertices, when the two further reductions do not apply. -/
def TableThirteen : Prop := ∀ (W : Type) [Fintype W] (M : Marked W), Fintype.card W = 13 → M.Shape → M.Tests 13 → ¬M.Centre → ¬M.Groups → Generated M.G M.mark 7

end TwelveUnknown
