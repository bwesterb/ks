import SeventeenActive.Main

/-!
# Eighteen active rays: definitions (math-model 030c, real rays)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.
From `lean-rules`: `E` (Euclidean 3-space), `IsKS x` (a Kochen-Specker system), `orthGraph x`.
From `FifteenActive`: `IsGHZ y p C` (a GHZ proof: rays `y`, state `p`, contexts `C`), `Active y p w`
(the ray `w` is neither on the line of `p` nor at a right angle to it), `bases y` (all sets of three
pairwise orthogonal rays), `Enumeration` (the search at 15).  From `SeventeenActive`: `Placement16`,
`OnlyOne16` (the search at 16), `without C w` (the contexts that avoid `w`), `bit rows i j` (row `i`,
bit `j` of a table of right angles).
-/

open scoped InnerProductSpace
open TriangleRules FifteenActive

namespace EighteenActive

/-! ### A selection -/

/-- Two active rays at a right angle whose plane contains `p`: "a pair spanning `v`" in the text. -/
def SpanPair {W : Type} (y : W → E) (p : E) (b d : W) : Prop :=
  Active y p b ∧ Active y p d ∧ ⟪y b, y d⟫_ℝ = 0 ∧ p ∈ Submodule.span ℝ {y b, y d}

/-- **A selection** `S`: a set of active rays with a member in every active base, such that the four
conflicts of the text do not occur. -/
structure Selection {W : Type} (y : W → E) (p : E) (S : Set W) : Prop where
  active : ∀ a ∈ S, Active y p a
  hits : ∀ t ∈ bases y, (∀ a ∈ t, Active y p a) → ∃ a ∈ t, a ∈ S
  /-- 1. No two rays of `S` are at a right angle. -/
  one : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪y a, y b⟫_ℝ ≠ 0
  /-- 2. The horizontal perpendiculars `h` of `a` and `k` of `b` are not at a right angle. -/
  two : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ h k : E, h ≠ 0 → k ≠ 0 → ⟪h, p⟫_ℝ = 0 → ⟪k, p⟫_ℝ = 0 →
    ⟪h, y a⟫_ℝ = 0 → ⟪k, y b⟫_ℝ = 0 → ⟪h, k⟫_ℝ ≠ 0
  /-- 3. The third ray `h` of a pair spanning `p` outside `S` is at a right angle to no ray of `S`. -/
  three : ∀ a ∈ S, ∀ b d, SpanPair y p b d → b ∉ S → d ∉ S → ∀ h : E, h ≠ 0 → ⟪h, y b⟫_ℝ = 0 →
    ⟪h, y d⟫_ℝ = 0 → ⟪h, y a⟫_ℝ ≠ 0
  /-- 4. The third rays of two such pairs without a common ray are not at a right angle. -/
  four : ∀ b d b' d', SpanPair y p b d → SpanPair y p b' d' → b ∉ S → d ∉ S → b' ∉ S → d' ∉ S →
    b ≠ b' → b ≠ d' → d ≠ b' → d ≠ d' → ∀ h k : E, h ≠ 0 → k ≠ 0 → ⟪h, y b⟫_ℝ = 0 →
    ⟪h, y d⟫_ℝ = 0 → ⟪k, y b'⟫_ℝ = 0 → ⟪k, y d'⟫_ℝ = 0 → ⟪h, k⟫_ℝ ≠ 0

/-! ### The search at seventeen, only ever a hypothesis -/

/-- "A GHZ proof with exactly `N` rays, all active, with every orthogonal triple among its contexts, and
which is no longer a proof when any one ray and its contexts are deleted." -/
structure Minimal (N : ℕ) {W : Type} [Fintype W] (y : W → E) (p : E) (C : Set (Finset W)) : Prop where
  ghz : IsGHZ y p C
  active : ∀ w, Active y p w
  card : Fintype.card W = N
  bases : bases y ⊆ C
  least : ∀ w, ¬IsGHZ (fun u : {u // u ≠ w} => y u.1) p (SeventeenActive.without C w)

/-- "Every minimal proof with seventeen rays has a selection": all that the main theorem uses. -/
def SelectionAt17 : Prop :=
  ∀ (W : Type) [Fintype W] (y : W → E) (p : E) (C : Set (Finset W)), Minimal 17 y p C →
    ∃ S : Set W, Selection y p S

/-- One line of the output of the search at 17: the number `k` of pairs kept, the right angles between
the labels 0 to 16 (row `i`, bit `j`), and the selection printed for it.  The pairs kept are 0-1,
2-3, ..., `(2k-2)`-`(2k-1)`. -/
structure Case where
  k : ℕ
  rows : List ℕ
  chosen : Finset ℕ
  deriving DecidableEq

/-- The vectors `z 0, ..., z 16` with the state `p` are a placement of the graph `g`: different active
rays, the right angles of `g` (there may be others), *no orthogonal triple that is not a triangle of
`g`*, and `p` in the plane of each pair kept (other pairs may span `p` too). -/
structure Placement17 (g : Case) (z : ℕ → E) (p : E) : Prop where
  state : p ≠ 0
  ne_zero : ∀ i < 17, z i ≠ 0
  not_parallel : ∀ i < 17, ∀ j < 17, i ≠ j → ∀ r : ℝ, z j ≠ r • z i
  active : ∀ i < 17, Active z p i
  orth : ∀ i < 17, ∀ j < 17, SeventeenActive.bit g.rows i j = true → ⟪z i, z j⟫_ℝ = 0
  triple : ∀ i < 17, ∀ j < 17, ∀ m < 17, i ≠ j → i ≠ m → j ≠ m → ⟪z i, z j⟫_ℝ = 0 →
    ⟪z i, z m⟫_ℝ = 0 → ⟪z j, z m⟫_ℝ = 0 → SeventeenActive.bit g.rows i j = true ∧
      SeventeenActive.bit g.rows i m = true ∧ SeventeenActive.bit g.rows j m = true
  spans : ∀ i < g.k, p ∈ Submodule.span ℝ {z (2 * i), z (2 * i + 1)}

/-- **The search at 17** with result `L`: every minimal proof with seventeen rays is a placement of a
graph of the list.  (`classify 17`, `seventeen.py`: 16765 first survivors, 57 graphs left.) -/
def Search17 (L : List Case) : Prop :=
  ∀ (W : Type) [Fintype W] (y : W → E) (p : E) (C : Set (Finset W)), Minimal 17 y p C →
    ∃ g ∈ L, ∃ l : ℕ → W, Set.BijOn l (Set.Iio 17) Set.univ ∧ Placement17 g (fun i => y (l i)) p

/-- **The interval tests at 17**: in every placement of a graph of the list the printed set is a
selection. -/
def Witnessed (L : List Case) : Prop :=
  ∀ g ∈ L, ∀ (z : ℕ → E) (p : E), Placement17 g z p →
    Selection (fun i : Fin 17 => z i) p {i | (i : ℕ) ∈ g.chosen}

/-! ### One more ray beside the graph with sixteen -/

/-- Coordinates as in `SeventeenActive.grZ` (0 to 24).  25 to 28: the directions at right angles to the
state and to 10, 11, 13, 14; 29 to 34: the partners of 10 to 15, in the plane of that ray and the
state; 35: at right angles to the state and to 22. -/
def grX : ℕ → Fin 3 → SeventeenActive.Zt
  | 25 => ![⟨0, 6⟩, ⟨-2, -1⟩, ⟨1, 2⟩]
  | 26 => ![⟨6, 2⟩, ⟨-5, 1⟩, ⟨4, -1⟩]
  | 27 => ![⟨-6, -8⟩, ⟨7, 0⟩, ⟨-5, -1⟩]
  | 28 => ![⟨24, 14⟩, ⟨4, 1⟩, ⟨-29, -22⟩]
  | 29 => ![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, -1⟩]
  | 30 => ![⟨-6, 4⟩, ⟨-3, 4⟩, ⟨3, 9⟩]
  | 31 => ![⟨0, 2⟩, ⟨4, 1⟩, ⟨1, 2⟩]
  | 32 => ![⟨-6, -8⟩, ⟨-5, -6⟩, ⟨1, -1⟩]
  | 33 => ![⟨0, 4⟩, ⟨-1, 2⟩, ⟨5, 1⟩]
  | 34 => ![⟨0, 2⟩, ⟨2, 3⟩, ⟨5, 4⟩]
  | 35 => ![⟨-6, -8⟩, ⟨2, -1⟩, ⟨8, 7⟩]
  | i => SeventeenActive.grZ i

/-- The table of right angles of `grX`, checked in Lean. -/
def rowsX : List ℕ :=
  [66646, 4292609, 131097, 133380, 262181, 4468752, 525441, 573504, 1051144, 1073408, 570431553,
    1140856072, 19335752736, 4429206048, 8858411648, 17200857218, 2097155, 2097164, 2097200, 2097344,
    2097920, 34890252288, 34359771170, 2149584896, 17181999104, 538969088, 1075841024, 4297072640,
    8592048128, 33555456, 67110912, 8392704, 134225920, 268451840, 16814080, 6291456]

/-- The active labels when the seventeenth ray has the label `z`, and the 1s of the colouring. -/
def actX (z : ℕ) : Finset ℕ := insert z (Finset.range 16)
/-- See `actX`. -/
def onesX : ℕ → Finset ℕ
  | 22 => {0, 3, 7, 9, 12, 22}
  | _ => {0, 3, 9, 12, 15}
/-- See `actX`: the horizontal 1s. -/
def korsX : ℕ → Finset ℕ
  | 22 => {18}
  | 29 => {18, 19, 25}
  | 30 => {18, 19, 26}
  | 32 => {18, 19, 27}
  | 33 => {18, 19, 28}
  | _ => {18, 19}

end EighteenActive
