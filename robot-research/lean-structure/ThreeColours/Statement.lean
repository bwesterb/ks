import SevenAndThree.Statement
import ThreeSquares.Statement

/-!
# Proper three-colourings of families covered by bases: definitions and statements (math-model 073, 073b, 073c)

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles
between the rays `x v`); `RealRays x`: nonzero vectors on different lines; `NoSquare G`: two different vertices have at most one common neighbour; `cosSq u v`: the squared cosine.
A base of `x` is a triangle of `orthGraph x`; a proper three-colouring is `(orthGraph x).Colorable 3`.
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

/-! ### Coverage and the searches -/

/-- Every vertex is in a triangle. -/
def Covered {V : Type} (G : SimpleGraph V) : Prop := ∀ v, ∃ t, G.IsNClique 3 t ∧ v ∈ t

/-- **The equations of `squared_intervals.hpp`** for numbers `c v w`, one for each pair of different vertices (073, section 2).
Weaker than the text on purpose, as in the program: the rule for right angles only for those in no triangle, the path rule only for paths without a right angle `p y` or `x q`. -/
structure CosSystem {V : Type} (G : SimpleGraph V) (c : V → V → ℝ) : Prop where
  symm : ∀ v w, c v w = c w v
  nonneg : ∀ v w, 0 ≤ c v w
  le_one : ∀ v w, c v w ≤ 1
  edge : ∀ v w, G.Adj v w → c v w = 0
  base : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ∀ u, u ≠ x → u ≠ y → u ≠ z → c u x + c u y + c u z = 1
  pair : ∀ x y, G.Adj x y → (∀ z, ¬(G.Adj x z ∧ G.Adj y z)) → ∀ u, u ≠ x → u ≠ y → c u x + c u y ≤ 1
  path : ∀ p x y q, G.Adj p x → G.Adj x y → G.Adj y q → p ≠ y → p ≠ q → x ≠ q → ¬G.Adj p y → ¬G.Adj x q → c p q = (1 - c p y) * (1 - c x q)

/-- The graph on `0, …, n-1` given by neighbour masks: bit `j` of entry `i` says that `i` and `j` are joined. -/
def maskGraph (n : ℕ) (g : List ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((g.getD i 0).testBit j || (g.getD j 0).testBit i) = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Bool.or_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (g : List ℕ) : DecidableRel (maskGraph n g).Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ _ = true))

/-- **What the pipeline `low_degree_mates | covered_colours` says for `n` vertices when it prints the list `L`**: a square-free graph covered by triangles without a proper three-colouring, for which the
equations have a solution, is one of the printed graphs, up to isomorphism.  (The program refutes the equations with intervals rounded outwards; graphs it cannot refute are printed.) -/
def Survivors (n : ℕ) (L : List (List ℕ)) : Prop := ∀ G : SimpleGraph (Fin n), NoSquare G → Covered G → ¬G.Colorable 3 → (∃ c, CosSystem G c) → ∃ g ∈ L, Nonempty (G ≃g maskGraph n g)

/-- **The search of 073 through 16 vertices** (a hypothesis): nothing is printed. -/
def Search16 : Prop := ∀ n ≤ 16, Survivors n []

/-! ### 073 -/

/-- **073, the first statement**: every covered family of at most 16 rays has a proper three-colouring.  Letter for letter `SphericalMixtures.ThreeColours16`. -/
def ThreeColours16 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RealRays x → Covered (orthGraph x) → Fintype.card V ≤ 16 → (orthGraph x).Colorable 3

/-- **A KS colouring**: `c` is the set of ones; no two are joined, and every triangle has one. -/
structure IsColouring {V : Type} (G : SimpleGraph V) (c : Finset V) : Prop where
  apart : ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w
  meets : ∀ t, G.IsNClique 3 t → ∃ v ∈ t, v ∈ c

/-- An integer vector in `E`. -/
noncomputable def rv (z : Fin 3 → ℤ) : E := !₂[(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ)]

/-- **The thirteen Yu–Oh rays**: the nonzero triples in `{-1, 0, 1}` up to sign, in the order of `seventeen.py`. -/
def poles : Fin 13 → Fin 3 → ℤ :=
  ![![0, 0, 1], ![0, 1, -1], ![0, 1, 0], ![0, 1, 1], ![1, -1, -1], ![1, -1, 0], ![1, -1, 1], ![1, 0, -1], ![1, 0, 0], ![1, 0, 1], ![1, 1, -1], ![1, 1, 0], ![1, 1, 1]]

/-- The body diagonals `(1,-1,-1), (1,-1,1), (1,1,-1), (1,1,1)`. -/
def body : Fin 4 → Fin 13 := ![4, 6, 10, 12]

/-- The body diagonal `i` with the chosen coordinate `a i` multiplied by `-2`. -/
def extraRay (a : Fin 4 → Fin 3) (i : Fin 4) : Fin 3 → ℤ := fun k => if k = a i then -2 * poles (body i) k else poles (body i) k

/-- **The seventeen rays of the choice `a`**: the thirteen poles, then the four extra rays. -/
def rays (a : Fin 4 → Fin 3) (i : Fin 17) : Fin 3 → ℤ := if h : i.val < 13 then poles ⟨i, h⟩ else extraRay a ⟨i - 13, by omega⟩

/-- The family of the choice `a` in space. -/
noncomputable def shape (a : Fin 4 → Fin 3) : Fin 17 → E := fun i => rv (rays a i)

/-- `x` is the family `y` up to the names of the rays (`e`), an isometry `U` and the lengths. -/
def IsCopy {V W : Type} (x : V → E) (y : W → E) : Prop := ∃ (e : W ≃ V) (U : E ≃ₗᵢ[ℝ] E), ∀ i, ∃ r : ℝ, x (e i) = r • U (y i)

/-- **The six choices of the table**: 0000, 0001, 0011, 0012, 0022, 0120. -/
def six : Fin 6 → Fin 4 → Fin 3 := ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 0, 1, 2], ![0, 0, 2, 2], ![0, 1, 2, 0]]

/-- The last column of the table. -/
def sixCount : Fin 6 → ℕ := ![3, 24, 6, 24, 12, 12]

/-- **The printed list for 17 vertices** (`low_degree_mates --list 17 | covered_colours`), eleven graphs. -/
def rows17 : List (List ℕ) := [
  [126, 1925, 6147, 40977, 9, 81985, 33, 73986, 130, 50178, 514, 28676, 100356, 18568, 10784, 70152, 37024],
  [126, 389, 34307, 10257, 9, 20545, 33, 6402, 24706, 13316, 516, 102536, 2720, 17160, 41248, 83972, 34816],
  [126, 389, 40963, 2577, 9, 5185, 33, 1794, 6274, 25736, 98976, 37128, 10528, 20996, 8704, 68612, 33792],
  [126, 389, 40963, 2577, 9, 5185, 33, 1794, 6274, 25736, 33440, 102664, 10528, 20996, 8704, 68612, 34816],
  [126, 389, 18435, 33297, 9, 5185, 33, 1794, 36994, 3208, 17056, 12804, 10528, 6144, 99332, 82184, 49152],
  [30, 101, 387, 34321, 14345, 25154, 100386, 2820, 41092, 1192, 520, 4304, 2064, 16688, 8224, 65864, 32832],
  [30, 101, 387, 34321, 14345, 25154, 34850, 106756, 2692, 1320, 520, 4432, 2064, 16560, 8224, 65736, 32896],
  [30, 2149, 16771, 1553, 36873, 33346, 34, 4868, 132, 1192, 18952, 13314, 10384, 6144, 99332, 81968, 49152],
  [30, 101, 18435, 33169, 4617, 1730, 36898, 2344, 136, 17456, 544, 12420, 10320, 6144, 98820, 81992, 49152],
  [30, 101, 16899, 1425, 36873, 4290, 33826, 16680, 136, 15364, 2632, 1536, 8752, 4608, 98436, 82000, 49152],
  [30, 101, 4227, 8465, 33801, 33090, 9250, 3844, 680, 384, 2256, 1152, 122884, 20552, 12288, 69680, 36864]]

/-- **The search of 073 with 17 vertices** (a hypothesis). -/
def Search17 : Prop := Survivors 17 rows17

/-- **073, the second statement**: with 17 covered rays the exceptions are exactly the six shapes. -/
def Seventeen : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RealRays x → Fintype.card V = 17 → ((Covered (orthGraph x) ∧ ¬(orthGraph x).Colorable 3) ↔ ∃ k, IsCopy x (shape (six k)))

/-- **All 81 choices work**: different real rays, covered, no proper three-colouring, but a KS colouring. -/
def AllChoices : Prop := ∀ a, RealRays (shape a) ∧ Covered (orthGraph (shape a)) ∧ ¬(orthGraph (shape a)).Colorable 3 ∧ ∃ c, IsColouring (orthGraph (shape a)) c

open Classical in
/-- **The table**: every choice has exactly one of the six shapes, and `sixCount k` choices have the shape `k`. -/
def SixShapes : Prop := (∀ a, ∃! k, IsCopy (shape a) (shape (six k))) ∧ ∀ k, (Finset.univ.filter fun a => IsCopy (shape a) (shape (six k))).card = sixCount k

/-- **All rigid**, stronger than the text: different rays with the right angles of the choice `a`, the one between the two face diagonals `(0,1,-1)`, `(0,1,1)` not required, are the rays of the choice `a`
up to an isometry and lengths. -/
def Rigid : Prop := ∀ (a : Fin 4 → Fin 3) (x : Fin 17 → E), RealRays x → (∀ i j, (i, j) ≠ (1, 3) → (i, j) ≠ (3, 1) → (orthGraph (shape a)).Adj i j → ⟪x i, x j⟫_ℝ = 0) →
  ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, ∃ r : ℝ, x i = r • U (shape a i)

/-- **073, section 3**: thirteen different rays with the right angles of the poles except perhaps the one between `(0,1,-1)` and `(0,1,1)` are the thirteen poles up to an isometry and lengths. -/
def MissingPair : Prop := ∀ x : Fin 13 → E, RealRays x → (∀ i j, (i, j) ≠ (1, 3) → (i, j) ≠ (3, 1) → (orthGraph fun k => rv (poles k)).Adj i j → ⟪x i, x j⟫_ℝ = 0) →
  ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, ∃ r : ℝ, x i = r • U (rv (poles i))

/-- **Coverage matters**: the poles alone have no proper three-colouring; and no KS colouring selects two body diagonals. -/
def PolesFail : Prop := ¬(orthGraph fun k => rv (poles k)).Colorable 3 ∧ ∀ c, IsColouring (orthGraph fun k => rv (poles k)) c → ∀ i j, body i ∈ c → body j ∈ c → i = j

/-- **The colourings written down in 073**: the first axis; one of `(1,1,0)`, `(1,-1,0)`; one of `(1,0,1)`, `(1,0,-1)`; and every extra ray whose face diagonal was not selected. -/
def textColouring (a : Fin 4 → Fin 3) (s t : Bool) : Finset (Fin 17) :=
  let old : Finset (Fin 17) := {8, if s then 11 else 5, if t then 9 else 7}
  old ∪ Finset.univ.filter fun i => 13 ≤ i.val ∧ ∀ f ∈ old, f = 8 ∨ rays a i 0 * rays a f 0 + rays a i 1 * rays a f 1 + rays a i 2 * rays a f 2 ≠ 0

/-- They are KS colourings. -/
def TextColourings : Prop := ∀ a s t, IsColouring (orthGraph (shape a)) (textColouring a s t)

/-- **Any one label of a proper three-colouring gives a KS colouring.** -/
def OneLabel : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (χ : G.Coloring (Fin 3)) (k : Fin 3), IsColouring G (Finset.univ.filter fun v => χ v = k)

/-! ### Cuts -/

/-- Every base lies in `S` or in its complement. -/
def BasesInside {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop := ∀ t, G.IsNClique 3 t → (∀ v ∈ t, v ∈ S) ∨ ∀ v ∈ t, v ∉ S

open Classical in
/-- The right angles between `S` and its complement. -/
noncomputable def crossings {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset (V × V) := Finset.univ.filter fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2

/-- The part of the family in `S`. -/
def part {V : Type} (x : V → E) (S : Finset V) : S → E := fun v => x v

/-- `x` is one of the six shapes. -/
def IsShape {V : Type} (x : V → E) : Prop := ∃ k, IsCopy x (shape (six k))

/-- **073, section 1**: no KS colouring, no base crosses, and each part has at most 17 rays and is none of the six shapes: at least nine crossing pairs.  Coverage of the parts is not needed. -/
def NineCrossings : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (S : Finset V), RealRays x → (¬∃ c, IsColouring (orthGraph x) c) → BasesInside (orthGraph x) S →
  S.card ≤ 17 → Sᶜ.card ≤ 17 → ¬IsShape (part x S) → ¬IsShape (part x Sᶜ) → 9 ≤ (crossings (orthGraph x) S).card

/-- **The same with at most 16 rays in each part**: this needs only the search through 16 vertices. -/
def NineCrossings16 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (S : Finset V), RealRays x → (¬∃ c, IsColouring (orthGraph x) c) → BasesInside (orthGraph x) S →
  S.card ≤ 16 → Sᶜ.card ≤ 16 → 9 ≤ (crossings (orthGraph x) S).card

/-! ### 073b -/

/-- **A distribution** `μ` on the KS colourings that selects each ray with probability at most `q`. -/
def Spread {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (q : ℝ) : Prop :=
  ∃ μ : Finset V → ℝ, (∀ c, 0 ≤ μ c) ∧ (∀ c, μ c ≠ 0 → IsColouring G c) ∧ ∑ c, μ c = 1 ∧ ∀ v, ∑ c, (if v ∈ c then μ c else 0) ≤ q

/-- The special system: the choice 0011, with the extra rays `±(2,1,1), ±(2,1,-1), ±(1,-2,-1), ±(1,-2,1)`. -/
noncomputable def special : Fin 17 → E := shape ![0, 0, 1, 1]

/-- **073b**: at most `n` rays, coverage optional: each ray is selected with probability at most 2/5. -/
def TwoFifths (n : ℕ) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), RealRays x → Fintype.card V ≤ n → Spread (orthGraph x) (2 / 5)

/-- **Except for one system 3/8 suffices.** -/
def ThreeEighths : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), RealRays x → Fintype.card V ≤ 17 → ¬IsCopy x special → Spread (orthGraph x) (3 / 8)

/-- **2/5 is sharp**, for the special system. -/
def Sharp : Prop := ∀ q, Spread (orthGraph special) q → 2 / 5 ≤ q

/-- **Weights**: some KS colouring selects at most 2/5 of the total weight. -/
def Weights (n : ℕ) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), RealRays x → Fintype.card V ≤ n → ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
  ∃ c, IsColouring (orthGraph x) c ∧ ∑ v ∈ c, w v ≤ 2 / 5 * ∑ v, w v

/-- The marks of the exception: `(0,0,1)` and the four extra rays. -/
def badMarks : Multiset (Fin 17) := {0, 13, 14, 15, 16}

/-- The marks `m` (with repetitions) and seventeen of the rays, named by `f`, are the exception of 073b. -/
def Exception {V : Type} (x : V → E) (m : Multiset V) : Prop :=
  ∃ (f : Fin 17 → V) (U : E ≃ₗᵢ[ℝ] E), Function.Injective f ∧ (∀ i, ∃ r : ℝ, x (f i) = r • U (special i)) ∧ m = badMarks.map f

/-- **Five marks**, with repetitions, at most `n` rays: some KS colouring selects at most one mark (counted with multiplicity), exactly if this is not the exception. -/
def FiveMarks (n : ℕ) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), RealRays x → Fintype.card V ≤ n → ∀ m : Multiset V, m.card = 5 →
  ((∃ c, IsColouring (orthGraph x) c ∧ m.countP (· ∈ c) ≤ 1) ↔ ¬Exception x m)

/-- **With a repeated mark there is no exception.** -/
def RepeatedMark (n : ℕ) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), RealRays x → Fintype.card V ≤ n → ∀ m : Multiset V, m.card = 5 → ¬m.Nodup →
  ∃ c, IsColouring (orthGraph x) c ∧ m.countP (· ∈ c) ≤ 1

/-- **The application to cuts**: parts of at most 17 and at most 16 rays: at least eight crossing pairs, nine if the first part has a proper three-colouring.  (In 073b the second part has at most 14 rays.) -/
def EightCrossings : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (S : Finset V), RealRays x → (¬∃ c, IsColouring (orthGraph x) c) → BasesInside (orthGraph x) S →
  S.card ≤ 17 → Sᶜ.card ≤ 16 → 8 ≤ (crossings (orthGraph x) S).card ∧ ((orthGraph (part x S)).Colorable 3 → 9 ≤ (crossings (orthGraph x) S).card)

end ThreeColours
