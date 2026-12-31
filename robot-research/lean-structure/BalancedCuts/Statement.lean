import SelectionCode.Statement
import YuOh.Main

/-!
# Right angles across a balanced cut: definitions and named inputs (math-model 084c, 084d)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `BowTies.IsRays x`: nonzero vectors on different lines;
`Orth x a b`: the rays `a`, `b` are at a right angle; `IsColouring x S c`: `c` is the set of the ones among the rays `S`: no two at a right angle, one in every base that consists of rays of `S`;
`orthGraph x`: all right angles.  Everything is said for finite sets `S`, `A`, `B` of rays of one family `x`; the family itself may be larger, or infinite.
-/

open TriangleRules BowTies

namespace BalancedCuts

section
variable {V : Type} (x : V → E)

/-- `a`, `b`, `c` are pairwise at right angles: a base. -/
def Base (a b c : V) : Prop := Orth x a b ∧ Orth x a c ∧ Orth x b c

/-- Some base of rays of `S` contains `v`. -/
def Covered (S : Finset V) (v : V) : Prop := ∃ a ∈ S, ∃ b ∈ S, Base x v a b

/-- Every ray of `S` is in a base of rays of `S`. -/
def AllCovered (S : Finset V) : Prop := ∀ v ∈ S, Covered x S v

/-- `χ` is a proper three-colouring of the rays `S`: different labels at a right angle. -/
def Proper (S : Finset V) (χ : V → Fin 3) : Prop := ∀ a ∈ S, ∀ b ∈ S, Orth x a b → χ a ≠ χ b

/-- `v` has at most two rays of `S` at a right angle; for a covered ray: degree two. -/
def LowDegree (S : Finset V) (v : V) : Prop := ∃ a b, ∀ w ∈ S, Orth x v w → w = a ∨ w = b

/-- **Three KS colourings of `S`** (repetitions allowed) such that every ray of `T` is selected in exactly one of them and every ray of `M` in at most one. -/
def Thrice (S T M : Finset V) : Prop := ∃ c : Fin 3 → Set V, (∀ i, IsColouring x S (c i)) ∧ (∀ v ∈ T, ∃ i, v ∈ c i) ∧ ∀ v, v ∈ T ∨ v ∈ M → ∀ i j, v ∈ c i → v ∈ c j → i = j

/-- The rays `S` as a family of their own. -/
def only (S : Finset V) : S → E := fun v => x v

/-- **The four marks `F` are the body diagonals of a Yu–Oh system of thirteen rays of `S`.** -/
def BodyDiagonals (S F : Finset V) : Prop := ∃ (K W : Set S), YuOh.IsYuOh (only x S) K W ∧ Subtype.val '' K = (F : Set V)

/-! ### Cuts -/

open Classical in
/-- **The crossing right angles** between `A` and `B`. -/
noncomputable def crossings (A B : Finset V) : Finset (V × V) := (A ×ˢ B).filter fun e => Orth x e.1 e.2

open Classical in
/-- **The bases that cross** from `A` to `B`: sets of three rays of `A ∪ B`, pairwise at right angles, with a ray in `A` and a ray in `B`. -/
noncomputable def crossingBases (A B : Finset V) : Finset (Finset V) :=
  ((A ∪ B).powersetCard 3).filter fun t => (∀ a ∈ t, ∀ b ∈ t, a ≠ b → Orth x a b) ∧ (∃ a ∈ t, a ∈ A) ∧ ∃ b ∈ t, b ∈ B

open Classical in
/-- **The extras**: the crossing right angles that belong to no base of rays of `A ∪ B`. -/
noncomputable def extras (A B : Finset V) : Finset (V × V) := (crossings x A B).filter fun e => ¬∃ w ∈ A ∪ B, Orth x w e.1 ∧ Orth x w e.2

/-! ### 084c: the array of nine crossing pairs -/

/-- **What section 1 of 084c proves about nine crossing pairs that cannot all be respected**: `u i j` and `v i j` are the ends in `A` and in `B` of the pair in the cell `(i, j)`. -/
structure NineArray (A B : Finset V) (χ : V → Fin 3) (u v : Fin 3 → Fin 3 → V) : Prop where
  left : ∀ i j, u i j ∈ A ∧ χ (u i j) = i
  right : ∀ i j, v i j ∈ B ∧ χ (v i j) = j
  orth : ∀ i j, Orth x (u i j) (v i j)
  /-- no triangle of two of the pairs and a right angle in `A` or in `B` -/
  open_left : ∀ i j i' j', v i j = v i' j' → ¬Orth x (u i j) (u i' j')
  open_right : ∀ i j i' j', u i j = u i' j' → ¬Orth x (v i j) (v i' j')
  /-- each column of left ends hits every KS colouring of `A`, each row of right ends every one of `B` -/
  column : ∀ j c, IsColouring x A c → ∃ i, u i j ∈ c
  row : ∀ i c, IsColouring x B c → ∃ j, v i j ∈ c
  /-- every ray of degree two in its side occurs -/
  low_left : ∀ a ∈ A, LowDegree x A a → ∃ i j, u i j = a
  low_right : ∀ b ∈ B, LowDegree x B b → ∃ i j, v i j = b
  /-- no ray occurs three times -/
  often_left : ∀ i, ¬(u i 0 = u i 1 ∧ u i 1 = u i 2)
  often_right : ∀ j, ¬(v 0 j = v 1 j ∧ v 1 j = v 2 j)
  /-- no two KS colourings of the sides respect all nine pairs -/
  clash : ∀ c d, IsColouring x A c → IsColouring x B d → ∃ i j, u i j ∈ c ∧ v i j ∈ d

end

/-! ### Computer results, only ever hypotheses -/

/-- **073** (computer-assisted): at most 16 real rays, all covered, have a proper three-colouring. -/
def ThreeColours16 : Prop := ∀ {V : Type} (x : V → E) (S : Finset V), IsRays x → AllCovered x S → S.card ≤ 16 → ∃ χ, Proper x S χ

/-- **The test `nine_edges.cpp` of 084c**: for two covered sides of at most 16 rays, at most 31 together, that have proper three-colourings, there are proper three-colourings for which no array of nine
crossing pairs as in `NineArray` exists.  (The program fixes one three-colouring of each graph; it lists all arrays for it and refutes each one that passes the tests.) -/
def NineEdges : Prop := ∀ {V : Type} (x : V → E) (A B : Finset V), IsRays x → Disjoint A B → A.card ≤ 16 → B.card ≤ 16 → A.card + B.card ≤ 31 → AllCovered x A → AllCovered x B →
  (∃ χ, Proper x A χ) → (∃ χ, Proper x B χ) → ∃ χ, Proper x A χ ∧ Proper x B χ ∧ ¬∃ u v, NineArray x A B χ u v

/-- **The test `four_marks.py` of 084d** on the 6 graphs with 17 and the 35 with 18 rays of 073 and 073c: at most 18 covered rays without a proper three-colouring, four marks `F`.  Either three KS colourings
select each mark exactly once; or the six pairs of marks are the ends of eight-ray gadgets, and for any three of the marks three KS colourings select each of them exactly once. -/
def FourMarksTest : Prop := ∀ {V : Type} [DecidableEq V] (x : V → E) (S F : Finset V), IsRays x → AllCovered x S → S.card ≤ 18 → (¬∃ χ, Proper x S χ) → F ⊆ S → F.card = 4 →
  Thrice x S F ∅ ∨ (∀ p q : S, p.1 ∈ F → q.1 ∈ F → p ≠ q → YuOh.IsGadgetPair (orthGraph (only x S)) p q) ∧ ∀ f ∈ F, Thrice x S (F.erase f) ∅

/-- **054e with 057b** (computer-assisted): if two different rays have equal values in every KS colouring of at most 17 rays, then there are 17 rays, and both rays have degree at least three. -/
def EqualBits : Prop := ∀ {V : Type} (x : V → E) (S : Finset V) (p q : V), IsRays x → p ∈ S → q ∈ S → p ≠ q → (∀ c, IsColouring x S c → (p ∈ c ↔ q ∈ c)) → S.card ≤ 17 →
  S.card = 17 ∧ ¬LowDegree x S p ∧ ¬LowDegree x S q

/-- **The first test of `crossing_marks.cpp`** (084d, section 6), for one crossing base `p, y, z` with `p` alone: it does not exist with `c`, `U`, `W` as in section 3. -/
def MarksOne : Prop := ∀ {V : Type} (x : V → E) (S : Finset V) (p y z c : V) (U W : Finset V), IsRays x → AllCovered x S → S.card ≤ 16 → p ∉ S → y ∈ S → z ∈ S → Base x p y z →
  (∀ w ∈ S, Orth x p w → w = y ∨ w = z) → c ∈ S → c ≠ y → c ≠ z → U ⊆ S → W ⊆ S → U.card = 2 → W.card = 2 → c ∉ U → c ∉ W → ¬(y ∈ U ∧ y ∈ W) → ¬(z ∈ U ∧ z ∈ W) →
  (∀ d, IsColouring x S d → y ∉ d → z ∉ d → c ∈ d) → (∀ d, IsColouring x S d → y ∈ d ∨ z ∈ d → (∃ u ∈ U, u ∈ d) ∧ ∃ u ∈ W, u ∈ d) →
  (∀ w ∈ S, LowDegree x S w → w = y ∨ w = z ∨ w = c ∨ w ∈ U ∨ w ∈ W) → (∃ d, IsColouring x S d ∧ c ∈ d ∧ (y ∈ d ∨ z ∈ d)) → False

/-- **The second test of `crossing_marks.cpp`**: `y + z = u + v` in every KS colouring of at most 16 covered rays, for two disjoint right angles outside the bases, with their common normals `p`, `q`. -/
def MarksTwo : Prop := ∀ {V : Type} (x : V → E) (S : Finset V) (p q y z u v : V), IsRays x → AllCovered x S → S.card ≤ 16 → p ∉ S → q ∉ S → p ≠ q → ¬Orth x p q →
  y ∈ S → z ∈ S → u ∈ S → v ∈ S → y ≠ u → y ≠ v → z ≠ u → z ≠ v → Base x p y z → Base x q u v → (∀ w ∈ S, Orth x p w → w = y ∨ w = z) → (∀ w ∈ S, Orth x q w → w = u ∨ w = v) →
  (∀ d, IsColouring x S d → (y ∈ d ∨ z ∈ d ↔ u ∈ d ∨ v ∈ d)) → False

/-- **The third test of `crossing_marks.cpp`**: at most 15 covered rays, three different marks pairwise not at a right angle, all other rays of degree at least three.  Some KS colouring selects exactly one
mark; and some selects none, or every two marks are selected without the third. -/
def MarksThree : Prop := ∀ {V : Type} (x : V → E) (S : Finset V) (p q r : V), IsRays x → AllCovered x S → S.card ≤ 15 → p ∈ S → q ∈ S → r ∈ S → p ≠ q → p ≠ r → q ≠ r →
  ¬Orth x p q → ¬Orth x p r → ¬Orth x q r → (∀ w ∈ S, LowDegree x S w → w = p ∨ w = q ∨ w = r) →
  (∃ c, IsColouring x S c ∧ (p ∈ c ∧ q ∉ c ∧ r ∉ c ∨ p ∉ c ∧ q ∈ c ∧ r ∉ c ∨ p ∉ c ∧ q ∉ c ∧ r ∈ c)) ∧
  ((∃ c, IsColouring x S c ∧ p ∉ c ∧ q ∉ c ∧ r ∉ c) ∨
    (∃ c, IsColouring x S c ∧ p ∈ c ∧ q ∈ c ∧ r ∉ c) ∧ (∃ c, IsColouring x S c ∧ p ∈ c ∧ q ∉ c ∧ r ∈ c) ∧ ∃ c, IsColouring x S c ∧ p ∉ c ∧ q ∈ c ∧ r ∈ c)

/-- What 084c uses. -/
structure Inputs : Prop where
  /-- the searches with 15, 16 and 17 rays behind 051c (00 needs 20 rays), 051e (a forced 0 needs 20 rays) and 053 (rays of one plane) -/
  searches : ThreeOnAPlane.Searches
  three : ThreeColours16
  nine : NineEdges

/-- What 084d uses in addition. -/
structure CutInputs : Prop extends Inputs where
  four : FourMarksTest
  equal : EqualBits
  /-- 054d -/
  common : SelectionCode.FourCommon
  one : MarksOne
  two : MarksTwo
  marks : MarksThree

end BalancedCuts
