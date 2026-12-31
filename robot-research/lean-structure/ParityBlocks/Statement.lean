import EvenBases.Statement
import ListedSigns.Statement

/-!
# Two, three or four rays that lie in an odd number of bases: definitions and statements (math-model 057zzay, 057zzaz)

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles
between the rays `x v`); `RealRays x`: nonzero vectors on different lines; `EvenBases.mult T v`: the number of members of `T` that contain `v`; `EvenBases.used T`: the rays in some member of `T`;
`EvenBases.row t`: the row of `t` over the field with two elements; `EvenBases.OnePattern`: the search of 057zzam; `ListedSigns.frameGraph T`: two different rays in a common member of `T`;
`ListedSigns.Found n m L G`: one of the graphs in the list `L` (graph6 digits) is contained in `G`.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)
open EvenBases (mult used row OnePattern)
open ListedSigns (frameGraph Found)

namespace ParityBlocks

section
variable {V : Type} [DecidableEq V]

/-- **The boundary** of a list `T` of different triples: the rays in an odd number of them. -/
def boundary (T : Finset (Finset V)) : Finset V := (used T).filter fun v => Odd (mult T v)

/-- The members of `T` are bases of the rays `x`. -/
def Bases (x : V → E) (T : Finset (Finset V)) : Prop := ∀ t ∈ T, (orthGraph x).IsNClique 3 t

/-- **Geometric boundaries** in the set `S` of rays: a basis, or the symmetric difference of two bases with one common ray, all in `S`.  The bases need not be listed anywhere. -/
def Geometric (x : V → E) (S B : Finset V) : Prop :=
  (orthGraph x).IsNClique 3 B ∧ B ⊆ S ∨
  ∃ C D, (orthGraph x).IsNClique 3 C ∧ (orthGraph x).IsNClique 3 D ∧ C ⊆ S ∧ D ⊆ S ∧ (C ∩ D).card = 1 ∧ B = symmDiff C D

/-- **A nongeometric boundary of size `b`** among the rays of `S`, with its list of bases. -/
structure Exceptional (x : V → E) (S : Finset V) (b : ℕ) (T : Finset (Finset V)) : Prop where
  base : Bases x T
  inside : ∀ t ∈ T, t ⊆ S
  size : (boundary T).card = b
  not : ¬Geometric x S (boundary T)

/-- **The colourings**: sets of rays with exactly one ray in every basis and no two rays at a right angle. -/
def colourings (x : V → E) : Set (Finset V) := {S | (∀ t, (orthGraph x).IsNClique 3 t → (S ∩ t).card = 1) ∧ ∀ v ∈ S, ∀ w ∈ S, ¬(orthGraph x).Adj v w}

end

/-! ### The three lists of bases -/

/-- Triples from lists. -/
def fam {n : ℕ} (l : List (List (Fin n))) : Finset (Finset (Fin n)) := (l.map List.toFinset).toFinset

/-- Two different rays in a common triple. -/
def near {n : ℕ} (l : List (List (Fin n))) (v w : Fin n) : Bool := v != w && l.any fun t => t.contains v && t.contains w

/-- **The prism**, (1) in 057zzaz: ten bases on the rays 0 to 16. -/
def ten : List (List (Fin 17)) := [[0, 4, 5], [1, 6, 7], [2, 10, 13], [3, 11, 15], [4, 6, 16], [5, 8, 9], [7, 8, 12], [9, 10, 11], [12, 13, 14], [14, 15, 16]]

/-- The prism with the basis `0, 3, 17`; the ray 17 is `H` in the text. -/
def eleven : List (List (Fin 18)) := [[0, 4, 5], [1, 6, 7], [2, 10, 13], [3, 11, 15], [4, 6, 16], [5, 8, 9], [7, 8, 12], [9, 10, 11], [12, 13, 14], [14, 15, 16], [0, 3, 17]]

/-- The sixteen bases of 057zzay, section 5, on the rays 0 to 24. -/
def sixteen : List (List (Fin 25)) := [[0, 2, 3], [1, 20, 22], [2, 4, 5], [3, 6, 7], [4, 8, 9], [5, 10, 11], [6, 12, 13], [7, 14, 15], [8, 12, 23], [9, 16, 17], [10, 14, 24], [11, 16, 18], [13, 17, 19], [15, 18, 21], [19, 20, 21], [22, 23, 24]]

/-! ### 057zzaz, section 3: all placements of the prism -/

/-- `P(u) = u³ + 3u² + 2u - 1`, (3) in the text. -/
def P (u : ℝ) : ℝ := u ^ 3 + 3 * u ^ 2 + 2 * u - 1

/-- **The parameters**, (2) in the text, with `u = b²`; `a, b > 0`. -/
structure Curve (a b : ℝ) : Prop where
  pos_a : 0 < a
  pos_b : 0 < b
  u : b ^ 2 + (b ^ 2) ^ 2 < 1
  eq : a ^ 2 = (b ^ 2 + (b ^ 2) ^ 2) / (1 - b ^ 2 - (b ^ 2) ^ 2)

/-- Real rays with the right angles of a list of triples (further ones are allowed). -/
structure Placed {n : ℕ} (l : List (List (Fin n))) (x : Fin n → E) : Prop where
  rays : RealRays x
  orth : ∀ v w, near l v w = true → ⟪x v, x w⟫_ℝ = 0

/-- A placement of the prism with the coordinates of the text. -/
structure Seeded (a b : ℝ) (x : Fin 17 → E) : Prop extends Placed ten x where
  x0 : x 0 = !₂[1, 0, 0]
  x4 : x 4 = !₂[0, 1, 0]
  x5 : x 5 = !₂[0, 0, 1]
  x6 : x 6 = !₂[1, 0, a]
  x8 : x 8 = !₂[1, b, 0]

/-- The same lines after an isometry.  (An isometry or its negative is a rotation, and both move lines in the same way.) -/
def Congruent {V : Type} (x y : V → E) : Prop := ∃ φ : E ≃ₗᵢ[ℝ] E, ∀ v, ∃ r : ℝ, r ≠ 0 ∧ φ (x v) = r • y v

/-- **057zzaz, section 3**.  Every parameter has a placement; every placement with these coordinates has its parameter on the curve, and exactly the listed right angles, except that also `0, 3` are at a
right angle at the root of `P`; every placement is one of these after an isometry, and the parameter is an invariant (it can be read off from the angle between the rays 0 and 8). -/
def PrismPlacements : Prop :=
  (∀ a b, Curve a b → ∃ x, Seeded a b x) ∧
  (∀ a b x, 0 < a → 0 < b → Seeded a b x → Curve a b ∧ ∀ v w, v ≠ w → (⟪x v, x w⟫_ℝ = 0 ↔ near ten v w = true ∨ P (b ^ 2) = 0 ∧ (v = 0 ∧ w = 3 ∨ v = 3 ∧ w = 0))) ∧
  ∀ y, Placed ten y → ∃ a b x, Curve a b ∧ Seeded a b x ∧ Congruent y x ∧ (1 + b ^ 2) * ⟪y 0, y 8⟫_ℝ ^ 2 = ‖y 0‖ ^ 2 * ‖y 8‖ ^ 2

/-- The number of colourings of the prism for each choice at the rays 0, 1, 2, 3; `s`: the rays 0 and 3 are at a right angle. -/
def prismTable (s : Bool) (A : Finset (Fin 17)) : ℕ :=
  match decide (0 ∈ A), decide (1 ∈ A), decide (2 ∈ A), decide (3 ∈ A) with
  | false, false, false, false => 3
  | false, true, true, false => 3
  | true, false, true, false => 2
  | false, true, false, true => 2
  | true, true, false, false => 1
  | false, false, true, true => 1
  | true, false, false, true => if s then 0 else 2
  | true, true, true, true => if s then 0 else 1
  | _, _, _, _ => 0

/-- **Colourings of the prism**: 15 (12 at the special parameter), an even number of the four rays is 1, and the numbers for each even choice. -/
def PrismColourings : Prop := ∀ y, Placed ten y → (∀ S ∈ colourings y, Even (S ∩ {0, 1, 2, 3}).card) ∧
  (⟪y 0, y 3⟫_ℝ ≠ 0 → (colourings y).ncard = 15 ∧ ∀ A ⊆ ({0, 1, 2, 3} : Finset (Fin 17)), {S ∈ colourings y | S ∩ {0, 1, 2, 3} = A}.ncard = prismTable false A) ∧
  (⟪y 0, y 3⟫_ℝ = 0 → (colourings y).ncard = 12 ∧ ∀ A ⊆ ({0, 1, 2, 3} : Finset (Fin 17)), {S ∈ colourings y | S ∩ {0, 1, 2, 3} = A}.ncard = prismTable true A)

/-! ### 057zzaz, section 4: eighteen rays -/

/-- The three terminals. -/
def ends3 : Finset (Fin 18) := {1, 2, 17}

/-- **057zzaz, section 4**: the eleven bases have a placement; it is unique up to isometry; it has no further right angles; two of the terminals have the absolute unit dot product `2 / ρ³`, where `ρ` is the
real root of `ρ³ = ρ + 1`; there are twelve colourings, and each odd choice at the terminals occurs three times. -/
def Eighteen : Prop :=
  (∃ x, Placed eleven x) ∧ (∀ x y, Placed eleven x → Placed eleven y → Congruent x y) ∧
  (∃! ρ : ℝ, ρ ^ 3 - ρ - 1 = 0) ∧
  (∀ ρ : ℝ, ρ ^ 3 - ρ - 1 = 0 → 1 < ρ ∧ 0.860319418 < 2 / ρ ^ 3 ∧ 2 / ρ ^ 3 < 0.860319419) ∧
  ∀ x, Placed eleven x → (∀ v w, v ≠ w → (⟪x v, x w⟫_ℝ = 0 ↔ near eleven v w = true)) ∧
    (∀ ρ : ℝ, ρ ^ 3 - ρ - 1 = 0 → ∀ v ∈ ends3, ∀ w ∈ ends3, v ≠ w → |⟪x v, x w⟫_ℝ| / (‖x v‖ * ‖x w‖) = 2 / ρ ^ 3) ∧
    (colourings x).ncard = 12 ∧ (∀ S ∈ colourings x, Odd (S ∩ ends3).card) ∧ ∀ A ⊆ ends3, Odd A.card → {S ∈ colourings x | S ∩ ends3 = A}.ncard = 3

/-! ### 057zzay, section 5: twenty-five rays -/

/-- **057zzay, section 5**: 25 rays with the seeds of the text, after the scaling `(√6, √2, 1)`; exactly the right angles of the sixteen bases and `0G`, `1G` (`G = 16`); exactly these bases; the rays 0
and 1 have absolute unit dot product 1/3 and are the boundary; they agree in every colouring; 14 colourings with both 0 and 4 with both 1. -/
def TwentyFive : Prop := ∃ x : Fin 25 → E, RealRays x ∧
  x 0 = !₂[√6, 0, 0] ∧ x 2 = !₂[0, √2, 0] ∧ x 3 = !₂[0, 0, 1] ∧ x 4 = !₂[√6, 0, √7 - 1] ∧ x 6 = !₂[-√6, √2 * (2 + √7), 0] ∧ x 16 = !₂[0, √2, 2] ∧
  (∀ v w, v ≠ w → (⟪x v, x w⟫_ℝ = 0 ↔ near sixteen v w = true ∨ v = 16 ∧ (w = 0 ∨ w = 1) ∨ w = 16 ∧ (v = 0 ∨ v = 1))) ∧
  (∀ t, (orthGraph x).IsNClique 3 t ↔ t ∈ fam sixteen) ∧ boundary (fam sixteen) = {0, 1} ∧ |⟪x 0, x 1⟫_ℝ| / (‖x 0‖ * ‖x 1‖) = 1 / 3 ∧
  (∀ S ∈ colourings x, 0 ∈ S ↔ 1 ∈ S) ∧ {S ∈ colourings x | 0 ∉ S ∧ 1 ∉ S}.ncard = 14 ∧ {S ∈ colourings x | 0 ∈ S ∧ 1 ∈ S}.ncard = 4

/-! ### The lists that stay a hypothesis -/

section
variable {V : Type} [DecidableEq V]

/-- **What 057zzay and 057zzaz list**: `t` triples; every ray of the boundary in one or three of them, every other ray in two; `b` rays in the boundary, `p` of them in one triple; no two rays of the boundary in
a common triple or with a common neighbour; no two different rays with two common neighbours.  No vectors. -/
structure Family (t b p : ℕ) (T : Finset (Finset V)) : Prop where
  three : ∀ s ∈ T, s.card = 3
  card : T.card = t
  size : (boundary T).card = b
  odd : ∀ v ∈ boundary T, mult T v = 1 ∨ mult T v = 3
  single : ((boundary T).filter fun v => mult T v = 1).card = p
  rest : ∀ v ∈ used T, v ∉ boundary T → mult T v = 2
  apart : ∀ v ∈ boundary T, ∀ w ∈ boundary T, ¬(frameGraph T).Adj v w
  mates : ∀ v ∈ boundary T, ∀ w ∈ boundary T, v ≠ w → ∀ u, ¬((frameGraph T).Adj v u ∧ (frameGraph T).Adj w u)
  square : ∀ a b c d, a ≠ b → c ≠ d → ¬((frameGraph T).Adj a c ∧ (frameGraph T).Adj b c ∧ (frameGraph T).Adj a d ∧ (frameGraph T).Adj b d)

end

/-- The list `L` of graphs with `n` vertices is complete for the families of one kind.  A statement about finite sets only. -/
def Complete (t b p n m : ℕ) (L : List (List ℕ)) : Prop := ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), Family t b p T → Found n m L (frameGraph T)

/-- `T` is a copy of a list of triples. -/
def IsCopy {n : ℕ} (l : List (List (Fin n))) {V : Type} [DecidableEq V] (f : Fin n → V) (T : Finset (Finset V)) : Prop := Function.Injective f ∧ T = (fam l).image (Finset.image f)

/-- The same for ten triples with four rays in the boundary: a listed graph, or a copy of the prism. -/
def CompleteButPrism (m : ℕ) (L : List (List ℕ)) : Prop := ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), Family 10 4 4 T → Found 17 m L (frameGraph T) ∨ ∃ f, IsCopy ten f T

/-! ### The theorems on the smallest numbers of rays -/

/-- **057zzay**: a list of bases on at most 24 rays has no boundary with one or two rays. -/
def NoPair24 : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → Bases x T → (used T).card ≤ 24 → (boundary T).card ≠ 1 ∧ (boundary T).card ≠ 2

/-- **057zzay, consequences**: among at most 24 rays the rows of any bases and the two unit rows of any two different rays are independent; so two ray bits and all parities of the bases can be prescribed. -/
def Independent24 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (v w : V), Fintype.card V ≤ 24 → RealRays x → Bases x T → v ≠ w →
  LinearIndependent (ZMod 2) (Sum.elim (fun t : T => row t.1) ![Pi.single v (1 : ZMod 2), Pi.single w 1]) ∧
  ∀ (c : T → ZMod 2) (α β : ZMod 2), ∃ g : V → ZMod 2, (∀ t : T, ∑ u ∈ t.1, g u = c t) ∧ g v = α ∧ g w = β

/-- **057zzaz, the theorem for size four**: the first nongeometric boundary of size four is on 17 rays; there it is the prism, with its four rays 0 to 3 and one of the placements of section 3. -/
def FourAt17 : Prop :=
  (∀ (V : Type) [DecidableEq V] (x : V → E) (S : Finset V) (T : Finset (Finset V)), RealRays x → S.card ≤ 17 → Exceptional x S 4 T →
    ∃ f, IsCopy ten f T ∧ S = Finset.univ.image f ∧ boundary T = {f 0, f 1, f 2, f 3} ∧ Placed ten fun v => x (f v)) ∧
  ∀ x, Placed ten x → Exceptional x Finset.univ 4 (fam ten)

/-- **057zzaz, the theorem for size three**: none on 17 rays; on 18 rays only the eleven bases, with the terminals 1, 2, 17. -/
def ThreeAt18 : Prop :=
  (∀ (V : Type) [DecidableEq V] (x : V → E) (S : Finset V) (T : Finset (Finset V)), RealRays x → S.card ≤ 17 → ¬Exceptional x S 3 T) ∧
  (∀ (V : Type) [DecidableEq V] (x : V → E) (S : Finset V) (T : Finset (Finset V)), RealRays x → S.card ≤ 18 → Exceptional x S 3 T →
    ∃ f, IsCopy eleven f T ∧ S = Finset.univ.image f ∧ boundary T = {f 1, f 2, f 17} ∧ Placed eleven fun v => x (f v)) ∧
  ∀ x, Placed eleven x → Exceptional x Finset.univ 3 (fam eleven)

end ParityBlocks
