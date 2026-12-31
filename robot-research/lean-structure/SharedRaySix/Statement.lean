import StrongLinks.Statement
import ThreeSquares.Statement

/-!
# Further bases at two bases sharing a ray: definitions and statements (math-model 056bp43 and 056bp44)

Definitions and statements (as `Prop`s) only.  Proofs: `Forms`, `Labels` (signed labels, bound four), `Steps`
(algebra of the cycle), `Shapes` (symmetries, integer coordinates), `Classify`, `Core`, `Seventh`, `Main`;
controls: `Examples`; axioms: `Ax`.

From other libraries: `E` (Euclidean 3-space); `SevenAndThree.RealRays x`: the vectors `x v` are nonzero and
on different lines; `ThreeSquares.cosSq u v`: the squared cosine of the angle.  A base is a map
`e : Fin 3 → V` to three rays, pairwise at right angles.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree

namespace SharedRaySix

variable {V : Type}

/-- The three rays of `e` are pairwise at right angles. -/
def IsBase (x : V → E) (e : Fin 3 → V) : Prop := ∀ a b, a ≠ b → ⟪x (e a), x (e b)⟫_ℝ = 0

/-- No common ray. -/
def Apart (e f : Fin 3 → V) : Prop := ∀ a b, e a ≠ f b

/-- A contact: a ray of `e` at a right angle to a ray of `f`. -/
def Meet (x : V → E) (e f : Fin 3 → V) : Prop := ∃ a b, ⟪x (e a), x (f b)⟫_ℝ = 0

/-- **Two different bases sharing a ray `X`**; the rays are numbered so that `X = A 2 = B 2`. -/
structure SharedPair (x : V → E) (A B : Fin 3 → V) : Prop where
  rays : RealRays x
  baseA : IsBase x A
  baseB : IsBase x B
  common : A 2 = B 2
  different : ¬∀ a, ∃ b, A a = B b

/-- **The further bases** `C i`: disjoint from `A`, `B` and each other, all in contact with `A`, with `B` and
with each other. -/
structure Further (x : V → E) (A B : Fin 3 → V) {n : ℕ} (C : Fin n → Fin 3 → V) : Prop where
  base : ∀ i, IsBase x (C i)
  apartA : ∀ i, Apart A (C i)
  apartB : ∀ i, Apart B (C i)
  apart : ∀ i j, i ≠ j → Apart (C i) (C j)
  meetA : ∀ i, Meet x A (C i)
  meetB : ∀ i, Meet x B (C i)
  meet : ∀ i j, i ≠ j → Meet x (C i) (C j)

/-- `e` **uses X**: a ray of `e` is at a right angle to `X = A 2`.  (That pair is then a contact with `A` and with
`B`, since `A 2 = B 2`.) -/
def UsesX (x : V → E) (A e : Fin 3 → V) : Prop := ∃ a, ⟪x (e a), x (A 2)⟫_ℝ = 0

/-- **The extra hypothesis of 056bp43**: no orthogonal triple of a mate of `X` in `A` or `B` and one ray of each of two
further bases. -/
def NoMateTriple (x : V → E) (A B : Fin 3 → V) {n : ℕ} (C : Fin n → Fin 3 → V) : Prop :=
  ∀ m c, c ≠ 2 → (m = A c ∨ m = B c) → ∀ i j, i ≠ j → ∀ a b,
    ¬(⟪x m, x (C i a)⟫_ℝ = 0 ∧ ⟪x m, x (C j b)⟫_ℝ = 0 ∧ ⟪x (C i a), x (C j b)⟫_ℝ = 0)

/-! ### The four arrangements

Coordinates: `A` is on the axes with `X` third, the other rays of `B` are on `(1, h, 0)` and `(-h, 1, 0)`. -/

def vec (p q r : ℝ) : E := !₂[p, q, r]

def axes : Fin 3 → E := ![vec 1 0 0, vec 0 1 0, vec 0 0 1]
def second (h : ℝ) : Fin 3 → E := ![vec 1 h 0, vec (-h) 1 0, vec 0 0 1]
/-- The base with parameter `t` whose first two rays are at right angles to `(1, 0, 0)` and `(1, h, 0)`. -/
def base0 (h t : ℝ) : Fin 3 → E :=
  ![vec 0 1 t, vec (-(h * t)) t (-1), vec (-1 - t ^ 2) (-(h * t ^ 2)) (h * t)]
/-- The same turned by 90 degrees about `X`. -/
def base1 (h t : ℝ) : Fin 3 → E :=
  ![vec (-1) 0 t, vec (-t) (-(h * t)) (-1), vec (h * t ^ 2) (-1 - t ^ 2) (h * t)]
/-- The four further bases with magnitudes `x, y, z, w`. -/
def four (h x y z w : ℝ) : Fin 4 → Fin 3 → E := ![base0 h x, base1 h y, base0 h (-z), base1 h (-w)]

/-- `h` in the four arrangements. -/
noncomputable def slope : Fin 4 → ℝ := ![3, 2, 1, √(1 / 2)]
/-- The further bases in the four arrangements. -/
noncomputable def further : Fin 4 → Fin 4 → Fin 3 → E :=
  ![four 3 √(1 / 2) √(1 / 2) √(1 / 2) √(1 / 2), four 2 1 1 1 1, four 1 1 1 1 1, four √(1 / 2) √2 1 √(1 / 2) 1]
/-- The largest squared cosine between a mate of `X` in `A` and one in `B`. -/
noncomputable def nearest : Fin 4 → ℝ := ![9 / 10, 4 / 5, 1 / 2, 2 / 3]

/-- The same three lines, in some order. -/
def SameLines (f g : Fin 3 → E) : Prop := ∃ τ : Equiv.Perm (Fin 3), ∀ a, ∃ r : ℝ, r ≠ 0 ∧ f a = r • g (τ a)

/-- **The same six bases** up to an orthogonal map `U`, the order of the four, the order of `A` and `B`, and the
order, lengths and signs of the rays in each base. -/
def Same (A B : Fin 3 → E) (C : Fin 4 → Fin 3 → E) (A' B' : Fin 3 → E) (C' : Fin 4 → Fin 3 → E) : Prop :=
  ∃ (U : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm (Fin 4)),
    (SameLines A (fun a => U (A' a)) ∧ SameLines B (fun a => U (B' a)) ∨
      SameLines A (fun a => U (B' a)) ∧ SameLines B (fun a => U (A' a))) ∧
    ∀ i, SameLines (C i) (fun a => U (C' (σ i) a))

/-- The six bases are arrangement number `k`. -/
def Arrangement (x : V → E) (A B : Fin 3 → V) (C : Fin 4 → Fin 3 → V) (k : Fin 4) : Prop :=
  Same (fun a => x (A a)) (fun a => x (B a)) (fun i a => x (C i a)) axes (second (slope k)) (further k)

/-- `c` is the largest squared cosine between mates of `X` in `A` and in `B`. -/
def Nearest (x : V → E) (A B : Fin 3 → V) (c : ℝ) : Prop :=
  (∃ a b, a ≠ 2 ∧ b ≠ 2 ∧ ThreeSquares.cosSq (x (A a)) (x (B b)) = c) ∧
    ∀ a b, a ≠ 2 → b ≠ 2 → ThreeSquares.cosSq (x (A a)) (x (B b)) ≤ c

/-! ### Statements -/

/-- **At most four further bases avoid using `X`.**  No extra hypothesis. -/
def AtMostFour : Prop :=
  ∀ {V : Type} (x : V → E) (A B : Fin 3 → V), SharedPair x A B → ∀ {n : ℕ} (C : Fin n → Fin 3 → V),
    Further x A B C → {i | ¬UsesX x A (C i)}.ncard ≤ 4

/-- **Four further bases that avoid using `X`: exactly one of the four arrangements** (056bp44), and which one is
told by the largest squared cosine `9/10`, `4/5`, `1/2`, `2/3`.  No hypothesis on triples. -/
def Classification : Prop :=
  ∀ {V : Type} (x : V → E) (A B : Fin 3 → V), SharedPair x A B → ∀ C : Fin 4 → Fin 3 → V,
    Further x A B C → (∀ i, ¬UsesX x A (C i)) →
    ∃! k, Arrangement x A B C k ∧ Nearest x A B (nearest k)

/-- **All four occur.** -/
def Realised : Prop :=
  ∀ k, ∃ (V : Type) (x : V → E) (A B : Fin 3 → V) (C : Fin 4 → Fin 3 → V), SharedPair x A B ∧ Further x A B C ∧
    (∀ i, ¬UsesX x A (C i)) ∧ Arrangement x A B C k

/-- **Without a triple through a mate of `X` the figure is unique** (056bp43): the first arrangement. -/
def Rigidity : Prop :=
  ∀ {V : Type} (x : V → E) (A B : Fin 3 → V), SharedPair x A B → ∀ C : Fin 4 → Fin 3 → V,
    Further x A B C → (∀ i, ¬UsesX x A (C i)) → NoMateTriple x A B C →
    Arrangement x A B C 0 ∧ Nearest x A B (9 / 10)

/-- **No seventh base** disjoint from all six and in contact with all six, whatever triples there are. -/
def NoSeventh : Prop :=
  ∀ {V : Type} (x : V → E) (A B : Fin 3 → V), SharedPair x A B → ∀ C : Fin 4 → Fin 3 → V,
    Further x A B C → (∀ i, ¬UsesX x A (C i)) →
    ∀ D : Fin 3 → V, IsBase x D → Apart A D → Apart B D → (∀ i, Apart (C i) D) →
      Meet x A D → Meet x B D → (∀ i, Meet x (C i) D) → False

/-- **Five or more further bases: at most three avoid using `X`.** -/
def AtMostThree : Prop :=
  ∀ {V : Type} (x : V → E) (A B : Fin 3 → V), SharedPair x A B → ∀ {n : ℕ} (C : Fin n → Fin 3 → V),
    Further x A B C → 5 ≤ n → {i | ¬UsesX x A (C i)}.ncard ≤ 3

/-- **Seven bases with one intersecting pair, all other pairs in contact**: at least two of the other five use
`X`, and `X` is at a right angle to at least six rays. -/
def SevenBases : Prop :=
  ∀ {V : Type} (x : V → E) (A B : Fin 3 → V), SharedPair x A B → ∀ C : Fin 5 → Fin 3 → V,
    Further x A B C → 2 ≤ {i | UsesX x A (C i)}.ncard ∧
      ∃ f : Fin 6 → V, Function.Injective f ∧ ∀ i, ⟪x (f i), x (A 2)⟫_ℝ = 0

end SharedRaySix
