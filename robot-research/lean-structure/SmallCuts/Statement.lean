import OneCut.Statement

/-!
# Cuts of three and four right angles, cuts of two rays: definitions (math-model 054b, 054c)

Definitions only.  Main theorems: `Main.lean`; controls: `Examples.lean`.

From the earlier libraries: `E` is Euclidean 3-space; `OneCut.RayCritical x`: `x` is a Kochen-Specker system and without any one ray it has a
colouring; `BowTies.Orth x a b`: the rays `a` and `b` are at a right angle; `BowTies.IsColouring x S c`: `c` (the 1s) is a colouring of the
rays `S`; `OneCut.AllOne x S a`: `a` is 1 in every colouring of `S`; `OneCut.No00`, `OneCut.No10`: these values are forbidden.
Named inputs: `ThreeLoose.ZeroNeeds 20` (a forced 0 needs 20 rays, 051e) and `ForcedOne.OneNeeds 23` (a forced 1 needs 23 rays, 037b).
-/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace SmallCuts

variable {V : Type}

/-! ### Cuts of right angles -/

/-- **The cut** between `S` and the other rays: all pairs `(a, b)`, `a` in `S`, `b` not in `S`, at a right angle. -/
def across (x : V → E) (S : Set V) : Set (V × V) := {e | e.1 ∈ S ∧ e.2 ∉ S ∧ Orth x e.1 e.2}

/-- The rays at a right angle to `a`; their number is the degree of `a`. -/
def nbrs (x : V → E) (a : V) : Set V := {b | Orth x a b}

/-- The rays `T` are **a base of three private rays of degree three**: `T = {b 0, b 1, b 2}` is a base; `b i` is at a right angle to the two
others and to exactly one further ray `a i`; the three rays `a i` are different; and each of them is 1 in every colouring of the rays
outside `T`. -/
def PrivateBase (x : V → E) (T : Set V) : Prop :=
  ∃ b a : Fin 3 → V, IsBase x b ∧ T = Set.range b ∧ Function.Injective a ∧ (∀ i, a i ∉ T) ∧
    (∀ i, nbrs x (b i) = {w | w ∈ T ∧ w ≠ b i} ∪ {a i}) ∧ ∀ i, AllOne x Tᶜ (a i)

/-! ### Cuts of two rays -/

/-- `A` and `B` are the two sides at the rays `p`, `q`: together all rays, exactly `p` and `q` in common, a further ray in each, and no right angle between a
ray of `A` and a ray of `B` other than `p`, `q`. -/
structure Sides2 (x : V → E) (p q : V) (A B : Set V) : Prop where
  ne : p ≠ q
  cover : ∀ w, w ∈ A ∨ w ∈ B
  meet : ∀ w, w ∈ A ∧ w ∈ B ↔ w = p ∨ w = q
  moreA : ∃ a ∈ A, a ≠ p ∧ a ≠ q
  moreB : ∃ b ∈ B, b ≠ p ∧ b ≠ q
  cross : ∀ a ∈ A, ∀ b ∈ B, a ∉ B → b ∉ A → ¬Orth x a b

/-- **The type** of `p`, `q` in the piece `S`: the pairs of values that extend to a colouring of `S`. -/
def typ2 (x : V → E) (S : Set V) (p q : V) : Set (Bool × Bool) :=
  {s | ∃ c, IsColouring x S c ∧ (s.1 = true ↔ p ∈ c) ∧ (s.2 = true ↔ q ∈ c)}

/-- The graph `G - {p, q}`. -/
def withoutTwo (x : V → E) (p q : V) : SimpleGraph {w // w ≠ p ∧ w ≠ q} := (orthGraph x).comap Subtype.val

/-- `i` and `j` are different and lie together in one of the sets of the list. -/
def joined {n : ℕ} (L : List (Finset (Fin n))) (i j : Fin n) : Prop := i ≠ j ∧ ∃ t ∈ L, i ∈ t ∧ j ∈ t

instance {n : ℕ} (L : List (Finset (Fin n))) (i j : Fin n) : Decidable (joined L i j) := by unfold joined; infer_instance

/-- The rays `S` have the picture `L` with the labels `f`: `f` numbers the rays of `S`, and `f i`, `f j` are at a right angle exactly if `i` and `j` lie together
in a set of the list `L`. -/
def Picture (x : V → E) (S : Set V) {n : ℕ} (L : List (Finset (Fin n))) (f : Fin n → V) : Prop :=
  Function.Injective f ∧ S = Set.range f ∧ ∀ i j, Orth x (f i) (f j) ↔ joined L i j

/-- **The eight-ray side** (the gadget of Clifton), marks 0, 1: bases 257, 346 and the right angles 06, 07, 14, 15, 23. -/
def clifton : List (Finset (Fin 8)) := [{2, 5, 7}, {3, 4, 6}, {0, 6}, {0, 7}, {1, 4}, {1, 5}, {2, 3}]

/-- **The ten-ray side**, marks 1, 0: bases 089, 257, 346 and the right angles 16, 17, 18, 29, 39, 45. -/
def implies : List (Finset (Fin 10)) :=
  [{0, 8, 9}, {2, 5, 7}, {3, 4, 6}, {1, 6}, {1, 7}, {1, 8}, {2, 9}, {3, 9}, {4, 5}]

/-- The rays `S` with the marks `p`, `q` are the eight-ray side. -/
def IsClifton (x : V → E) (S : Set V) (p q : V) : Prop := ∃ f, Picture x S clifton f ∧ f 0 = p ∧ f 1 = q

/-- The rays `S` with the marks `p`, `q` are the ten-ray side. -/
def IsImplies (x : V → E) (S : Set V) (p q : V) : Prop := ∃ f, Picture x S implies f ∧ f 1 = p ∧ f 0 = q

/-! ### Cuts of four right angles -/

/-- The bases that meet both parts, as sets of rays. -/
def crossingBases (x : V → E) (S : Set V) : Set (Set V) :=
  {R | ∃ T : Fin 3 → V, IsBase x T ∧ R = Set.range T ∧ (∃ i, T i ∈ S) ∧ ∃ i, T i ∉ S}

/-- **The six-ray shape**: two bases 014, 235 and the right angle 45. -/
def joinedPair : List (Finset (Fin 6)) := [{0, 1, 4}, {2, 3, 5}, {4, 5}]

/-- **The eight-ray shape**: three bases 047, 137, 256 and the right angles 36, 45. -/
def fork : List (Finset (Fin 8)) := [{0, 4, 7}, {1, 3, 7}, {2, 5, 6}, {3, 6}, {4, 5}]

/-- `S` is the six-ray shape, and exactly the rays 0, 1, 2, 3 have a right angle to a ray outside. -/
def IsJoinedPair (x : V → E) (S : Set V) : Prop :=
  ∃ f, Picture x S joinedPair f ∧ ∀ i, (∃ w ∉ S, Orth x (f i) w) ↔ i ∈ ({0, 1, 2, 3} : Finset (Fin 6))

/-- `S` is the eight-ray shape, and exactly the rays 0, 1, 2, 7 have a right angle to a ray outside. -/
def IsFork (x : V → E) (S : Set V) : Prop :=
  ∃ f, Picture x S fork f ∧ ∀ i, (∃ w ∉ S, Orth x (f i) w) ↔ i ∈ ({0, 1, 2, 7} : Finset (Fin 8))

/-- `S` is a ray `v` and a base, or a ray `v` and the six-ray shape; every base of `S` is a private base. -/
def IsRayAnd (x : V → E) (S : Set V) : Prop :=
  ∃ v ∈ S, (PrivateBase x (S \ {v}) ∧ S.ncard = 4) ∨
    (∃ f, Picture x (S \ {v}) joinedPair f ∧ PrivateBase x {f 0, f 1, f 4} ∧ PrivateBase x {f 2, f 3, f 5} ∧ S.ncard = 7)

end SmallCuts
