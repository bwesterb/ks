import ParityBlocks.Statement
import IntegralRank.Statement

/-!
# One ray as a sum of bases modulo two: definitions and statements (math-model 057zzba, 057zzbb)

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles between the rays
`x v`); `RealRays x`: nonzero vectors on different lines; `IsKS x`: such vectors without a colouring; `mult T v`: the number of members of `T` that contain `v`; `used T`: the rays in some member of `T`;
`row t`: the row of `t` over the field with two elements; `Bases x T`: the members of `T` are bases of the rays `x`; `boundary T`: the rays in an odd number of members of `T`; `frameGraph T`: two different rays in
a common member; `Found n m L G`: a graph in the list `L` (graph6 digits) is contained in `G`; `ParityBlocks.PairLists`: the lists of 057zzay are complete; `IntegralRank.FullBinary`: 057zzaq.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)
open EvenBases (mult used row mates numFour)
open ListedSigns (frameGraph Found)
open ParityBlocks (Bases boundary)

namespace SingleBit

section
variable {V : Type} [DecidableEq V]

/-- **The profile that is left**: 19 triples on 29 rays, `v` in one of them, every other ray in two. -/
structure Nineteen (T : Finset (Finset V)) (v : V) : Prop where
  card : T.card = 19
  rays : (used T).card = 29
  once : mult T v = 1
  twice : ∀ w ∈ used T, w ≠ v → mult T w = 2

/-- **The graph on the bases**: two of them are joined if they share a ray. -/
def baseGraph (T : Finset (Finset V)) : SimpleGraph T where
  Adj s t := s ≠ t ∧ (s.1 ∩ t.1).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The shape of the graph on the 19 bases in the text: connected, one vertex of degree two, all others of degree three, no triangle and no quadrangle (girth at least five). -/
structure Shape (T : Finset (Finset V)) (v : V) : Prop where
  connected : (baseGraph T).Connected
  degree : ∀ t : T, ((baseGraph T).neighborSet t).ncard = if v ∈ t.1 then 2 else 3
  triangle : ∀ a b c, ¬((baseGraph T).Adj a b ∧ (baseGraph T).Adj b c ∧ (baseGraph T).Adj c a)
  quadrangle : ∀ a b c d, a ≠ c → b ≠ d → ¬((baseGraph T).Adj a b ∧ (baseGraph T).Adj b c ∧ (baseGraph T).Adj c d ∧ (baseGraph T).Adj d a)

/-- `d(v)`: the sum of `r(w) - 2` over the mates of `v`; a mate in only one base counts -1. -/
def excess (T : Finset (Finset V)) (v : V) : ℤ := ∑ w ∈ mates T v, ((mult T w : ℤ) - 2)

/-- **A profile** of 057zzba, section 1: `t` triples on `n` rays; one ray, in `r` of them, is in an odd number; `k` rays are in four and all others in two; no two rays with two common neighbours; the two bounds of
section 1 for every ray.  No vectors. -/
structure Lone (t r k n : ℕ) (T : Finset (Finset V)) : Prop where
  three : ∀ s ∈ T, s.card = 3
  card : T.card = t
  rays : (used T).card = n
  centre : ∃ v, boundary T = {v} ∧ mult T v = r
  rest : ∀ w ∈ used T, w ∉ boundary T → mult T w = 2 ∨ mult T w = 4
  four : numFour T = k
  square : ∀ a b c d, a ≠ b → c ≠ d → ¬((frameGraph T).Adj a c ∧ (frameGraph T).Adj b c ∧ (frameGraph T).Adj a d ∧ (frameGraph T).Adj b d)
  star : ∀ v ∈ used T, 1 + 6 * (mult T v : ℤ) + 2 * excess T v ≤ n ∧ 5 * (mult T v : ℤ) + 2 * excess T v ≤ t

end

/-- `Lone` with the four numbers `(t, r, k, n)`. -/
def LoneRow {V : Type} [DecidableEq V] (p : ℕ × ℕ × ℕ × ℕ) (T : Finset (Finset V)) : Prop := Lone p.1 p.2.1 p.2.2.1 p.2.2.2 T

/-- `(t, r, k, n)` for which the generator finds graphs (the table of section 2; 689, 972, 5,273, 18,948, 32, 4,611, 17,305, 130,853, 289,140, 40 graphs). -/
def listed : List (ℕ × ℕ × ℕ × ℕ) := [(17, 3, 0, 25), (17, 1, 0, 26), (19, 1, 1, 28), (19, 3, 0, 28), (21, 3, 3, 28), (21, 1, 3, 29), (21, 3, 2, 29), (21, 1, 2, 30), (21, 3, 1, 30), (23, 3, 4, 30)]

/-- The other numbers that section 1 leaves; the generator finds no graph. -/
def noGraph : List (ℕ × ℕ × ℕ × ℕ) := [(19, 1, 4, 25), (19, 1, 3, 26), (21, 1, 6, 26), (19, 1, 2, 27), (21, 1, 5, 27), (21, 1, 4, 28), (23, 1, 7, 28), (23, 1, 6, 29), (23, 1, 5, 30), (25, 1, 8, 30), (21, 3, 5, 26), (21, 3, 4, 27),
  (23, 3, 6, 28), (23, 3, 5, 29), (25, 3, 7, 30)]

/-! ### 057zzba -/

/-- **057zzba, section 1**: if one ray of a list of bases on at most 30 real rays is in an odd number of them, then so it is in a sublist with one of the listed profiles, or with the profile that is set aside. -/
def Profiles : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (v : V), RealRays x → Bases x T → (used T).card ≤ 30 → boundary T = {v} →
  ∃ T₀ ⊆ T, boundary T₀ = {v} ∧ (Nineteen T₀ v ∧ Shape T₀ v ∨ ∃ p ∈ listed ++ noGraph, LoneRow p T₀)

/-- **057zzba, the theorem**: on at most 28 real rays no single ray is in an odd number of the bases of a list. -/
def NoSingle28 : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → Bases x T → (used T).card ≤ 28 → (boundary T).card ≠ 1

/-- The same in the words of the text: the span over two elements of the rows of all bases contains no unit vector. -/
def NoUnitVector28 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), Fintype.card V ≤ 28 → RealRays x → ∀ v : V, Pi.single v (1 : ZMod 2) ∉ Submodule.span (ZMod 2) (row '' {t | (orthGraph x).IsNClique 3 t})

/-- **Through 30 rays**: only the profile with 19 bases on 29 rays is left. -/
def Only19 : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (v : V), RealRays x → Bases x T → (used T).card ≤ 30 → boundary T = {v} → ∃ T₀ ⊆ T, Nineteen T₀ v ∧ Shape T₀ v

/-- **057zzba, end of section 3**: without the basis at `v` the 19 bases leave 18 on 28 rays; exactly two rays are in one of them, they are at a right angle, and all others are in two. -/
def EighteenLeft : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (v : V), Bases x T → Nineteen T v →
  ∃ t ∈ T, ∃ p q, t = {v, p, q} ∧ (orthGraph x).Adj p q ∧ (T.erase t).card = 18 ∧ (used (T.erase t)).card = 28 ∧ boundary (T.erase t) = {p, q} ∧ ∀ w ∈ used (T.erase t), mult (T.erase t) w = if w = p ∨ w = q then 1 else 2

/-- **"Equivalently"**: on at most 28 rays, if the bases of a list can have the parities `c`, then they can with any one ray bit set either way. -/
def OneBit28 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Fintype.card V ≤ 28 → RealRays x → Bases x T → ∀ c : T → ZMod 2, (∃ g : V → ZMod 2, ∀ t : T, ∑ w ∈ t.1, g w = c t) →
  ∀ (v : V) (α : ZMod 2), ∃ g : V → ZMod 2, (∀ t : T, ∑ w ∈ t.1, g w = c t) ∧ g v = α

/-- With all parities odd: every ray bit can be chosen. -/
def Odd28 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), Fintype.card V ≤ 28 → RealRays x → ∀ (v : V) (α : ZMod 2), ∃ g : V → ZMod 2, (∀ t, (orthGraph x).IsNClique 3 t → ∑ w ∈ t, g w = 1) ∧ g v = α

/-! ### 057zzbb -/

/-- **The extension lemma**: 19 bases with the profile above on 29 of at most 30 rays: the whole system (all right angles, all bases) has a colouring in which the ray outside is 0. -/
def ExtensionLemma : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (v : V), Fintype.card V ≤ 30 → RealRays x → Bases x T → Nineteen T v →
  ∃ c : Finset V, c ⊆ used T ∧ (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) ∧ ∀ t, (orthGraph x).IsNClique 3 t → ∃ a ∈ t, a ∈ c

/-- **The computer search of 057zzbb** (sections 1 to 3), only about the 29 rays and at most one further ray: a set of old rays with one ray in each of the 19 bases, no right angle in it, a ray in every further basis
of old rays, and an end of every right angle that forms a basis with the further ray. -/
def ExtensionSearch : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (v : V), RealRays x → Bases x T → Nineteen T v → (∀ y z, y ∉ used T → z ∉ used T → y = z) →
  ∃ c ⊆ used T, (∀ t ∈ T, (c ∩ t).card = 1) ∧ (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) ∧ (∀ t ⊆ used T, t ∉ T → (orthGraph x).IsNClique 3 t → ∃ a ∈ t, a ∈ c) ∧
    ∀ y ∉ used T, ∀ a ∈ used T, ∀ b ∈ used T, (orthGraph x).IsNClique 3 {y, a, b} → a ∈ c ∨ b ∈ c

/-- The row of a basis without the column `v`. -/
def rowOff {V : Type} [DecidableEq V] (v : V) (t : Finset V) : {w : V // w ≠ v} → ZMod 2 := fun w => row t w.1

/-- **057zzbb, the theorem**: in an uncolourable system on at most 30 rays the rows of any list of bases stay independent over two elements when any one column is deleted. -/
def DeleteOne30 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Fintype.card V ≤ 30 → IsKS x → Bases x T → ∀ v : V, LinearIndependent (ZMod 2) fun t : T => rowOff v t.1

/-- **The consequence**: all parities of the bases and one ray bit can be prescribed together. -/
def OneBit30 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), Fintype.card V ≤ 30 → IsKS x → ∀ (c : Finset V → ZMod 2) (v : V) (α : ZMod 2),
  ∃ g : V → ZMod 2, (∀ t, (orthGraph x).IsNClique 3 t → ∑ w ∈ t, g w = c t) ∧ g v = α

end SingleBit
