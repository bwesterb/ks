import EqualPairs.Data
import IntegralRank.Statement

/-!
# Two equal ray bits: definitions and statements (math-model 057zzbd, 057zzbe, 057zzbf)

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x`: all right angles between the
rays `x v`; `RealRays x`: nonzero vectors on different lines; `IsKS x`: such vectors without a colouring; `used T`: the rays in some member of `T`; `row t`: the row of `t` over the field with two elements;
`ParityBlocks.Bases x T`: the members of `T` are bases of the rays `x`; `boundary T`: the rays in an odd number of members of `T`; `colourings x`: the sets of rays with one ray in every basis and no right angle;
`Placed l x`: real rays with at least the right angles of the triples `l`; `Congruent x y`: the same lines after an isometry; `cosSq u v`: the squared cosine.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)
open EvenBases (mult used row)
open ParityBlocks

namespace EqualPairs

/-! ### The eight configurations -/

/-- The value at `θ` of a whole number of the field. -/
noncomputable def ev (θ : ℝ) (l : List ℤ) : ℝ := l.foldr (fun a r => a + θ * r) 0

namespace Config

/-- Coordinate `k` of ray `v`. -/
def coord (D : Config) (v : Fin 25) (k : ℕ) : List ℤ := (D.rays.getD v []).getD k []

/-- Coefficient `k` of the form. -/
def form (D : Config) (k : ℕ) : List ℤ := D.metric.getD k []

/-- `θ` solves the equation, and the form is positive there.  (For list 16 there are two such numbers, for the others one.) -/
def Root (D : Config) (θ : ℝ) : Prop := ev θ (D.q ++ [1]) = 0 ∧ 0 < ev θ (D.form 0) ∧ 0 < ev θ (D.form 1) ∧ 0 < ev θ (D.form 2)

/-- **The 25 rays.** -/
noncomputable def ray (D : Config) (θ : ℝ) (v : Fin 25) : E := !₂[√(ev θ (D.form 0)) * ev θ (D.coord v 0), √(ev θ (D.form 1)) * ev θ (D.coord v 1), √(ev θ (D.form 2)) * ev θ (D.coord v 2)]

/-- The right angles of the text: within a listed basis, or in the third column of the table. -/
def right (D : Config) (v w : Fin 25) : Bool := near D.bases v w || D.extra.contains (v, w) || D.extra.contains (w, v)

end Config

/-- The squared cosine of the angle between two vectors. -/
noncomputable def cosSq (u v : E) : ℝ := ⟪u, v⟫_ℝ ^ 2 / (⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ)

/-- **What 057zzbd says of one configuration** at `θ`. -/
structure Described (D : Config) (θ : ℝ) : Prop where
  rays : RealRays (D.ray θ)
  right : ∀ v w, v ≠ w → (⟪D.ray θ v, D.ray θ w⟫_ℝ = 0 ↔ D.right v w = true)
  bases : ∀ t, (orthGraph (D.ray θ)).IsNClique 3 t ↔ t ∈ fam D.bases
  sixteen : (fam D.bases).card = 16
  once : ∀ v, mult (fam D.bases) v = if v = 0 ∨ v = 1 then 1 else 2
  sum : ∑ t ∈ fam D.bases, row t = row {0, 1}
  only : ∀ T, Bases (D.ray θ) T → (boundary T).card = 2 → boundary T = {0, 1}
  noSingle : ∀ T, Bases (D.ray θ) T → (boundary T).card ≠ 1
  equal : ∀ S ∈ colourings (D.ray θ), 0 ∈ S ↔ 1 ∈ S
  zeros : {S ∈ colourings (D.ray θ) | 0 ∉ S ∧ 1 ∉ S}.ncard = D.zeros
  ones : {S ∈ colourings (D.ray θ) | 0 ∈ S ∧ 1 ∈ S}.ncard = D.ones
  angle : ∀ s : ℝ, 0 < s ∧ s < 1 ∧ ev s D.angle = 0 ↔ s = cosSq (D.ray θ 0) (D.ray θ 1)

/-- **057zzbd, the table**: every configuration exists, and is as described. -/
def EightExist : Prop := ∀ i, (∃ θ, (config i).Root θ) ∧ ∀ θ, (config i).Root θ → Described (config i) θ

/-- **Uniqueness**: real rays with at least the right angles of the sixteen bases are the configuration, up to an isometry. -/
def Rigid (D : Config) : Prop := ∀ y : Fin 25 → E, Placed D.bases y → ∃ θ, D.Root θ ∧ ParityBlocks.Congruent y (D.ray θ)

/-- **One shape for each list**: any two placements of a list are the same up to an isometry and the names of the rays.  (Without new names there are two placements of list 16.) -/
def OneShape : Prop := ∀ (i : Fin 8) (a b : ℝ), (config i).Root a → (config i).Root b → ∃ m : Equiv.Perm (Fin 25), ParityBlocks.Congruent ((config i).ray a ∘ m) ((config i).ray b)

/-- **The eight are different**, whatever the names of the rays. -/
def Distinct : Prop := ∀ (i j : Fin 8) (a b : ℝ) (m : Equiv.Perm (Fin 25)), (config i).Root a → (config j).Root b → ParityBlocks.Congruent ((config i).ray a ∘ m) ((config j).ray b) → i = j

/-- Rays of `y`, named by `f`, that are configuration `D` up to an isometry. -/
def Copy (D : Config) {V : Type} (y : V → E) (f : Fin 25 → V) : Prop := Function.Injective f ∧ ∃ θ, D.Root θ ∧ ParityBlocks.Congruent (y ∘ f) (D.ray θ)

/-- Rays of `y`, named by `f`, with the right angles of the sixteen bases of `D`. -/
def ListIn (D : Config) {V : Type} (y : V → E) (f : Fin 25 → V) : Prop := Function.Injective f ∧ Placed D.bases (y ∘ f)

/-! ### Further rays (057zzbf, section 1) -/

/-- The rays outside: a right angle between two of them. -/
def outer {H : Type} (z : Fin 25 ⊕ H → E) : SimpleGraph H := (orthGraph z).comap Sum.inr

/-- **`L(H)`**: the colourings of the 25 rays without an extension to the rays `H`. -/
def blocked {H : Type} [DecidableEq H] (z : Fin 25 ⊕ H → E) : Set (Finset (Fin 25)) := {S ∈ colourings (z ∘ Sum.inl) | ¬∃ S' ∈ colourings z, ∀ v, Sum.inl v ∈ S' ↔ v ∈ S}

/-- **What `pair_components.cpp` shows**, inequality (1): one of the eight configurations and one to six further rays, connected by their right angles, each with at least three right angles and in some basis: `3 L ≤ 8 m`, or
`3 L ≤ 9` for `m = 1`. -/
def ComponentBound : Prop := ∀ (i : Fin 8) (θ : ℝ) (H : Type) [Fintype H] [DecidableEq H] (z : Fin 25 ⊕ H → E), (config i).Root θ → z ∘ Sum.inl = (config i).ray θ → RealRays z → Fintype.card H ≤ 6 → (outer z).Connected →
  (∀ h, 3 ≤ ((orthGraph z).neighborSet (Sum.inr h)).ncard) → (∀ h, ∃ t, (orthGraph z).IsNClique 3 t ∧ Sum.inr h ∈ t) → 3 * (blocked z).ncard ≤ 8 * Fintype.card H + if Fintype.card H = 1 then 1 else 0

/-- **The extension lemma**: at most 31 real rays that contain one of the eight configurations have a colouring. -/
def SixMore : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → E), RealRays y → Fintype.card V ≤ 31 → (∃ i f, Copy (config i) y f) → (colourings y).Nonempty

/-! ### The results of other notes, only ever hypotheses -/

/-- **From 057zzbc**: in an uncolourable system on at most 31 rays no list of bases has a boundary of one ray. -/
def NoSingleton : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), IsKS x → Fintype.card V ≤ 31 → Bases x T → (boundary T).card ≠ 1

/-- **From 057zzbe**: an uncolourable system on at most 30 rays with a boundary of two rays contains one of the eight lists. -/
def LargePairs : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), IsKS x → Fintype.card V ≤ 30 → Bases x T → (boundary T).card = 2 → ∃ i f, ListIn (config i) x f

/-- **From 057zzbd**: a boundary of two rays on at most 27 real rays contains one of the eight lists. -/
def FirstPairs : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → (used T).card ≤ 27 → Bases x T → (boundary T).card = 2 → ∃ i f, ListIn (config i) x f

/-! ### The theorems on two columns (057zzbf) -/

/-- The row of a basis without the columns `v` and `w`. -/
def rowOff {V : Type} [DecidableEq V] (v w : V) (t : Finset V) : {u : V // u ≠ v ∧ u ≠ w} → ZMod 2 := fun u => row t u.1

/-- **057zzbf, the theorem**: in an uncolourable system on at most 30 rays the rows of any list of bases stay independent over two elements when any two columns are deleted. -/
def TwoColumns : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Fintype.card V ≤ 30 → IsKS x → Bases x T → ∀ v w : V, LinearIndependent (ZMod 2) fun t : T => rowOff v w t.1

/-- **All parities of the bases and any two ray bits** can be prescribed together. -/
def TwoBits : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), Fintype.card V ≤ 30 → IsKS x → ∀ (c : Finset V → ZMod 2) (v w : V) (α β : ZMod 2), v ≠ w →
  ∃ g : V → ZMod 2, (∀ t, (orthGraph x).IsNClique 3 t → ∑ u ∈ t, g u = c t) ∧ g v = α ∧ g w = β

/-- **The binary kernel**: the solutions of all homogeneous parity equations do not vanish at any ray, and separate any two rays (the columns of a kernel basis are nonzero and different). -/
def KernelSeparates : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), Fintype.card V ≤ 30 → IsKS x → ∀ v w : V, v ≠ w →
  (∃ g : V → ZMod 2, (∀ t, (orthGraph x).IsNClique 3 t → ∑ u ∈ t, g u = 0) ∧ g v ≠ 0) ∧ ∃ g : V → ZMod 2, (∀ t, (orthGraph x).IsNClique 3 t → ∑ u ∈ t, g u = 0) ∧ g v ≠ g w

/-- **Section 5, triples**: through 29 rays a boundary of three rays with a right angle among them is a basis; through 30 if the right angle lies in a basis of the system. -/
def Triples : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (p q : V), IsKS x → Bases x T → (boundary T).card = 3 → p ∈ boundary T → q ∈ boundary T → (orthGraph x).Adj p q →
  (Fintype.card V ≤ 29 ∨ Fintype.card V ≤ 30 ∧ ∃ r, (orthGraph x).IsNClique 3 {p, q, r}) → (orthGraph x).IsNClique 3 (boundary T)

/-- **The consequence for 31 rays**: there a list of bases with a boundary of two rays covers at least 28 rays. -/
def Covers28 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Fintype.card V ≤ 31 → IsKS x → Bases x T → (boundary T).card = 2 → 28 ≤ (used T).card

end EqualPairs
