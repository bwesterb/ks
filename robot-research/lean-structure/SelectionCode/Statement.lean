import TenAway.Main
import ThreeOnAPlane.Main

/-!
# The code of unselected rays: definitions (math-model 082b, 082c, 082d)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

`G` is a graph on the finite set `V` of rays (joined = at a right angle), `T` a list of bases, triangles of `G` (hypothesis `Tri G T`).  Everything up to section 5 is about graphs; no
geometry.  A word `b : V → F2` has `b v = 1` for an UNSELECTED ray and `b v = 0` for a selected one.  From other libraries: `GraphUncolourable G T` (every set of rays without two joined ones
misses some base of `T`), `FlatBudget.Flat T` (each ray in at most two bases), `IsKS x`, `orthGraph x` (all right angles), `bases G` (all triangles), `mul G v` (the number of bases through `v`).
-/

open scoped InnerProductSpace

namespace SelectionCode

open Classical TriangleRules Module

noncomputable section

/-- The field with two elements. -/
abbrev F2 := ZMod 2

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V))

/-! ### 1. Words, sites, labels (082b, section 1) -/

/-- The list consists of triangles of `G`. -/
def Tri : Prop := ∀ t ∈ T, G.IsNClique 3 t

/-- `c` (the selected rays) is a colouring: no two joined, one in every base. -/
def IsCol (c : Set V) : Prop := (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c

/-- The **extra pairs**: `{a, b}` joined, in no common base of the list. -/
def extraPairs : Finset (Finset V) := {p | ∃ a b, G.Adj a b ∧ p = {a, b} ∧ ∀ t ∈ T, ¬(a ∈ t ∧ b ∈ t)}

/-- The **sites**: the bases and the extra pairs. -/
def sites : Finset (Finset V) := T ∪ extraPairs G T

/-- The **code** `C`: the words with sum zero on every base, the kernel of the incidence matrix. -/
def code : Submodule F2 (V → F2) where
  carrier := {b | ∀ t ∈ T, ∑ v ∈ t, b v = 0}
  zero_mem' := by intro t _; simp
  add_mem' := by intro a b ha hb t ht; simp [Finset.sum_add_distrib, ha t ht, hb t ht]
  smul_mem' := by intro r a ha t ht; simp [← Finset.mul_sum, ha t ht]

/-- The row of the set `U` in the incidence matrix: 1 on `U`. -/
def row {V : Type} (U : Finset V) : V → F2 := fun v => if v ∈ U then 1 else 0

/-- The bases are **independent** over `F2`. -/
def Independent {V : Type} (T : Finset (Finset V)) : Prop := LinearIndependent F2 fun t : {t // t ∈ T} => row t.1

/-- The symbol of `b` at the site `F` is zero (`00`, and then also the third bit): a hole. -/
def Hole {V : Type} (b : V → F2) (F : Finset V) : Prop := ∀ v ∈ F, b v = 0

/-- The label `λ_v`: evaluation at `v`, in the dual of `C`. -/
def lam (v : V) : Dual F2 (code T) := (LinearMap.proj v).comp (code T).subtype

/-- The space spanned by the labels of the rays in `U`.  For a site `F` this is `V_F`; for a family `A` of sites `V_A = labels T (rays A)`. -/
def labels (U : Finset V) : Submodule F2 (Dual F2 (code T)) := Submodule.span F2 (lam T '' (U : Set V))

/-- The number of independent labels in `U`. -/
def rk (U : Finset V) : ℕ := finrank F2 (labels T U)

/-- The rays read by a family of sites. -/
def rays {V : Type} [DecidableEq V] (A : Finset (Finset V)) : Finset V := A.biUnion id

/-- A proper three-colouring: different colours at joined rays. -/
def Three : Prop := ∃ k : V → Fin 3, ∀ a b, G.Adj a b → k a ≠ k b

/-- The symbols at the site `F` of the words in `D`. -/
def symbols {V : Type} (D : Submodule F2 (V → F2)) (F : Finset V) : Submodule F2 (F → F2) := D.map (LinearMap.funLeft F2 F2 (Subtype.val : F → V))

/-- `v` is in an odd number of the bases `S`. -/
def Odds {V : Type} (S : Finset (Finset V)) (v : V) : Prop := Odd {t ∈ S | v ∈ t}.card

/-! ### 2. The matrix of a cut (082b, section 2) -/

/-- What the family `A` of sites reads in the word `b`: the symbol at each site of `A`. -/
def read {V : Type} (A : Finset (Finset V)) (b : V → F2) : (F : {F // F ∈ A}) → {v // v ∈ F.1} → F2 := fun _ v => b v.1

/-- **The matrix of the code across a cut** `(A, D)` of the sites, entries in any field: 1 at the pairs of strings that one word of the code gives, 0 elsewhere. -/
def cutMatrix (K : Type) [Field K] (A D : Finset (Finset V)) :
    Matrix ((F : {F // F ∈ A}) → {v // v ∈ F.1} → F2) ((F : {F // F ∈ D}) → {v // v ∈ F.1} → F2) K :=
  fun r c => if ∃ b ∈ code T, read A b = r ∧ read D b = c then 1 else 0

/-- **The legal boundary strings** of one side: the values on `R` of the words that have even parity at the bases of `A` and no hole at a site of `A`. -/
def typ (A : Finset (Finset V)) (R : Finset V) : Set (R → F2) :=
  {s | ∃ b : V → F2, (∀ t ∈ T, t ∈ A → ∑ v ∈ t, b v = 0) ∧ (∀ F ∈ A, ¬Hole b F) ∧ ∀ v : R, s v = b v}

/-! ### 3. The multigraph of a flat list (082b, section 4) -/

/-- The bases through `v`. -/
def thr {V : Type} [DecidableEq V] (T : Finset (Finset V)) (v : V) : Finset (Finset V) := {t ∈ T | v ∈ t}

/-- The ends of the ray `v` in the multigraph `K`, whose vertices are the bases and the ground `none`: the two bases of a shared ray, the base of a private ray and the ground. -/
def IsEnds (v : V) (i j : Option {t // t ∈ T}) : Prop :=
  i ≠ j ∧ (∀ t : {t // t ∈ T}, v ∈ t.1 ↔ i = some t ∨ j = some t)

/-- `K - U`: the bases and the ground, joined by a ray that is not in `U` (parallel edges give the same graph). -/
def without (U : Finset V) : SimpleGraph (Option {t // t ∈ T}) where
  Adj i j := ∃ v ∉ U, IsEnds T v i j
  symm := ⟨fun _ _ ⟨v, h, n, e⟩ => ⟨v, h, n.symm, fun t => (e t).trans or_comm⟩⟩
  loopless := ⟨fun _ ⟨_, _, n, _⟩ => n rfl⟩

/-- The number of components of `K - U`; isolated vertices count. -/
def comps (U : Finset V) : ℕ := Nat.card (without T U).ConnectedComponent

/-- **The combinatorial conditions of 3-space**: two bases have at most one common ray; no three bases have three different common rays in pairs, and no four in a ring.  (The graph `H` is simple
with girth at least five.) -/
structure Girth5 : Prop where
  linear : ∀ s ∈ T, ∀ t ∈ T, ∀ a ∈ s, ∀ b ∈ s, a ∈ t → b ∈ t → s ≠ t → a = b
  three : ∀ s ∈ T, ∀ t ∈ T, ∀ u ∈ T, ∀ a b c, a ∈ s → a ∈ t → b ∈ t → b ∈ u → c ∈ u → c ∈ s → s ≠ t → t ≠ u → u ≠ s → a = b
  four : ∀ r ∈ T, ∀ s ∈ T, ∀ t ∈ T, ∀ u ∈ T, ∀ a b c d, a ∈ r → a ∈ s → b ∈ s → b ∈ t → c ∈ t → c ∈ u → d ∈ u → d ∈ r → a ≠ b → b ≠ c → c ≠ d → d ≠ a → a = c ∨ b = d

/-- The rays in two or more bases. -/
def shared : Finset V := {v | 2 ≤ (thr T v).card}

/-- `d(t)`: the shared rays of the base `t`; `t` has at least two private rays if there is at most one. -/
def sharedOf (t : Finset V) : Finset V := {v ∈ t | v ∈ shared T}

/-- The words of the code that vanish at all private rays: the cycle space of `H`; its dimension is `c`. -/
def cycles : Submodule F2 (V → F2) where
  carrier := {b | b ∈ code T ∧ ∀ v ∉ shared T, b v = 0}
  zero_mem' := ⟨(code T).zero_mem, fun _ _ => rfl⟩
  add_mem' := fun ha hb => ⟨(code T).add_mem ha.1 hb.1, fun v hv => by simp [ha.2 v hv, hb.2 v hv]⟩
  smul_mem' := fun r _ ha => ⟨(code T).smul_mem r ha.1, fun v hv => by simp [ha.2 v hv]⟩

/-- `h`: the bases with at least two shared rays. -/
def linked : Finset (Finset V) := {t ∈ T | 2 ≤ (sharedOf T t).card}

/-! ### 4. Sufficient lists of tests (082c) -/

/-- `I` **suffices**: no word of the code is without a hole on `I`. -/
def Sufficient (I : Finset (Finset V)) : Prop := ∀ b ∈ code T, ∃ F ∈ I, Hole b F

/-- `I` is **irredundant**: it suffices, and it does not after deleting any site. -/
structure Irredundant (I : Finset (Finset V)) : Prop where
  suff : Sufficient T I
  needs : ∀ F ∈ I, ¬Sufficient T (I.erase F)

/-- `Δ(J) = dim V_I - dim V_{I - J}`. -/
def Delta (I J : Finset (Finset V)) : ℕ := rk T (rays I) - rk T (rays (I \ J))

/-- `v` is private: in exactly one base. -/
def Private (v : V) : Prop := (thr T v).card = 1

/-- **Ray-critical**: without any one ray there is a colouring (for the bases that miss it). -/
def Crit : Prop := ∀ x, ∃ c : Set V, x ∉ c ∧ (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ t ∈ T, x ∉ t → ∃ a ∈ t, a ∈ c

end

/-! ### 5. Results of other texts, only ever hypotheses -/

/-- **057zzaq** (computer-assisted): on at most 31 real rays, for every list of bases that is uncolourable with all right angles, the bases of the list are independent over `F2`. -/
def FullRank : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Tri (orthGraph x) T → GraphUncolourable (orthGraph x) T → Fintype.card V ≤ 31 → Independent T

/-- `A` and `B` cover all rays, neither alone does, and every right angle is inside one of them. -/
structure Sides {V : Type} (x : V → E) (A B : Finset V) : Prop where
  cover : ∀ v, v ∈ A ∨ v ∈ B
  properA : ∃ v, v ∉ A
  properB : ∃ v, v ∉ B
  inside : ∀ a b, (orthGraph x).Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B)

/-- **054d** (computer-assisted): a ray-critical system of at most 31 rays that is a union of two such sides with at most 18 rays each: at least four common rays. -/
def FourCommon : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (A B : Finset V), OneCut.RayCritical x → Fintype.card V ≤ 31 → Sides x A B → A.card ≤ 18 → B.card ≤ 18 → 4 ≤ (A ∩ B).card

/-- **What 082c, section 3, and 082d use of other texts.** -/
structure Inputs : Prop where
  /-- 056ay: every ray misses at least ten bases -/
  ten : TenAway.RuleOfTen
  /-- 056x: at least twelve bases through 30 rays -/
  twelve : TwelveThroughThirty.TwelveBases

/-- What 082d, section 1, uses in addition. -/
structure CutInputs : Prop extends Inputs where
  /-- 054d -/
  common : FourCommon
  /-- the searches behind 051c (00 needs 20 rays), 051e (a forced 0 needs 20 rays) and 053 (rays of a plane) -/
  searches : ThreeOnAPlane.Searches

/-- **The systems of 082c, section 3, and 082d**: an uncolourable set of rays with exactly twelve bases, each ray in one. -/
structure TwelveCovered {V : Type} [Fintype V] (x : V → E) : Prop where
  ks : IsKS x
  covered : ∀ v, 1 ≤ TwoThreefold.mul (orthGraph x) v
  twelve : (TwoThreefold.bases (orthGraph x)).card = 12

end

end SelectionCode
