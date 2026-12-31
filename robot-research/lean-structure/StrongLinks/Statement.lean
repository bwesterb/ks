import SevenAndThree.Statement
import TwoWinners.Statement

/-!
# Seven or eight strongly linked bases: definitions and statements (math-model 056bp25 to 056bp29)

Definitions and statements (as `Prop`s) only.  Theorems: `Winners.lean`, `Harmonic.lean`, `Criterion.lean` (056bp26, section 1), `Table.lean`, `Losses.lean` (056bp25, section 1), `Prescribed.lean` (056bp28),
`Rigid.lean`, `Ninth.lean`, `Count.lean` (056bp29), `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.
From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles between the rays `x v`); `IsKS x`: nonzero vectors on different lines without a colouring; `GraphUncolourable G T`: every set of
vertices without two joined ones misses a member of `T`; `EndPrices.bases G`: all triangles of `G`; `PatternRule.dir`: the uniform probability measure on directions; `SevenAndThree`: `RealRays x` (nonzero, on
different lines), `SevenContacts x e` (seven disjoint bases `e i` with all 21 contacts; triangles across three bases are allowed), `Independent`, `Available G c a` (no ray of the selection `c` is at a right
angle to `a`), `Forced G c T a` (`a` is the only available ray of `T`, and not selected), `Choice G F c y` (one available ray in each base `F i`, those of disjoint bases not at a right angle), `Colours x e N S`
(the selection `S` has no right angle and has a ray in each of the seven bases, in each triangle of their 21 rays, so in the four transverse triples, and in each base of `N`), `OnePattern` (the search of
056bp23: up to order there is one table of contacts).
**A base is any orthogonal triple of the rays**, listed or not; where only listed bases count, the list is called `T`.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree

namespace StrongLinks

/-! ### 1. Winners and a strategy on the sphere (056bp26, section 1) -/

/-- The ray `f a` wins the base `f` at the direction `p`: it is nearer to `p` than the other two. -/
def Wins (f : Fin 3 → E) (a : Fin 3) (p : E) : Prop := ∀ b, b ≠ a → ⟪p, f b⟫_ℝ ^ 2 < ⟪p, f a⟫_ℝ ^ 2

/-- **The bad event** for the further base `f` and the old selection `P` (labels of old rays `o`): `f` has no selected old ray, and its winner is at a right angle to a selected old ray. -/
def Bad {κ : Type} (o : κ → E) (P : Set κ) (f : Fin 3 → E) : Set E :=
  {p | (∀ i ∈ P, ∀ a, ∀ r : ℝ, f a ≠ r • o i) ∧ ∃ a, Wins f a p ∧ ∃ i ∈ P, ⟪f a, o i⟫_ℝ = 0}

/-- **A strategy**: at the direction `p` take the old colouring `c` with probability `q p c`, and give up otherwise. -/
structure Strategy {K : ℕ} (q : E → Fin K → ℝ) : Prop where
  meas : ∀ c, Measurable fun p => q p c
  nonneg : ∀ p c, 0 ≤ q p c
  sum_le : ∀ p, ∑ c, q p c ≤ 1

/-- The probability of giving up. -/
noncomputable def giveUp {K : ℕ} (q : E → Fin K → ℝ) : ℝ := 1 - ∑ c, ∫ p, q p c ∂PatternRule.dir

/-- The probability `C(f)` of the bad event. -/
noncomputable def badProb {κ : Type} {K : ℕ} (o : κ → E) (P : Fin K → Set κ) (q : E → Fin K → ℝ) (f : Fin 3 → E) : ℝ :=
  ∑ c, ∫ p in Bad o (P c) f, q p c ∂PatternRule.dir

/-- **The certified inequality**: some strategy has `δ + 5 C(f) ≤ A` for every orthonormal base `f` of space. -/
def Certified {κ : Type} {K : ℕ} (o : κ → E) (P : Fin K → Set κ) (A : ℝ) : Prop :=
  ∃ q : E → Fin K → ℝ, Strategy q ∧ ∀ f : Fin 3 → E, Orthonormal ℝ f → giveUp q + 5 * badProb o P q f ≤ A

/-! ### 2. Tables of contacts and palettes -/

/-- A table of contacts: the slot in base `i` of the contact with base `j`; `none`: no contact. -/
abbrev Table (n : ℕ) := Fin n → Fin n → Option (Fin 3)

/-- **`n` disjoint bases whose right angles are exactly those of the table** (and those in the bases). -/
structure Exactly {V : Type} {n : ℕ} (x : V → E) (e : Fin n → Fin 3 → V) (T : Table n) : Prop where
  base : ∀ i a b, a ≠ b → ⟪x (e i a), x (e i b)⟫_ℝ = 0
  disjoint : ∀ i j a b, e i a = e j b → i = j ∧ a = b
  contact : ∀ i j, i ≠ j → ∀ a b, ⟪x (e i a), x (e j b)⟫_ℝ = 0 ↔ T i j = some a ∧ T j i = some b

/-- The table of the complete seven (056bp23). -/
def full : Table 7 := fun i j => if i = j then none else some (slot i j)

/-- The two tables with one missing contact, between the bases 5 and 6 (057f, 057h; computed with `seven_more.py`). -/
def missing : Fin 2 → Table 7 :=
  ![![![none, some 0, some 0, some 1, some 1, some 0, some 2],
      ![some 0, none, some 1, some 1, some 2, some 2, some 2],
      ![some 0, some 1, none, some 2, some 2, some 1, some 0],
      ![some 0, some 1, some 2, none, some 1, some 2, some 0],
      ![some 0, some 1, some 1, some 2, none, some 2, some 2],
      ![some 0, some 1, some 2, some 1, some 2, none, none],
      ![some 0, some 1, some 1, some 1, some 0, none, none]],
    ![![none, some 0, some 0, some 1, some 1, some 0, some 2],
      ![some 0, none, some 1, some 1, some 2, some 2, some 2],
      ![some 0, some 1, none, some 2, some 2, some 1, some 0],
      ![some 0, some 1, some 2, none, some 1, some 2, some 0],
      ![some 0, some 1, some 1, some 2, none, some 2, some 2],
      ![some 0, some 1, some 2, some 1, some 2, none, none],
      ![some 0, some 1, some 1, some 2, some 0, none, none]]]

/-- 24 colourings of seven bases: the selected slot in each base. -/
abbrev Palette := Fin 24 → Fin 7 → Fin 3

/-- The 24 colourings of the complete seven that also hit the four transverse triples (`seven_plus_three.py`). -/
def fullPal : Palette :=
  ![![0, 1, 2, 2, 0, 2, 0], ![0, 2, 1, 1, 0, 2, 0], ![0, 2, 1, 1, 1, 0, 2], ![0, 2, 2, 2, 0, 1, 0], ![0, 2, 2, 2, 0, 1, 2], ![1, 0, 1, 0, 1, 1, 1],
    ![1, 0, 1, 1, 1, 2, 1], ![1, 0, 2, 0, 2, 1, 0], ![1, 0, 2, 1, 2, 2, 0], ![1, 0, 2, 2, 1, 1, 2], ![1, 1, 0, 0, 2, 2, 0], ![1, 1, 0, 0, 2, 2, 1],
    ![1, 2, 0, 0, 2, 1, 0], ![1, 2, 0, 1, 2, 2, 0], ![1, 2, 0, 2, 1, 1, 2], ![2, 0, 1, 0, 0, 1, 1], ![2, 0, 1, 1, 0, 2, 1], ![2, 0, 1, 1, 1, 0, 1],
    ![2, 0, 1, 1, 1, 0, 2], ![2, 0, 2, 2, 0, 1, 2], ![2, 1, 0, 0, 2, 0, 1], ![2, 1, 0, 2, 0, 2, 1], ![2, 2, 0, 1, 2, 0, 2], ![2, 2, 0, 2, 0, 1, 2]]

/-- The 24 colourings chosen for each of the two patterns with one missing contact (`seven_one_missing.py`, of 124 and 99). -/
def missingPal : Fin 2 → Palette :=
  ![![![2, 0, 0, 1, 0, 1, 2], ![1, 0, 1, 2, 2, 0, 1], ![0, 2, 2, 0, 0, 2, 0], ![2, 1, 0, 0, 2, 1, 2], ![2, 0, 1, 1, 1, 1, 1], ![2, 2, 0, 2, 2, 0, 2],
      ![0, 2, 2, 1, 0, 2, 0], ![0, 1, 2, 0, 0, 1, 0], ![1, 1, 0, 2, 2, 0, 2], ![1, 0, 1, 1, 1, 0, 1], ![2, 2, 0, 1, 0, 2, 2], ![2, 1, 0, 0, 1, 1, 2],
      ![2, 0, 0, 1, 1, 1, 2], ![2, 0, 2, 1, 0, 2, 1], ![1, 0, 1, 2, 1, 0, 1], ![0, 1, 2, 0, 0, 2, 0], ![1, 2, 1, 2, 2, 0, 2], ![2, 0, 1, 0, 1, 1, 2],
      ![1, 0, 1, 2, 1, 0, 0], ![0, 1, 2, 0, 2, 1, 2], ![2, 1, 0, 2, 2, 0, 2], ![1, 0, 1, 1, 1, 1, 1], ![1, 2, 0, 2, 2, 0, 2], ![2, 2, 0, 2, 0, 2, 2]]
    ,![![0, 1, 2, 0, 0, 1, 0], ![1, 0, 1, 1, 1, 0, 0], ![2, 2, 0, 2, 0, 2, 2], ![0, 1, 2, 0, 2, 1, 1], ![2, 2, 1, 2, 2, 0, 2], ![1, 0, 0, 1, 1, 2, 0],
      ![0, 1, 2, 0, 0, 2, 1], ![2, 2, 1, 2, 0, 0, 2], ![2, 0, 0, 1, 1, 2, 2], ![1, 0, 0, 1, 1, 1, 0], ![1, 0, 1, 2, 1, 0, 0], ![1, 0, 1, 2, 2, 0, 1],
      ![2, 2, 0, 2, 2, 0, 2], ![2, 2, 0, 1, 0, 2, 2], ![2, 1, 2, 0, 2, 1, 1], ![0, 1, 2, 0, 0, 1, 1], ![2, 1, 2, 0, 2, 0, 1], ![1, 0, 1, 1, 1, 1, 0],
      ![1, 0, 1, 1, 1, 0, 1], ![0, 2, 2, 1, 0, 2, 2], ![2, 0, 0, 1, 1, 1, 2], ![1, 0, 0, 1, 1, 2, 2], ![0, 2, 2, 0, 0, 2, 0], ![2, 1, 0, 2, 2, 0, 2]]]

/-- The selected labels `(i, a)` of a colouring. -/
def chosen (s : Fin 7 → Fin 3) : Set (Fin 7 × Fin 3) := {k | k.2 = s k.1}

/-- The unit vectors `u` are seven bases with the right angles of the table `T`. -/
structure Drawn (u : Fin 7 × Fin 3 → E) (T : Table 7) : Prop where
  unit : ∀ k, ‖u k‖ = 1
  lines : ∀ k l, k ≠ l → ∀ r : ℝ, u l ≠ r • u k
  exact : Exactly u (fun i a => (i, a)) T

/-! ### 3. The computer results that are hypotheses -/

/-- **056bp26, sections 2 to 6** (`seven_plus_five.cpp`): the inequality of section 1 with `A = 0.711` for the complete seven.  (All placements of the table are images of one under orthogonal maps.) -/
def SphereSeven : Prop := ∀ u, Drawn u full → Certified u (fun c => chosen (fullPal c)) 0.711

/-- **056bp27** (`seven_one_missing.cpp`): the same for the two patterns with one missing contact. -/
def SphereMissing : Prop := ∀ m u, Drawn u (missing m) → Certified u (fun c => chosen (missingPal m c)) 0.711

/-- No right angles between the seven bases form a triangle across three disjoint ones. -/
def NoTransverse {V : Type} (x : V → E) (e : Fin 7 → Fin 3 → V) : Prop :=
  ∀ i j k a b c, (∀ a b, e i a ≠ e j b) → (∀ a c, e i a ≠ e k c) → (∀ b c, e j b ≠ e k c) →
    ¬(⟪x (e i a), x (e j b)⟫_ℝ = 0 ∧ ⟪x (e i a), x (e k c)⟫_ℝ = 0 ∧ ⟪x (e j b), x (e k c)⟫_ℝ = 0)

/-- The bases `i` and `j` have a common ray. -/
def Share {V : Type} {n : ℕ} (e : Fin n → Fin 3 → V) (i j : Fin n) : Prop := ∃ a b, e i a = e j b

/-- **A marked pair** (056bp27): a common ray, or no common ray and no contact. -/
def Marked {V : Type} {n : ℕ} (x : V → E) (e : Fin n → Fin 3 → V) (i j : Fin n) : Prop := Share e i j ∨ ∀ a b, ⟪x (e i a), x (e j b)⟫_ℝ ≠ 0

/-- The marked pairs. -/
noncomputable def marks {V : Type} {n : ℕ} (x : V → E) (e : Fin n → Fin 3 → V) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2 ∧ Marked x e p.1 p.2

/-- **057f and 057h**: seven disjoint bases with exactly one missing contact and no transverse triangle have one of the two tables, up to order. -/
def TwoTables : Prop := ∀ (V : Type) (x : V → E) (e : Fin 7 → Fin 3 → V), RealRays x → (∀ i a b, a ≠ b → ⟪x (e i a), x (e i b)⟫_ℝ = 0) → (∀ i j a b, e i a = e j b → i = j ∧ a = b) → NoTransverse x e →
  (marks x e).card = 1 → ∃ (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Equiv.Perm (Fin 3)) (m : Fin 2), Exactly x (fun i a => e (σ i) (τ i a)) (missing m)

/-- The base `e i` as a set. -/
noncomputable def setOf {V : Type} {n : ℕ} (e : Fin n → Fin 3 → V) (i : Fin n) : Finset V := Finset.univ.image (e i)

/-- **Seven different bases of an uncolourable list of `m` bases**, without a transverse triangle. -/
structure SevenOf {V : Type} (m : ℕ) (x : V → E) (T : Finset (Finset V)) (e : Fin 7 → Fin 3 → V) : Prop where
  rays : RealRays x
  bases : ∀ B ∈ T, (orthGraph x).IsNClique 3 B
  uncol : GraphUncolourable (orthGraph x) T
  card : T.card ≤ m
  inj : ∀ i, Function.Injective (e i)
  mem : ∀ i, setOf e i ∈ T
  different : Function.Injective (setOf e)
  flat : NoTransverse x e

/-- **057n** without its bound of 34 rays: in an uncolourable list of at most twelve bases, seven without a transverse triangle do not have all pairs unmarked, nor one marked pair that shares a ray. -/
def SharingCase : Prop := ∀ (V : Type) (x : V → E) (T : Finset (Finset V)) (e : Fin 7 → Fin 3 → V), SevenOf 12 x T e → (marks x e).card ≤ 1 → ∃ i j, i ≠ j ∧ ¬Share e i j ∧ Marked x e i j

/-- **The finite search of 056bp25** (`seven_plus_four.cpp`), after the reduction of section 1: if one of the four further bases has at most 60 available places in the 24 colourings together, then for some
colouring there is a formal choice. -/
def LowSearch : Prop := ∀ (V : Type) (x : V → E) (e : Fin 7 → Fin 3 → V), RealRays x → Exactly x e full → ∀ F : Fin 4 → Finset V, (∀ i, (orthGraph x).IsNClique 3 (F i)) →
  (∃ i, ∑ c, ((F i).filter fun a => Available (orthGraph x) {v | ∃ j, v = e j (fullPal c j)} a).card ≤ 60) → ∃ c y, Choice (orthGraph x) F {v | ∃ j, v = e j (fullPal c j)} y

/-- **The searches and geometric tests of 056bp28** (`seven_prescribed.py`), after the reduction of section 2: for no ray `v` and no further bases `F`, `G` do the colourings without an available place in `F`, or
in `G`, or with the single places `j` in `F` and `k` in `G`, at a right angle, exhaust all colourings that avoid the right angles of `v`.  (`v` itself is added to the selection.) -/
def NoCover : Prop := ∀ (V : Type) (x : V → E) (e : Fin 7 → Fin 3 → V), RealRays x → Exactly x e full → ∀ (v : V) (F G : Finset V), (orthGraph x).IsNClique 3 F → (orthGraph x).IsNClique 3 G →
  ∀ j k, (Disjoint F G → j ∈ F → k ∈ G → (orthGraph x).Adj j k) → ¬∀ c, let S := insert v {w | ∃ i, w = e i (fullPal c i)}
    Available (orthGraph x) {w | ∃ i, w = e i (fullPal c i)} v →
      (∀ a ∈ F, ¬Available (orthGraph x) S a) ∨ (∀ a ∈ G, ¬Available (orthGraph x) S a) ∨ Disjoint F G ∧ Forced (orthGraph x) S F j ∧ Forced (orthGraph x) S G k

/-! ### 4. The statements for a complete seven -/

/-- **`k` more bases** after a complete seven and its four transverse triples (056bp25: 4, 056bp26: 5). -/
def MoreBases (k : ℕ) : Prop := ∀ (V : Type) (x : V → E) (e : Fin 7 → Fin 3 → V), RealRays x → SevenContacts x e → ∀ N : Finset (Finset V), N.card ≤ k → (∀ B ∈ N, (orthGraph x).IsNClique 3 B) →
  ∃ S, Colours x e N S

/-- No system without a colouring with at most `m` orthogonal triples in all contains a complete seven (15 and 16). -/
def GeometricBound (m : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → (EndPrices.bases (orthGraph x)).card ≤ m → ¬∃ e, SevenContacts x e

/-- No uncolourable list of at most `m` bases contains a complete seven, whatever other orthogonal triples there are (11 and 12). -/
def ListedBound (m : ℕ) : Prop := ∀ (V : Type) (x : V → E) (T : Finset (Finset V)), RealRays x → (∀ B ∈ T, (orthGraph x).IsNClique 3 B) → T.card ≤ m → GraphUncolourable (orthGraph x) T →
  ¬∃ e, SevenContacts x e ∧ ∀ i, setOf e i ∈ T

/-- **056bp27**: at least two marked pairs among seven of at most twelve bases, for any number of rays. -/
def TwoMarks : Prop := ∀ (V : Type) (x : V → E) (T : Finset (Finset V)) (e : Fin 7 → Fin 3 → V), SevenOf 12 x T e → 2 ≤ (marks x e).card

/-- **056bp28**: two more bases, and any ray `v` at one. -/
def TwoWithPole : Prop := ∀ (V : Type) (x : V → E) (e : Fin 7 → Fin 3 → V), RealRays x → SevenContacts x e → ∀ (v : V) (N : Finset (Finset V)), N.card ≤ 2 → (∀ B ∈ N, (orthGraph x).IsNClique 3 B) →
  ∃ S, Colours x e N S ∧ v ∈ S

/-- **056bp28, nine listed bases**: a list of at most nine bases with a complete seven does not forbid any ray at one. -/
def NineListed : Prop := ∀ (V : Type) (x : V → E) (T : Finset (Finset V)) (e : Fin 7 → Fin 3 → V), RealRays x → (∀ B ∈ T, (orthGraph x).IsNClique 3 B) → T.card ≤ 9 → SevenContacts x e → (∀ i, setOf e i ∈ T) →
  ∀ v, ∃ S : Set V, v ∈ S ∧ Independent (orthGraph x) S ∧ ∀ B ∈ T, ∃ w ∈ B, w ∈ S

/-- **056bp28, thirteen bases**: with at most 13 orthogonal triples in all, a complete seven among them, each ray in a base takes both values. -/
def BothValues : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (e : Fin 7 → Fin 3 → V), RealRays x → SevenContacts x e → (EndPrices.bases (orthGraph x)).card ≤ 13 →
  ∀ B ∈ EndPrices.bases (orthGraph x), ∀ v ∈ B, ∀ value : Prop, ∃ S : Set V, (v ∈ S ↔ value) ∧ Independent (orthGraph x) S ∧ ∀ B ∈ EndPrices.bases (orthGraph x), ∃ w ∈ B, w ∈ S

/-! ### 5. Eight and nine bases (056bp29) -/

/-- `n` different bases; common rays and transverse triangles are allowed. -/
structure Bases {V : Type} {n : ℕ} (x : V → E) (e : Fin n → Fin 3 → V) : Prop where
  rays : RealRays x
  inj : ∀ i, Function.Injective (e i)
  base : ∀ i a b, a ≠ b → ⟪x (e i a), x (e i b)⟫_ℝ = 0
  different : Function.Injective (setOf e)

/-- The pairs of disjoint bases in contact: `J` is their number. -/
noncomputable def touching {V : Type} {n : ℕ} (x : V → E) (e : Fin n → Fin 3 → V) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2 ∧ ¬Marked x e p.1 p.2

/-- **Witnessed**: the right angle `s(v, w)` occurs between the disjoint bases `i < j`. -/
def Witness {V : Type} {n : ℕ} (x : V → E) (e : Fin n → Fin 3 → V) (s : Sym2 V) (p : Fin n × Fin n) : Prop :=
  p.1 < p.2 ∧ ¬Share e p.1 p.2 ∧ ∃ a b, s = s(e p.1 a, e p.2 b) ∧ ⟪x (e p.1 a), x (e p.2 b)⟫_ℝ = 0

/-- The different right angles between disjoint bases: `E` is their number. -/
noncomputable def contacts {V : Type} {n : ℕ} (x : V → E) (e : Fin n → Fin 3 → V) : Finset (Sym2 V) :=
  (Finset.univ.image fun q : (Fin n × Fin 3) × (Fin n × Fin 3) => s(e q.1.1 q.1.2, e q.2.1 q.2.2)).filter fun s => ∃ p, Witness x e s p

/-- The two patterns with 26 contacts, `A = pattern 0` and `B = pattern 1`. -/
def pattern : Fin 2 → Table 8 :=
  ![![![none, some 0, some 0, some 0, some 1, some 2, some 1, some 2],
      ![some 0, none, some 0, some 1, some 0, some 0, some 1, some 2],
      ![some 0, some 0, none, some 1, some 1, some 2, some 1, some 2],
      ![some 0, some 1, some 2, none, some 2, some 2, some 0, some 2],
      ![some 0, some 1, some 0, some 0, none, none, some 1, some 1],
      ![some 0, some 1, some 2, some 1, none, none, some 1, some 2],
      ![some 0, some 1, some 1, some 2, some 2, some 0, none, none],
      ![some 0, some 1, some 2, some 1, some 2, some 2, none, none]],
    ![![none, some 0, some 0, some 1, some 0, some 0, some 2, some 2],
      ![some 0, none, some 1, some 2, some 0, some 1, some 2, some 2],
      ![some 0, some 1, none, some 2, some 1, some 1, some 0, some 0],
      ![some 0, some 0, some 1, none, some 2, some 1, some 0, some 2],
      ![some 0, some 0, some 1, some 0, none, none, some 1, some 2],
      ![some 0, some 1, some 1, some 2, none, none, some 0, some 0],
      ![some 0, some 1, some 1, some 1, some 2, some 2, none, none],
      ![some 0, some 0, some 1, some 1, some 0, some 2, none, none]]]

/-- **056bp23, section 4** (last line): a further base, disjoint from a complete seven or not, is in contact with at most four of the seven. -/
def EighthFour : Prop := ∀ (V : Type) (x : V → E) (e : Fin 8 → Fin 3 → V), Bases x e → ∀ k, (∀ i j, i ≠ k → j ≠ k → i ≠ j → ¬Marked x e i j) →
  (Finset.univ.filter fun i => i ≠ k ∧ ¬Marked x e i k).card ≤ 4

/-- **The search of 056bp29 on eight bases** (`eight_replacements.cpp`, the last 32 candidates): two missing pairs without a common base, all other pairs in contact.  If all bases are disjoint, one of the two
patterns, up to order; if not, at most 24 different contacts. -/
def EightSearch : Prop := ∀ (V : Type) (x : V → E) (e : Fin 8 → Fin 3 → V), Bases x e → (∃ i j k l, i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ marks x e = {(i, j), (k, l)}) →
  (contacts x e).card ≤ 24 ∨ ∃ (m : Fin 2) (σ : Equiv.Perm (Fin 8)) (τ : Fin 8 → Equiv.Perm (Fin 3)), Exactly x (fun i a => e (σ i) (τ i a)) (pattern m)

/-- **The search of 056bp29 on nine bases** (no triangle among the replacements of one source): three missing pairs, no two with a common base, and all other pairs in contact is impossible. -/
def NoTriangle : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Bases x e → (marks x e).card = 3 → ¬∀ p ∈ marks x e, ∀ q ∈ marks x e, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- **056bp29, part 1**: eight bases have `J ≤ 26`; if `E = 26` they are disjoint and have one of the two patterns. -/
def EightBases : Prop := ∀ (V : Type) (x : V → E) (e : Fin 8 → Fin 3 → V), Bases x e → (contacts x e).card ≤ (touching x e).card ∧ (touching x e).card ≤ 26 ∧
  ((contacts x e).card = 26 → (∀ i j, i ≠ j → ¬Share e i j) ∧ ∃ (m : Fin 2) (σ : Equiv.Perm (Fin 8)) (τ : Fin 8 → Equiv.Perm (Fin 3)), Exactly x (fun i a => e (σ i) (τ i a)) (pattern m))

/-- **056bp29, part 2**: nine bases have `J ≤ 32`; if `E = 32` the missing pairs are four without a common base, and every contact has one witness. -/
def NineBases : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Bases x e → (contacts x e).card ≤ (touching x e).card ∧ (touching x e).card ≤ 32 ∧
  ((contacts x e).card = 32 → (marks x e).card = 4 ∧ (∀ p ∈ marks x e, ∀ q ∈ marks x e, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    ∀ s p q, Witness x e s p → Witness x e s q → p = q)

/-- The metric of each pattern: the squared lengths of the three axes, up to a common factor. -/
def metric : Fin 2 → Fin 3 → ℤ := ![![1, 2, 2], ![2, 2, 1]]

/-- The 24 rays of each pattern in integer coordinates along the axes; the ray `3 i + a` is the slot `a` of the base `i`. -/
def coord : Fin 2 → Fin 24 → Fin 3 → ℤ :=
  ![![![0, 1, 1], ![1, -1, 1], ![4, 1, -1], ![0, 1, -1], ![4, 1, 1], ![1, -1, -1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![2, 1, -1], ![2, -3, -1], ![1, 0, 1], ![2, 0, -1], ![1, 1, 1], ![2, -3, 2], ![2, -1, 3], ![2, -1, -1], ![1, 1, 0], ![4, 3, 1], ![1, 0, -2], ![4, -3, 1], ![1, 1, 3], ![2, 2, -1], ![2, -1, 0]],
    ![![0, 1, 1], ![1, -1, 2], ![3, 1, -2], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, -2], ![1, 0, 1], ![1, -3, -2], ![1, 1, 0], ![1, -1, 4], ![1, -1, -1], ![0, 1, -2], ![1, -2, -2], ![3, 1, 1], ![2, -1, 2], ![1, 0, -2], ![1, 3, 1], ![1, 1, 4], ![1, -1, 0], ![1, 1, -1], ![1, -3, 0], ![3, 1, 4], ![3, 1, -5]]]

/-- **The coordinates of a pattern**: orthogonal axes with the squared lengths `C g₀, C g₁, C g₂`, and every ray on the line of its integer coordinates.  So the pattern is rigid. -/
structure Placed {V : Type} (m : Fin 2) (x : V → E) (e : Fin 8 → Fin 3 → V) (X : Fin 3 → E) (C : ℝ) : Prop where
  pos : 0 < C
  axes : ∀ i j, ⟪X i, X j⟫_ℝ = if i = j then C * metric m i else 0
  ray : ∀ i a, ∃ r : ℝ, r ≠ 0 ∧ x (e i a) = r • ∑ k, (coord m ⟨3 * i.val + a.val, by omega⟩ k : ℝ) • X k

/-- **056bp29, section 5**: a further base `B` has at most five right angles between its new rays and the 24 old ones. -/
def AtMostFive : Prop := ∀ (V : Type) (x : V → E) (e : Fin 8 → Fin 3 → V) (m : Fin 2), RealRays x → Exactly x e (pattern m) → ∀ B, (orthGraph x).IsNClique 3 B →
  ((B ×ˢ (Finset.univ : Finset (Fin 8 × Fin 3))).filter fun p => (∀ i a, p.1 ≠ e i a) ∧ ⟪x p.1, x (e p.2.1 p.2.2)⟫_ℝ = 0).card ≤ 5

end StrongLinks
