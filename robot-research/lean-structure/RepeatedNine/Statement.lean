import NineContacts.Statement
import RepeatedNine.Graphs

/-!
# Nine bases with 31 linked pairs and a repeated contact: definitions and statements (math-model 056bp41)

Definitions and statements (as `Prop`s) only.  Theorems: `Sources.lean` (section 1, reductions), `Slots.lean` (section 1, changes 2 and 3; section 2, all right angles), `Field.lean` (section 3), `Closures.lean`
(section 4), `Exceptional.lean` (section 5), `Checks.lean`, `Bases*.lean` (calculations with the list), `Occur.lean` (nine bases on every graph), `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  The list of graphs: `Graphs.lean`.
From other libraries: `E` (Euclidean 3-space); `SevenAndThree.RealRays x` (nonzero vectors on different lines); `StrongLinks`: `Bases x e` (`n` different bases `e i` of real rays; common rays and further
orthogonal triples are allowed), `Share e i j` (a common ray), `Marked x e i j` (**missing pair**, an edge of `D`: a common ray, or disjoint without contact), `marks x e` (these pairs `i < j`),
`touching x e` (the other pairs; **their number is `J`**), `contacts x e` (the different right angles between disjoint bases; **their number is `E`**); `NineContacts.missingAt x e k` (the degree of `k` in `D`);
`ExtremeEights.old e` (all rays of the bases); `ExtremeEights.NineGraphs` (056bp38: the 78 graphs with `E = 31`).
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks NineContacts ExtremeEights Finset

namespace RepeatedNine

/-! ### 1. The situation -/

/-- **The assumptions of the text without `E < 31`**: nine different bases with `J = 31`, and `J ≤ 25` on any eight of them.  Nothing about colourings. -/
structure Nine {V : Type} (x : V → E) (e : Fin 9 → Fin 3 → V) : Prop where
  bases : Bases x e
  links : (touching x e).card = 31
  eight : ∀ k : Fin 9, (touching x fun i => e (k.succAbove i)).card ≤ 25

/-- **The simple reductions of section 1.**  `D` has five edges and degrees at most two; there are at least 22 rays, and at most 26 if a contact is repeated (then two bases share a ray). -/
def Reductions : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Nine x e →
  (marks x e).card = 5 ∧ (∀ k, missingAt x e k ≤ 2) ∧ 22 ≤ (old e).card ∧ (contacts x e).card ≤ 31 ∧ ((contacts x e).card < 31 → (∃ i j, i ≠ j ∧ Share e i j) ∧ (old e).card ≤ 26)

/-- The pairs `{0,1}`, `{2,3}`, `{4,5}` of partners. -/
def Partners (i j : Fin 9) : Prop := i.val / 2 = j.val / 2 ∧ i.val < 6

/-- **First source** (three independent edges): the base 8 has two missing pairs; without it the missing pairs are `{0,1}`, `{2,3}`, `{4,5}`. -/
structure ThreePairs {V : Type} (x : V → E) (e : Fin 9 → Fin 3 → V) : Prop where
  last : missingAt x e 8 = 2
  pairs : ∀ i j : Fin 9, i ≠ j → i ≠ 8 → j ≠ 8 → (Marked x e i j ↔ Partners i j)

/-- **Second source** (a path of three edges, or a path of two and another edge): the bases 0 to 5 are a complete six; `v = 6` misses one of them, `u = 7` misses two and is in contact with `v`; the ninth base 8
has two missing pairs. -/
structure FromSix {V : Type} (x : V → E) (e : Fin 9 → Fin 3 → V) : Prop where
  last : missingAt x e 8 = 2
  six : ∀ i j : Fin 9, i ≠ j → i.val < 6 → j.val < 6 → ¬Marked x e i j
  one : (univ.filter fun i : Fin 9 => i.val < 6 ∧ Marked x e i 6).card = 1
  two : (univ.filter fun i : Fin 9 => i.val < 6 ∧ Marked x e i 7).card = 2
  contact : ¬Marked x e 6 7

/-- **The two sources of section 1**: every such list has, after a change of the order, one of the two forms. -/
def TwoSources : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Nine x e → ∃ g : Fin 9 → Fin 9, Function.Injective g ∧ (ThreePairs x (fun i => e (g i)) ∨ FromSix x fun i => e (g i))

/-! ### 2. The list of graphs -/

/-- The number of the 745 graphs. -/
abbrev Graph := Fin 745

def rowOf (m : Graph) : ℕ × ℕ × ℕ × ℕ × ℕ := rows.getD m (0, 0, 0, 0, 0)
/-- The number of rays. -/
def size (m : Graph) : ℕ := (rowOf m).1
/-- The number `E` of different contacts. -/
def number (m : Graph) : ℕ := (rowOf m).2.1
/-- The rays `i` and `j` of the graph `m` are at a right angle. -/
def joined (m : Graph) (i j : ℕ) : Bool := (rowOf m).2.2.1.testBit (26 * i + j)
/-- The ray `a` of the base `i` in nine bases of the graph. -/
def nineAt (m : Graph) (i : Fin 9) (a : Fin 3) : ℕ := (rowOf m).2.2.2.1 / 32 ^ (3 * i.val + a.val) % 32
/-- Six rays of two linked bases. -/
def seedAt (m : Graph) (i : Fin 6) : ℕ := (rowOf m).2.2.2.2 / 32 ^ i.val % 32

/-- The rays `q i` have the right angles of the graph `m` and no others. -/
structure IsGraph {V : Type} (x : V → E) (m : Graph) (q : Fin (size m) → V) : Prop where
  inj : Function.Injective q
  angle : ∀ i j, ⟪x (q i), x (q j)⟫_ℝ = 0 ↔ joined m i j = true

/-- All right angles among the rays of the nine bases are those of one of the 745 graphs, and `E` is the number in the list. -/
def Listed {V : Type} (x : V → E) (e : Fin 9 → Fin 3 → V) : Prop := ∃ m q, IsGraph x m q ∧ old e = univ.image q ∧ (contacts x e).card = number m

/-- The four graphs with freedom. -/
def free : Finset Graph := {28, 75, 84, 133}
/-- The other graphs that do not close under common normals from two linked bases, without that of section 5. -/
def proper : Finset Graph := {86, 107, 130, 298, 553}
/-- The graph of section 5. -/
def exceptional : Graph := 555

/-- The number of right angles at a ray of the graph. -/
def degree (m : Graph) (i : Fin (size m)) : ℕ := (univ.filter fun j : Fin (size m) => joined m i j = true).card
/-- A **loose** ray: only two right angles, one of them with another ray with only two. -/
def Loose (m : Graph) (i : Fin (size m)) : Prop := degree m i = 2 ∧ ∃ j : Fin (size m), joined m i j = true ∧ degree m j = 2

/-! ### 3. Coordinates -/

section
variable {K : Type*} [Field K]

/-- The scalar product with the diagonal metric `G`. -/
def dot (G u v : Fin 3 → K) : K := G 0 * u 0 * v 0 + G 1 * u 1 * v 1 + G 2 * u 2 * v 2
/-- **`N(u, v)`**: the cross product of `G u` and `G v`. -/
def normal (G u v : Fin 3 → K) : Fin 3 → K := ![G 1 * u 1 * (G 2 * v 2) - G 2 * u 2 * (G 1 * v 1), G 2 * u 2 * (G 0 * v 0) - G 0 * u 0 * (G 2 * v 2), G 0 * u 0 * (G 1 * v 1) - G 1 * u 1 * (G 0 * v 0)]
end

/-- Orthogonal axes with squared lengths `C g₀, C g₁, C g₂`. -/
structure Frame (X : Fin 3 → E) (g : Fin 3 → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  gpos : ∀ i, 0 < g i
  axes : ∀ i j, ⟪X i, X j⟫_ℝ = if i = j then C * g i else 0

/-- `v` is on the line with the coordinates `c` along the axes `X`. -/
def On (X : Fin 3 → E) (v : E) (c : Fin 3 → ℝ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ v = r • ∑ k, c k • X k

/-- **The rays `y i` have the coordinates `c i` in the metric `G`, under the embedding `σ` of the field.** -/
def Placed {K : Type} [Field K] {W : Type} (σ : K →+* ℝ) (G : Fin 3 → K) (c : W → Fin 3 → K) (y : W → E) : Prop := ∃ X C, Frame X (fun i => σ (G i)) C ∧ ∀ i, On X (y i) fun k => σ (c i k)

/-- **Determined up to orthogonal maps and conjugation**: there are a number field (`ℚ` with one root) and coordinates in it, and every system of real rays with this graph has these coordinates under some
embedding of the field into the reals.  Here for the rays `i` in `P`. -/
def UpToConjugacy (m : Graph) (P : Set (Fin (size m))) : Prop := ∃ (f : Polynomial ℚ) (_ : Fact (Irreducible f)) (G : Fin 3 → AdjoinRoot f) (c : Fin (size m) → Fin 3 → AdjoinRoot f),
  ∀ (V : Type) (x : V → E) (q : Fin (size m) → V), RealRays x → IsGraph x m q → ∃ σ : AdjoinRoot f →+* ℝ, Placed σ G (fun i : P => c i) fun i => x (q i)

/-- **Closed under common normals**: the vertices reached from `S` by adding a vertex with two different neighbours that are already there. -/
inductive Closed {W : Type} (H : W → W → Prop) (S : Set W) : W → Prop
  | start {v : W} : v ∈ S → Closed H S v
  | step {v a b : W} : Closed H S a → Closed H S b → a ≠ b → H v a → H v b → Closed H S v

/-- The coordinates of the first six rays with the parameters `a`, `b`: the metric is `(a b (1 + a), a, 1)`. -/
def seedMetric {K : Type} [Field K] (a b : K) : Fin 3 → K := ![a * b * (1 + a), a, 1]
def seedRow {K : Type} [Field K] (a b : K) : Fin 6 → Fin 3 → K := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![1, 1, -a], ![-1, b, -(a * b)]]

/-! ### 4. The computer results that are hypotheses -/

/-- **The run with three replacements** (`nine_replacements.cpp 3d`, `contact_extension.cpp 8d`; `repeated_nine.py` for the graphs and the tests of section 3): the first source. -/
def MatchingSearch : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Nine x e → (contacts x e).card < 31 → ThreePairs x e → Listed x e

/-- **The run from the complete six** (`contact_extension.cpp 6d`, `7d`, `8d`; `repeated_nine.py`): the second source. -/
def PathSearch : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Nine x e → (contacts x e).card < 31 → FromSix x e → Listed x e

/-- **Each graph occurs** (`repeated_nine.py`). -/
def Realised : Prop := ∀ m : Graph, m ≠ exceptional → ∃ (V : Type) (x : V → E) (q : Fin (size m) → V), RealRays x ∧ IsGraph x m q

/-- **The factors of section 3** (`repeated_nine.py`), for the 735 graphs that close from the six rays `seedAt`, and the four with
freedom, that close up to the loose rays: the two parameters `s, t` of any real position are polynomials in one root of one irreducible
polynomial. -/
def Factors : Prop := ∀ m : Graph, m ∉ proper → m ≠ exceptional → ∃ f A B : Polynomial ℚ, Irreducible f ∧
  ∀ (V : Type) (x : V → E) (q : Fin (size m) → V), RealRays x → IsGraph x m q → ∀ X C (s t : ℝ), Frame X (seedMetric s t) C → (∀ (i : Fin 6) (v : Fin (size m)), v.val = seedAt m i → On X (x (q v)) (seedRow s t i)) →
    ∃ r : ℝ, Polynomial.aeval r f = 0 ∧ s = Polynomial.aeval r A ∧ t = Polynomial.aeval r B

/-- **Section 4, the five graphs with one or two further triangles** (`repeated_nine.py`). -/
def FurtherTriangles : Prop := ∀ m ∈ proper, UpToConjugacy m Set.univ

/-! ### 5. The statements -/

/-- **The theorem of the text, the list**: nine bases with `J = 31`, `E < 31` and `J ≤ 25` on any eight have one of the 745 graphs, with the number `E` of the list. -/
def Classified : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Nine x e → (contacts x e).card < 31 → Listed x e

/-- The values of `E`: 14 or 18 to 29; so **`E = 30` is impossible**. -/
def Gaps : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Nine x e → (contacts x e).card < 31 → (contacts x e).card = 14 ∨ 18 ≤ (contacts x e).card ∧ (contacts x e).card ≤ 29

/-- **Without `E < 31`**: one of the 78 graphs of 056bp38 or one of these 745, 823 in all. -/
def WithDisjoint : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Nine x e → ((contacts x e).card = 31 ∧ ∃ m q, ExtremeEights.IsGraph x m q ∧ old e = univ.image q) ∨ Listed x e

/-- **Every graph of the list comes from such nine bases.** -/
def AllOccur : Prop := ∀ m : Graph, ∃ (V : Type) (x : V → E) (q : Fin (size m) → V) (e : Fin 9 → Fin 3 → V), IsGraph x m q ∧ Nine x e ∧ (contacts x e).card = number m ∧ old e = univ.image q

/-- **Every graph but four is rigid up to conjugation**, and the four others are without their loose rays. -/
def Rigid : Prop := (∀ m : Graph, m ∉ free → UpToConjugacy m Set.univ) ∧ ∀ m ∈ free, UpToConjugacy m {i | ¬Loose m i}

/-- **The four others are not**: there are 2, 2, 2 and 6 loose rays, in pairs `a, b` at a right angle and with the same third ray (the pole).  In every real position each of these pairs can be turned in the plane
orthogonal to the pole: there are positions `y t` for all but finitely many real `t`, equal to `x` on the other rays, and each value of the angle (cosine squared) between `a` and some fixed ray `w` is taken for finitely
many `t` only. -/
def Moves : Prop := ∀ m ∈ free, ∃ p : Fin (size m), ∀ a, Loose m a → ∃ b, Loose m b ∧ a ≠ b ∧ (∀ j : Fin (size m), joined m a j = true ↔ j = b ∨ j = p) ∧
  ∀ (V : Type) (x : V → E) (q : Fin (size m) → V), RealRays x → IsGraph x m q → ∃ (w : Fin (size m)) (y : ℝ → Fin (size m) → E), w ≠ a ∧ w ≠ b ∧ y 0 = (fun i => x (q i)) ∧
    (∀ t i, i ≠ a → i ≠ b → y t i = x (q i)) ∧ {t | ¬(RealRays (y t) ∧ IsGraph (y t) m id)}.Finite ∧
    ∀ c : ℝ, {t | ⟪y t w, y t a⟫_ℝ ^ 2 = c * (⟪y t w, y t w⟫_ℝ * ⟪y t a, y t a⟫_ℝ)}.Finite

end RepeatedNine
