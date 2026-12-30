import EndpointCaps.Lines
import NoFourTies.Statement

/-!
# At most 36 extra right angles with 11 bases on 29 rays: definitions and statements

Only definitions and statements (as `Prop`s).  Source: math-model 031c and 031f
(`flat-continuation/031c-bases-and-ends.md`, `031f-at-most-36.md`, program `upper.cpp`), by another model.

`G` is a graph (joined = at a right angle), its *bases* are its triangles.  From other libraries:
`IsKS x` (rays in 3-space: nonzero vectors on different lines, without a colouring), `orthGraph x` (all right
angles between the rays); `bases G`; `EndPrices.Flat G`: every ray lies in one base or in two; `IsShared G v`: in
two ("centre" in the text; a ray that is not shared is *private*); `Partner G v u`: an *extra* right angle, in no
base; `numExtra G` (`E`): their number; `mates G v`: the other rays of the bases through `v`; and for a ray `v`
`zz` (`z`): shared mates, `mm` (`m`): extra neighbours, `qq` (`q`): shared extra neighbours, `kk = z + m + q` (`k`);
`dd G t` (`d`): shared rays of the base `t`; `EndpointCaps.lines`: the seven lines of `flat11.txt`, counted from 0;
`FlatFits.triples 29 L`: the listed triples as sets; `NoFourTies.Colourable G`, `NoFourTies.StrictCycle G`
(math-model 026f: around some ray the arrows of the strict order close up).
-/

namespace AtMost36

open Classical TriangleRules
open EndPrices
open ThreeLoose (numExtra)

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-! ### The rules of 031c -/

/-- `s(x, A) = m + z - d + [x is a centre]`: the number of side rays of Rule B at the ray `x` of the base `A`.
(The subtraction never cuts off: `side_exact`.) -/
noncomputable def side (t : Finset V) (v : V) : ℕ := mm G v + zz G v + (if IsShared G v then 1 else 0) - dd G t

/-- **The table of Rule B**: how many bases must be untouched by the base `t`. -/
noncomputable def need (t : Finset V) : ℕ :=
  if ∃ v ∈ t, side G t v = 0 then 4
  else if 2 ≤ ({v ∈ t | side G t v ≤ 1} : Finset V).card then 3
  else if ∃ v ∈ t, side G t v ≤ 1 then 2 else 0

/-- **The conditions of 031 and 031c on a graph with 11 bases.** -/
structure Rules : Prop where
  /-- No ring of four right angles. -/
  square : NoSquare G
  centre : ∀ v, IsShared G v → kk G v ≤ 4
  private_ : ∀ v, ¬IsShared G v → kk G v ≤ 5
  pair : ∀ v u, Partner G v u → kk G v + kk G u ≤ 7
  /-- **Rule V at equality**: if `v` attains its bound, then for every other centre `c`: `v` is joined to `c`, or
  `v` is joined to a mate of `c`, or `c` is joined to a mate of `v`. -/
  ruleV : ∀ v c, IsShared G c → v ≠ c → kk G v = (if IsShared G v then 4 else 5) →
    G.Adj v c ∨ (∃ y ∈ mates G c, G.Adj v y) ∨ ∃ y ∈ mates G v, G.Adj c y
  /-- **Rule B as a degree inequality**: `u(A) = 10 + d - ∑ k` is at least the number in the table. -/
  ruleB : ∀ t ∈ bases G, ∑ v ∈ t, kk G v + need G t ≤ 10 + dd G t

/-! ### End counts

A *PP pair* is an extra pair of two private rays; a private ray has `m - q` *PP ends*. -/

/-- The number of PP ends at rays with the property `P`. -/
noncomputable def ppEnds (P : V → Prop) : ℕ := ∑ v with ¬IsShared G v ∧ P v, (mm G v - qq G v)

/-- Ordered pairs of bases of the list `C` that have a PP pair between them. -/
noncomputable def linked (C : Finset (Finset V)) : ℕ :=
  ({p ∈ C ×ˢ C | ∃ v ∈ p.1, ∃ u ∈ p.2, Partner G v u ∧ ¬IsShared G v ∧ ¬IsShared G u} :
    Finset (Finset V × Finset V)).card

/-- **The necessary conditions with which the program prunes degree lists.**  `2 R = ppEnds G (fun _ => True)`. -/
structure EndCounts : Prop where
  /-- `T = 2 E - ∑ m` over the centres. -/
  total : ∑ v with ¬IsShared G v, mm G v + ∑ v with IsShared G v, mm G v = 2 * numExtra G
  /-- Condition 1: at most `R` ends at rays with `k ≥ 4`. -/
  half : 2 * ppEnds G (fun v => 4 ≤ kk G v) ≤ ppEnds G fun _ => True
  /-- Condition 2: at most as many ends at rays with `k = 5` as at rays with `k ≤ 2`. -/
  five : ppEnds G (fun v => kk G v = 5) ≤ ppEnds G fun v => kk G v ≤ 2
  /-- Condition 3, `R + LL - WW` ends in loose bases, `2 LL` and `2 WW` at most the numbers of linked pairs. -/
  loose_ge : ppEnds G (fun _ => True) ≤ 2 * ppEnds G (fun v => zz G v = 0) + linked G {t ∈ bases G | dd G t ≠ 0}
  loose_le : 2 * ppEnds G (fun v => zz G v = 0) ≤ ppEnds G (fun _ => True) + linked G {t ∈ bases G | dd G t = 0}
  /-- The preliminary test: the prices `2 k - 7` of the PP ends add up to at most 0. -/
  price : ∑ v with ¬IsShared G v, ((mm G v : ℤ) - qq G v) * (2 * kk G v - 7) ≤ 0
  /-- A private ray has its PP partners in different bases. -/
  groups : ∀ v, ¬IsShared G v → mm G v - qq G v ≤
    ({t ∈ bases G | ∃ u ∈ t, Partner G v u ∧ ¬IsShared G u} : Finset (Finset V)).card

end

/-! ### The finite statement -/

/-- **What one run of the program checks** (`upper (i+1) E`): a graph on `0, …, 28` whose triangles are exactly the
bases of line `i`, with exactly `E` extra pairs, and with all conditions above, has a colouring or a strict cycle.
No space, no reals.  In this library it is only ever a hypothesis. -/
def FiniteCheck (i E : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin 29), bases G = FlatFits.triples 29 (EndpointCaps.lines.getD i []) → numExtra G = E →
    Rules G → EndCounts G → NoFourTies.Colourable G ∨ NoFourTies.StrictCycle G

/-- **The runs of 031c at 38**: lines 1 to 6.  (Its five runs at 39 are not needed: `runs39`.) -/
def Runs38 : Prop := ∀ i < 6, FiniteCheck i 38

/-- **The runs of 031f, at 37**: lines 1 to 6. -/
def Runs37 : Prop := ∀ i < 6, FiniteCheck i 37

/-- **All searches together, with one program**: lines 1 to 6 at 38, lines 1 to 7 at 37.  Line 7 at 37
(`upper 7 37`) is not in the text, which uses 026g there. -/
def FiniteSearch : Prop := ∀ i E, (E = 38 ∧ i < 6) ∨ (E = 37 ∧ i < 7) → FiniteCheck i E

/-! ### Statements -/

/-- **The seven lines are all**: 29 rays, every ray in one or two of 11 bases, no ring of four. -/
def ClassificationTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), NoSquare G → EndPrices.Flat G → Fintype.card V = 29 →
    (bases G).card = 11 → ∃ i < 7, FlatFits.IsCopyOf (bases G) 29 (EndpointCaps.lines.getD i [])

/-- The rules hold for all systems, all right angles counted. -/
def RulesTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → EndPrices.Flat (orthGraph x) →
    (bases (orthGraph x)).card = 11 → Rules (orthGraph x)

/-- The end counts follow from the rules. -/
def EndCountsTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), EndPrices.Flat G → Rules G → EndCounts G

/-- **At most `N` extra right angles**, so at most `N + 33` right angles, for rays without a colouring: 29 rays,
11 bases, every ray in one or two of them, all right angles and all bases counted. -/
def AtMost (N : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V = 29 → (bases (orthGraph x)).card = 11 →
    EndPrices.Flat (orthGraph x) →
      numExtra (orthGraph x) ≤ N ∧ (orthGraph x).edgeFinset.card ≤ N + 33

end AtMost36
