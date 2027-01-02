import FlatThirteen.Statement
import PendantPairs.Main

/-!
# No full base at thirteen bases in the flat case on 29 rays (math-model 094i): statements

From earlier libraries: `Flat x`: 29 rays without a labelling, exactly thirteen bases, every ray in one or two of them; `bg G`: the graph of the bases, joined if they share a ray; a base is full if its three rays are in two
bases, i.e. its degree is 3; `prof Γ F`: the sorted list of (degree - 1) of the neighbours of `F`; `IsMax Γ F`: `F` is full and no full base has a higher profile; `numLoose`: the number of isolated bases; `kk G v`: the `k` of the
text (`FlatThirteen.k_eq`); `FlatThirteen.ks x F`: its sum over `F`; `Rest2`, `rest2`, `Shape2`: what is left when two pendant neighbours of each full base are deleted, and its shape.
-/

open Classical Finset TriangleRules
open TwoThreefold (bases mul Together)
open OneCut (RayCritical)
open LooseFull
open PendantPairs (Pair Rest2 rest2 Shape2)
open PathsAndCycle (IsPathPart)

namespace NoFullBases

/-- `k₀`: the sum of `r(y) - 1` over the mates of `v`. -/
noncomputable def k0 {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := ∑ y with G.Adj v y ∧ Together G v y, (mul G y - 1)

/-- **The root of the search** with profile `p`: a full base of highest profile, then of the greatest sum of `k`; with the tests used. -/
structure Root {V : Type} [Fintype V] (x : V → E) (F : Bas (orthGraph x)) (p : List ℕ) : Prop where
  crit : RayCritical x
  flat : Flat x
  highest : IsMax (bg (orthGraph x)) F
  profile : prof (bg (orthGraph x)) F = p
  /-- among the full bases of the same profile no greater sum of `k` -/
  ties : ∀ F' : Bas (orthGraph x), (bg (orthGraph x)).degree F' = 3 → prof (bg (orthGraph x)) F' = p → FlatThirteen.ks x F'.1 ≤ FlatThirteen.ks x F.1
  /-- 094 -/
  loose : numLoose (bg (orthGraph x)) ≤ 2
  /-- an ordinary ray with four private mates has two extra neighbours -/
  extras : ∀ v, mul (orthGraph x) v = 2 → TwoHighStars.sharedMates (orthGraph x) v = 0 → 2 ≤ CommonMate.extraDeg (orthGraph x) v

/-- **A run of section 2**: nothing is left.  (That words, records and completions cover all such families is part of the hypothesis.) -/
def Run (p : List ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (F : Bas (orthGraph x)), ¬Root x F p

/-- The two runs. -/
structure Runs : Prop where
  r000 : Run [0,0,0]
  r001 : Run [0,0,1]

/-- **The fifteen diagrams** of section 3: the orders of the three paths, the length of the cycle (0: none), and the line in the list. -/
def rows : List ((ℕ × ℕ × ℕ) × ℕ × ℕ) :=
  [((1,1,11),0,307), ((1,3,9),0,309), ((1,5,7),0,313), ((3,3,7),0,315), ((3,5,5),0,325), ((1,1,6),5,87), ((1,2,5),5,88), ((1,3,4),5,89), ((2,3,3),5,91), ((1,1,5),6,149), ((1,3,3),6,151), ((1,1,4),7,221), ((1,2,3),7,222),
    ((1,1,3),8,302), ((1,1,2),9,305)]

/-- **What remains**: nothing is deleted (there is no full base), the graph of the bases has the shape of 094e, and its orders are in the table. -/
def Fifteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∃ g g', Pair (bg (orthGraph x)) g g' ∧ (∀ t, t ∈ Rest2 (bg (orthGraph x)) g g') ∧ Shape2 (bg (orthGraph x)) g g' ∧ ∃ s ∈ rows,
  (univ.filter fun c : (rest2 (bg (orthGraph x)) g g').ConnectedComponent => IsPathPart c).val.map (fun c : (rest2 (bg (orthGraph x)) g g').ConnectedComponent => Fintype.card c) = {s.1.1, s.1.2.1, s.1.2.2} ∧
  ∑ c ∈ univ.filter (fun c : (rest2 (bg (orthGraph x)) g g').ConnectedComponent => ¬IsPathPart c), Fintype.card c = s.2.1

end NoFullBases
