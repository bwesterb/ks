import ExtremeEights.Statement

/-!
# The most contacting pairs among eight, nine and ten bases through 31 rays: definitions and statements (math-model 056bp40)

Definitions and statements (as `Prop`s) only.  Theorems: `Reduce.lean` (section 1), `Outside.lean` (the properties of the marked graphs, section 3), `Colour.lean` (the colour test), `Main.lean`; controls:
`Examples.lean`; axioms: `Ax.lean`.
From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles between the rays `x v`); `IsKS x`: nonzero vectors on different lines without a colouring; `SevenAndThree`: `RealRays x` (nonzero,
on different lines), `NoSquare G` (two vertices have at most one common neighbour), `Independent`; `StrongLinks`: `Bases x e` (different bases `e i`, common rays allowed), `marks x e` (the missing pairs: `i < j`
with a common ray, or disjoint without contact), `touching x e` (the other pairs: disjoint and in contact; **their number is `J`**), `contacts x e` (the different right angles between disjoint bases, their
number is `E`), `EighthFour`, `EightSearch` (earlier computer results); `ExtremeEights`: `old e` (the rays of the bases), `Colours G W S` (`S` has no right angle and a ray in each triangle inside `W`),
`Covered G Q O` (each vertex of `O` is in a triangle inside `Q ∪ O` and has at least three neighbours there), `Test` (the colour test with all supports known), `NoEight n` (056bp35: at most 25 contacts `E` on
eight bases of a system without a colouring on at most `n` rays).
**A base is any orthogonal triple of the rays**, listed or not.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace SharpContacts

/-! ### 1. The statement -/

/-- At most `J` pairs of disjoint bases in contact, among any `T` different bases of a system without a colouring on at most `n` rays. -/
def AtMost (n T J : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ n → ∀ e : Fin T → Fin 3 → V, Bases x e → (touching x e).card ≤ J

/-- Exactly `J` pairs occur, on `n` rays without a colouring. -/
def Attained (n T J : ℕ) : Prop := ∃ (x : Fin n → E) (e : Fin T → Fin 3 → Fin n), IsKS x ∧ Bases x e ∧ (touching x e).card = J

/-- **056bp40**: the exact maxima through 31 rays. -/
def SharpPairs : Prop := (AtMost 31 8 25 ∧ Attained 31 8 25) ∧ (AtMost 31 9 31 ∧ Attained 31 9 31) ∧ (AtMost 31 10 38 ∧ Attained 31 10 38)

/-- The missing pairs are a **matching**: no two have a common base. -/
def Matching {V : Type} {n : ℕ} (x : V → E) (e : Fin n → Fin 3 → V) : Prop := ∀ p ∈ marks x e, ∀ q ∈ marks x e, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-! ### 2. The 18 old graphs -/

/-- The graphs of section 2: seven from eight bases (22 or 23 rays), then eleven from nine bases (24 to 26 rays): the neighbours of the ray `i` as a binary number (`search/graphs.py`, with the programs of the
text). -/
def graphs : List (List ℕ) := [
  [655360, 2686976, 4229120, 4260864, 1085440, 90112, 1573248, 2359616, 4202688, 442368, 5505032, 6295556, 3147792, 4210976, 1057312, 262676, 2097194, 4719105, 2131584, 1179715, 545872, 333954, 142604],
  [671744, 401408, 6291584, 5242944, 1114240, 2129984, 4194344, 4194324, 1575424, 2361600, 4331520, 4196096, 230400, 4472834, 4726785, 2625568, 1314832, 5123, 2171394, 1097985, 590104, 295460, 27852],
  [2236416, 2359808, 409600, 565248, 1082368, 1065216, 38912, 94208, 1703968, 2686978, 1376272, 3149888, 264384, 2097289, 65700, 524376, 542336, 786693, 136198, 230152, 2100528, 1059331],
  [2654208, 1327104, 71680, 140288, 6291584, 5242944, 4259872, 4325392, 1704448, 2425088, 4726792, 4460548, 1083396, 2114568, 303106, 544769, 2097732, 1048968, 4213250, 4228353, 135458, 74257, 789744],
  [3145728, 331776, 4325408, 4227088, 4210696, 4202500, 5507072, 4199936, 689152, 2360448, 525184, 409664, 4259970, 606240, 534544, 2228488, 2109442, 35076, 2626, 1074432, 6815809, 1147393, 1052924],
  [3145728, 790528, 165888, 4325440, 4259872, 4202512, 4210696, 2703360, 4199936, 2106624, 99072, 5275652, 4718850, 393760, 327872, 527364, 17552, 270348, 1204226, 2134146, 6555649, 1573505, 1055096],
  [6299648, 4327424, 3149824, 70656, 525056, 270464, 2131456, 1835040, 656400, 294992, 65864, 28674, 1050636, 18465, 632832, 1196608, 4473864, 5275906, 4260512, 2113936, 168068, 4718661, 2555907],
  [4259840, 4227072, 8389632, 8389120, 5767168, 8658944, 8536064, 3149824, 2623488, 9437192, 8912900, 2236672, 2375808, 329760, 200768, 4587522, 4218881, 1099840, 569376, 1312016, 656016, 12589440, 10584083, 6293100],
  [5242880, 4718592, 8421376, 8404992, 2106368, 2103296, 1344000, 688384, 197760, 329792, 2359568, 2228768, 1122336, 593936, 8781832, 8388804, 8401664, 1067392, 542272, 4464770, 4329537, 12586032, 12058627, 6406156],
  [5242880, 8388864, 8388736, 4734976, 2424832, 2654208, 786688, 8650756, 8388674, 8531968, 1247232, 181248, 1090048, 86528, 4204552, 2103328, 2106384, 8916480, 1573072, 393320, 4461569, 12681264, 11550729, 6423430],
  [8421376, 8404992, 5244928, 4719616, 1343488, 688128, 2105856, 2101504, 3276928, 2883648, 4464648, 4329476, 75904, 70720, 8781826, 8388657, 9973760, 543008, 1066512, 197160, 327956, 12583872, 10488844, 6406147],
  [8454144, 8421376, 917504, 5246976, 3147776, 4211200, 2106368, 137472, 132736, 4718880, 2359616, 2621584, 4456584, 1130560, 1089568, 8929282, 8658945, 9437572, 594948, 297476, 155672, 12586064, 10490408, 6520835],
  [8519680, 18874432, 17825824, 1572928, 2359328, 16777236, 16777226, 6832128, 5513216, 17371136, 17074176, 8438784, 8462848, 4231424, 4262016, 535552, 283136, 29360129, 2163984, 1081992, 8913164, 8650898, 16933248, 3282945, 4327014],
  [11010048, 25231360, 5275648, 16801792, 51380256, 34340880, 1442048, 37757184, 35651776, 33592320, 33573376, 4277248, 2195968, 17039496, 134152, 135684, 8394754, 8699968, 663648, 6553633, 20971604, 17305857, 1575044, 33751043, 3153946, 8390576],
  [16793600, 16785408, 8421376, 11534336, 8585216, 17305600, 17041408, 5374976, 6357504, 4460800, 4720768, 2360384, 1573408, 19005442, 17891329, 9175044, 672016, 336016, 166464, 103456, 2117768, 1059080, 25167744, 21004316, 12607587],
  [17039360, 16809984, 8519680, 8454144, 20987904, 18882560, 8916992, 9439232, 25167360, 6292736, 1573632, 5505152, 2654272, 3276832, 4784144, 17829890, 10502152, 12591108, 17303553, 283712, 44160, 78368, 150032, 16974284, 8683827],
  [17563648, 12615680, 34668544, 20971584, 10485792, 9437200, 17825800, 36176128, 37879936, 18944000, 33837056, 8593408, 2229760, 673792, 33596416, 6307842, 1051140, 4208896, 5768193, 2367617, 327780, 561808, 426250, 50333746, 41943625, 25183620],
  [41959424, 6422528, 33652736, 25165840, 17039368, 17828864, 20975744, 12648512, 33819136, 33566976, 1122336, 786720, 533056, 136704, 38797313, 9961476, 33555588, 2367490, 133392, 10524672, 4244512, 50987010, 1065154, 557193, 35651704, 18957061]]

def graph (m : Fin 18) : List ℕ := graphs.getD m []
/-- The number of old rays. -/
def size (m : Fin 18) : ℕ := (graph m).length
/-- The rays `i` and `j` of the graph `m` are at a right angle. -/
def joined (m : Fin 18) (i j : Fin (size m)) : Bool := ((graph m).getD i 0).testBit j

/-- The rays `q i` have the right angles of the graph `m` and no others. -/
structure IsGraph {V : Type} (x : V → E) (m : Fin 18) (q : Fin (size m) → V) : Prop where
  inj : Function.Injective q
  angle : ∀ i j, ⟪x (q i), x (q j)⟫_ℝ = 0 ↔ joined m i j = true

/-- **The 24 signatures on eight bases** (056bp29, section 3, `eight_replacements.cpp`), as graphs: 26 pairs in contact but at most 24 different contacts. -/
def EightGraphs : Prop := ∀ (V : Type) (x : V → E) (e : Fin 8 → Fin 3 → V), Bases x e → (touching x e).card = 26 → (contacts x e).card ≤ 24 → ∃ m q, m.val < 7 ∧ IsGraph x m q ∧ ExtremeEights.old e = univ.image q

/-- **The 15 signatures on nine bases** (056bp32, section 2, `nine_replacements.cpp 4`), as graphs: 32 pairs in contact, the four missing pairs are a matching. -/
def NineGraphs : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Bases x e → (touching x e).card = 32 → Matching x e → ∃ m q, 7 ≤ m.val ∧ IsGraph x m q ∧ ExtremeEights.old e = univ.image q

/-! ### 3. Outside rays: for any graph `G`, old vertices `Q`, outside vertices `O` -/

section
variable {V : Type*} (G : SimpleGraph V) (Q O : Finset V)

/-- **The support**: the old neighbours of `v`. -/
noncomputable def sup (v : V) : Finset V := Q.filter fun p => G.Adj v p
/-- An **anchor**: a vertex that completes two old ones to a triangle. -/
def Anchor (v : V) : Prop := ∃ p ∈ Q, ∃ q ∈ Q, G.Adj v p ∧ G.Adj v q ∧ G.Adj p q
/-- A **mixed edge**: two outside vertices in a triangle with an old one. -/
def Mixed (u v : V) : Prop := u ∈ O ∧ v ∈ O ∧ G.Adj u v ∧ ∃ p ∈ Q, G.Adj u p ∧ G.Adj v p
/-- `v` lies in a triangle of outside vertices. -/
def InTriangle (v : V) : Prop := ∃ u ∈ O, ∃ w ∈ O, G.Adj v u ∧ G.Adj v w ∧ G.Adj u w
/-- The degree of `v` in the outside graph `H`. -/
noncomputable def outDeg (v : V) : ℕ := (O.filter fun u => G.Adj v u).card
/-- The number of mixed edges at `v`. -/
noncomputable def mixedDeg (v : V) : ℕ := (O.filter fun u => Mixed G Q O v u).card

/-- **The filters of section 3** that need no table of common normals.  All are proved for the outside rays of a smallest system (`marked_of` in `Outside.lean`). -/
structure MarkedGraph : Prop where
  square : NoSquare G
  cover : ∀ v ∈ O, Anchor G Q v ∨ (∃ u, Mixed G Q O v u) ∨ InTriangle G O v
  degree : ∀ v ∈ O, 3 ≤ (sup G Q v).card + outDeg G O v
  /-- mixed edges are off the outside triangles -/
  off : ∀ u v, Mixed G Q O u v → ∀ w ∈ O, G.Adj u w → ¬G.Adj v w
  /-- `r` mixed edges need `r` old supporters, -/
  mixed_le : ∀ v ∈ O, mixedDeg G Q O v ≤ (sup G Q v).card
  /-- and two more at an anchor -/
  anchor_le : ∀ v ∈ O, Anchor G Q v → mixedDeg G Q O v + 2 ≤ (sup G Q v).card
  /-- isolated vertices have three supporters -/
  isolated : ∀ v ∈ O, outDeg G O v = 0 → 3 ≤ (sup G Q v).card
  /-- anchors, and vertices with at most one outside neighbour or at least two mixed edges, are common normals of two old rays -/
  forced : ∀ v ∈ O, Anchor G Q v ∨ outDeg G O v ≤ 1 ∨ 2 ≤ mixedDeg G Q O v → 2 ≤ (sup G Q v).card
  /-- and different vertices need different such normals -/
  apart : ∀ u ∈ O, ∀ v ∈ O, u ≠ v → 2 ≤ (sup G Q u).card → sup G Q u ≠ sup G Q v

/-- **A successful test** (056bp37, sections 4 and 5, for any old graph and supports of any size) for the old colouring `c`.  `D`: the outside vertices with an assigned support; `H ⊆ D`: those among them that hide
it, a single unknown old ray; `I`: the outside vertices selected.  Nothing is asked about the support of a vertex outside `D` or in `H`. -/
structure Partial (c D H I : Set V) : Prop where
  old : c ⊆ Q ∧ ExtremeEights.Colours G Q c
  assigned : D ⊆ O
  anchor_mem : ∀ v ∈ O, Anchor G Q v → v ∈ D
  ready : ∀ u v, Mixed G Q O u v → u ∈ D ∨ v ∈ D
  hidden : ∀ v ∈ H, v ∈ D ∧ (sup G Q v).card = 1 ∧ ¬InTriangle G O v
  sub : I ⊆ D
  independent : Independent G I
  /-- every triangle of outside vertices is hit -/
  triangle : ∀ u ∈ O, ∀ v ∈ O, ∀ w ∈ O, G.Adj u v → G.Adj u w → G.Adj v w → u ∈ I ∨ v ∈ I ∨ w ∈ I
  /-- 1. the known support of a selected vertex has colour zero -/
  zero : ∀ v ∈ I, v ∉ H → ∀ p ∈ sup G Q v, p ∉ c
  /-- 2. at an omitted anchor each old edge of the support has a selected end -/
  anchor : ∀ v ∈ O, v ∉ I → ∀ p ∈ sup G Q v, ∀ q ∈ sup G Q v, G.Adj p q → p ∈ c ∨ q ∈ c
  /-- a mixed edge with a hidden end is hit outside -/
  hit : ∀ u v, Mixed G Q O u v → u ∈ H → u ∈ I ∨ v ∈ I
  /-- 3. at a missed mixed edge the common old ray is selected; if only one end is assigned, all old rays of its support -/
  missed : ∀ u v, Mixed G Q O u v → u ∉ I → v ∉ I → u ∈ D → ∀ p ∈ sup G Q u, (v ∈ D → p ∈ sup G Q v) → p ∈ c

end

/-- **The search of section 3** (`shared_outside.cpp`, `outside_supports.cpp`, no case unresolved): the old rays have one of the 18 graphs, there are at least one and in all at most 31 rays, and the outside rays
have the properties of the marked graphs: then some old colouring passes the test for some partial assignment.  It speaks of rays, so it contains the coordinates of section 2 (one realisation of each graph) and
the exact perpendicularities of the common normals. -/
def Extensions : Prop := ∀ (V : Type) (x : V → E) (m : Fin 18) (q : Fin (size m) → V), RealRays x → IsGraph x m q → ∀ O : Finset V, Disjoint (univ.image q) O → 1 ≤ O.card → size m + O.card ≤ 31 →
  MarkedGraph (orthGraph x) (univ.image q) O → ∃ c D H I, Partial (orthGraph x) (univ.image q) O c D H I

end SharpContacts
