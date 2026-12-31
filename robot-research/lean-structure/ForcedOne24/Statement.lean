import LowMates.Statement
import ForcedCosts.Statement
import SmallCuts.Statement
import TwoTerminals.Statement

/-!
# A forced one needs 24 rays: definitions (math-model 057zzg, and 057zzf as far as it is used)

Definitions only.  Main theorems: `Main.lean` (READ THIS); small cuts: `Cuts.lean`; controls: `Examples.lean`.

From earlier libraries.  `E` is Euclidean 3-space.  `BowTies`: `IsRays x` (the vectors `x a` are nonzero and on different lines), `Orth x a b` (a right
angle), `IsColouring x A c` (`c`, the set of the 1s, is a colouring of the rays `A`: no two at a right angle, one in every base that consists of rays of
`A`).  `Exchange.IsBase x t`: `t` is a set of three rays, pairwise at a right angle.  `ForcedOne`: `AlwaysOne x u` (`u` is 1 in every colouring),
`OneNeeds N` (then there are at least `N` rays).  `OneSide`: `horizontal x v` (the rays at a right angle to `v`; their number is the degree of `v`),
`active x v` (the rays that are neither `v` nor horizontal).  `LowMates`: `Mates x u a b` (`u, a, b` is a base; the text calls this base, or the pair
`a, b`, a *wing*), `rest x u` (the set `R`: neither `u` nor a mate of `u`), `contacts x u a` (the *side* of the mate `a`: its neighbours in `R`),
`Shared x u a` (the mate `a` is in a second base; "the side is shared"), `Doubly x u a` (`a` is a mate in a double wing), `doublyCount x u` (the number `c`
of double wings), `IsCover x u G` (the least graphs of 051k).  `Cutting.through x u`: the bases that contain `u`; their number is `r`.

All right angles and all bases of the rays count.
-/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide LowMates

namespace ForcedOne24

variable {V : Type}

/-! ### 057zzf section 1: a contradiction on the active rays of a pole `v` -/

/-- `t` is a *pair context* at the pole `v`: a base without `v` that contains a horizontal ray, its *label*; the other rays of `t` are active and lie in
`W`. -/
structure IsContext (x : V → E) (v : V) (W : Set V) (t : Finset V) : Prop where
  base : Exchange.IsBase x t
  out : v ∉ t
  label : ∃ h ∈ t, Orth x v h
  other : ∀ a ∈ t, Orth x v a ∨ a ∈ W

/-- `c` is a choice on the active rays `W`: no right angle in `c`, a member in every base inside `W` and in every pair context of the list `P`. -/
structure Row (x : V → E) (W : Set V) (P : Set (Finset V)) (c : Set V) : Prop where
  sub : c ⊆ W
  indep : ∀ a ∈ c, ∀ b ∈ c, ¬Orth x a b
  tri : ∀ t, Exchange.IsBase x t → (∀ a ∈ t, a ∈ W) → ∃ a ∈ t, a ∈ c
  pairs : ∀ t ∈ P, ∃ a ∈ t, a ∈ c

/-- **A least contradiction** at the pole `v`: active rays `W` and pair contexts `P` without a choice, but there is one after deleting any ray of `W` (with
its bases) and after deleting any pair context. -/
structure LeastContradiction (x : V → E) (v : V) (W : Set V) (P : Set (Finset V)) : Prop where
  active : W ⊆ active x v
  context : ∀ t ∈ P, IsContext x v W t
  none : ∀ c, ¬Row x W P c
  ray : ∀ w ∈ W, ∃ c, Row x (W \ {w}) {t | t ∈ P ∧ w ∉ t} c
  pair : ∀ t ∈ P, ∃ c, Row x W (P \ {t}) c

/-- The labels that occur in the list `P`: the horizontal rays in its contexts. -/
def labels (x : V → E) (v : V) (P : Set (Finset V)) : Set V := {h | Orth x v h ∧ ∃ t ∈ P, h ∈ t}

/-- **Search 1** (`few_pairs_23.py`), only ever a hypothesis.  23 rays; the pole `v` has exactly four neighbours, and two of them are at a right angle; every
active ray lies in a base; and there is a least contradiction with 17 or 18 active rays, at most four pair contexts and at least three labels.  Then every
neighbour `h` of `v` is 0 in some colouring of all rays with `v = 0`. -/
def FewPairsSearch : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E) (v : V) (W : Set V) (P : Set (Finset V)), IsRays x → Fintype.card V = 23 →
    (horizontal x v).ncard = 4 → (∃ h k, Orth x v h ∧ Orth x v k ∧ Orth x h k) → (∀ a ∈ active x v, ∃ t, Exchange.IsBase x t ∧ a ∈ t) →
    LeastContradiction x v W P → W.ncard = 17 ∨ W.ncard = 18 → P.ncard ≤ 4 → 3 ≤ (labels x v P).ncard →
    ∀ h, Orth x v h → ∃ c, IsColouring x Set.univ c ∧ v ∉ c ∧ h ∉ c

/-! ### 057zzf sections 2 to 4: two perpendicular forced zeros -/

/-- The *marks* at a label `a` of the pole `v`: the bases that contain `a` and not `v`. -/
def marks (x : V → E) (v a : V) : Set (Finset V) := {t | Exchange.IsBase x t ∧ a ∈ t ∧ v ∉ t}

/-- **The pattern of 057zzf section 2.**  `v` and `w` are at a right angle, their common perpendicular is not among the rays; `v, a, b` and `w, c, d` are
bases, and `v`, `w` have no other neighbours; every ray lies in a base; at `a` and at `b` there is a mark, together at least four, and the same at `c`, `d`. -/
structure Crossed (x : V → E) (v w a b c d : V) : Prop where
  vw : Orth x v w
  new : ∀ z, ¬(Orth x v z ∧ Orth x w z)
  va : Orth x v a
  vb : Orth x v b
  ab : Orth x a b
  wc : Orth x w c
  wd : Orth x w d
  cd : Orth x c d
  nbV : ∀ z, Orth x v z → z = w ∨ z = a ∨ z = b
  nbW : ∀ z, Orth x w z → z = v ∨ z = c ∨ z = d
  covered : ∀ z, ∃ t, Exchange.IsBase x t ∧ z ∈ t
  markA : (marks x v a).Nonempty
  markB : (marks x v b).Nonempty
  markC : (marks x w c).Nonempty
  markD : (marks x w d).Nonempty
  four : 4 ≤ (marks x v a).ncard + (marks x v b).ncard
  four' : 4 ≤ (marks x w c).ncard + (marks x w d).ncard

/-- **A selection of 057zzf section 4**: rays other than `v`, `w`, no two at a right angle, one in every base without `v` and `w`, and exactly one of the
four labels `a, b, c, d`.  (Neither `a, b` nor `c, d` are both selected: they are at a right angle.) -/
structure OneLabel (x : V → E) (v w a b c d : V) (S : Set V) : Prop where
  notV : v ∉ S
  notW : w ∉ S
  indep : ∀ p ∈ S, ∀ q ∈ S, ¬Orth x p q
  meets : ∀ t, Exchange.IsBase x t → v ∉ t → w ∉ t → ∃ p ∈ t, p ∈ S
  one : ((a ∈ S ∨ b ∈ S) ∧ c ∉ S ∧ d ∉ S) ∨ ((c ∈ S ∨ d ∈ S) ∧ a ∉ S ∧ b ∉ S)

/-- **Search 2** (`perpendicular_zeros.cpp`), only ever a hypothesis: on 22 rays every such pattern has a selection. -/
def CrossedSearch : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E) (v w a b c d : V), IsRays x → Fintype.card V = 22 → Crossed x v w a b c d →
    ∃ S, OneLabel x v w a b c d S

/-! ### 057zzg sections 1 to 3: two wings -/

/-- **The three conditions of section 1** on a set `S` of rays of `R`, for the right angles `G`: no two members joined; a member in every base inside `R`; no
contacts on opposite sides of a wing; and, for a double wing, one of its four contacts.  (Two contacts on one side of a double wing are joined, so then
exactly one is selected.) -/
structure Selection (x : V → E) (u : V) (G : SimpleGraph V) (S : Set V) : Prop where
  sub : S ⊆ rest x u
  indep : ∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b
  tri : ∀ t, Exchange.IsBase x t → (∀ a ∈ t, a ∈ rest x u) → ∃ a ∈ t, a ∈ S
  opposite : ∀ a b, Mates x u a b → ∀ i ∈ contacts x u a, ∀ j ∈ contacts x u b, ¬(i ∈ S ∧ j ∈ S)
  double : ∀ a b, Mates x u a b → Shared x u a → Shared x u b → ∃ i ∈ S, i ∈ contacts x u a ∨ i ∈ contacts x u b

/-- The right angles that the program of section 3 installs before the search: those inside a base, and those at a mate. -/
def Installed (x : V → E) (u a b : V) : Prop :=
  (∃ t, Exchange.IsBase x t ∧ a ∈ t ∧ b ∈ t ∧ a ≠ b) ∨ Orth x a b ∧ ((∃ m, Mates x u a m) ∨ ∃ m, Mates x u b m)

/-- **The graphs of section 3**: right angles `G` of the rays, with all installed ones, that block every selection; every further right angle has a *witness*,
a selection that it alone blocks; every ray except `u` has at least three neighbours in `G`; every ray of `R` is in a base inside `R` or is a contact of a
double wing. -/
structure IsWingCover (x : V → E) (u : V) (G : SimpleGraph V) : Prop where
  sub : ∀ a b, G.Adj a b → Orth x a b
  installed : ∀ a b, Installed x u a b → G.Adj a b
  blocks : ∀ S, ¬Selection x u G S
  witness : ∀ a b, G.Adj a b → ¬Installed x u a b → ∃ S, a ∈ S ∧ b ∈ S ∧ Selection x u (G.deleteEdges {s(a, b)}) S
  degree : ∀ w, w ≠ u → 3 ≤ {z | G.Adj w z}.ncard
  covered : ∀ w ∈ rest x u, (∃ t, Exchange.IsBase x t ∧ w ∈ t ∧ ∀ a ∈ t, a ∈ rest x u) ∨ ∃ a, Doubly x u a ∧ w ∈ contacts x u a

/-- `t(i)`: the number of bases inside `R` that contain `i`. -/
noncomputable def inner (x : V → E) (u i : V) : ℕ := {t : Finset V | Exchange.IsBase x t ∧ i ∈ t ∧ ∀ a ∈ t, a ∈ rest x u}.ncard

/-- **Inequality (1)**: if the side of a mate `a` consists of two contacts `i`, `j`, then `t(i) + t(j) ≥ 4`, or `≥ 3` if the opposite side is shared. -/
def HighContacts (x : V → E) (u : V) : Prop :=
  ∀ a b i j, Mates x u a b → i ≠ j → i ∈ contacts x u a → j ∈ contacts x u a →
    3 ≤ inner x u i + inner x u j ∧ (¬Shared x u b → 4 ≤ inner x u i + inner x u j)

/-- **Search 3** (`two_wings_23.cpp`), only ever a hypothesis: 23 rays, two wings, mates of degree at most four, inequality (1), and a wing with two contacts
on both sides.  Then there is no such graph `G`. -/
def TwoWingSearch : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E) (u : V) (G : SimpleGraph V), IsRays x → Fintype.card V = 23 → MatesAtMost x u 4 →
    (Cutting.through x u).card = 2 → HighContacts x u →
    (∃ a b, Mates x u a b ∧ (contacts x u a).ncard = 2 ∧ (contacts x u b).ncard = 2) → ¬IsWingCover x u G

/-! ### 057zzg section 4: at least three wings -/

/-- **Search 4** (`many_wings_23.cpp`), only ever a hypothesis: the search of 051k (`LowMates.CoverSearch`) for 23 rays, in its ten runs `(r, c)`. -/
def ManyWingSearch : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E) (u : V) (G : SimpleGraph V), IsRays x → Fintype.card V = 23 → MatesAtMost x u 4 →
    IsCover x u G → ((Cutting.through x u).card, doublyCount x u) ∉
      ({(5, 1), (5, 0), (4, 3), (4, 2), (4, 1), (4, 0), (3, 3), (3, 2), (3, 1), (3, 0)} : Set (ℕ × ℕ))

/-- **The searches**, all of them hypotheses.  The first three are those of 037 and 037b (15, 16 and 17 active rays), `unique` is the theorem of 056bi
(twenty rays that forbid 00), and the last four are the programs of 057zzf and 057zzg. -/
structure Searches : Prop where
  fifteen : FifteenActive.Enumeration
  sixteen : SeventeenActive.OnlyOne16
  seventeen : ForcedOne.PrescribedAt17
  unique : ForcedCosts.UniqueTwenty
  fewPairs : FewPairsSearch
  crossed : CrossedSearch
  twoWings : TwoWingSearch
  manyWings : ManyWingSearch

/-! ### 057zzg section 6: small cuts -/

/-- **The two-vertex cut of section 6**: `A`, `B` are the two sides (the marks `p`, `q` in both), `A` the large one.  `p` and `q` are both 1 in every
colouring of `A`; `B` is the eight-ray gadget of Clifton; `A` has at least 24 rays; `|p·q| ≤ 1/3` for unit vectors.  With 30 rays in all, both marks have at
least three neighbours in `A` and at least five altogether. -/
structure TwoCut [Fintype V] (x : V → E) (p q : V) (A B : Set V) : Prop where
  both : SmallCuts.typ2 x A p q = {(true, true)}
  small : SmallCuts.typ2 x B p q = {s | s ≠ (true, true)}
  clifton : SmallCuts.IsClifton x B p q
  cardB : B.ncard = 8
  cardA : 24 ≤ A.ncard
  angle : TwoTerminals.absCos (x p) (x q) ≤ 1 / 3
  thirty : Fintype.card V = 30 → ∀ r, r = p ∨ r = q → 3 ≤ (SmallCuts.nbrs x r ∩ A).ncard ∧ 5 ≤ (SmallCuts.nbrs x r).ncard

/-- **The table for four-edge cuts of section 6**: `T` is the small side, `k` the number of crossing bases. -/
def FourTable [Fintype V] (x : V → E) (T : Set V) (k : ℕ) : Prop :=
  (k = 0 ∧ SmallCuts.IsJoinedPair x T ∧ T.ncard = 6 ∧ 30 ≤ Fintype.card V) ∨
    (k = 1 ∧ SmallCuts.IsRayAnd x T ∧ (T.ncard = 4 ∨ T.ncard = 7 ∧ Fintype.card V = 31)) ∨
    (k = 2 ∧ T.ncard = 8 ∧ Fintype.card V = 31 ∧ ∃ p q, SmallCuts.Sides2 x p q (Tᶜ ∪ {p, q}) (T ∪ {p, q}) ∧ TwoCut x p q (Tᶜ ∪ {p, q}) (T ∪ {p, q}))

end ForcedOne24
