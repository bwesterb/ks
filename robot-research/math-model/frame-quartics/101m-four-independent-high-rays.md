# Full quartic rank at four independent high rays through thirty

**Theorem, computer-assisted.** Let an uncolourable family of at
most thirty distinct real rays in dimension three have four
pairwise nonperpendicular rays each occurring in at least three
geometric bases. Impose all geometric bases and perpendicular
pairs. The matrix on the geometric bases with entries

    Σ_{u in B,v in C} (u·v)⁴

for unit representatives has **rank ten**. No criticality
assumption is needed. The computation ends at the path sign
test, with no numerical approximation to the geometry.

By [101h](101h-high-rays-force-factors.md), rank loss forces
the four high rays to be the four long diagonals of a
rectangular box and every basis to be level as in
[101j](101j-box-mates.md). The following search excludes this
case. It uses [101k](101k-box-paths.md) on the shapes left by
selecting the diagonals and [101l](101l-forced-slot-contacts.md)
on the forced slots. The four-slot set of diagonals is denoted
by D.

## 1. Available rays and residual requirements

Remove all rays outside bases. A colouring could restore
them at zero. The remaining order N is at least 26 by
[048f](../frame-budget/048f-twenty-five-rays.md). Let T count
all bases. Write k for the number of bases through D.
These are called the star bases, with the others residual.
Each star basis contains exactly one diagonal, so k ≥ 12.
By [096c](../two-misses/096c-a-bound-on-shared-rays.md),
the number m = T−k of residual bases is at least three,
and T ≥ 15.

Select all four diagonals. A **blocked** ray is perpendicular
to a diagonal. All remaining rays outside D are **available**.
Write n for their number. Each occurs in a residual basis,
and all its occurrences are there. Every ray outside D
occurs in at most two bases by the pencil argument of 101j.
Each residual basis gives a requirement on one, two or three
available slots. Use the shapes in 101k,

* u ≥ 1 singletons,
* w disjoint paths of two edges,
* p further disjoint edges,
* full triangles, which may share vertices with these or
  one another.

Here letters p,u,w count components. Two-edge paths use
two separate required edges. A blocked ray occurs in at
most one residual basis. The blockers at the two edges of
a path have different labels, meaning the unique perpendicular
diagonals. This also holds at the two blockers in a singleton
basis.

Let s count common normals used in two star bases, and e the
blocked rays in no star basis. As in 101j §4,

    N = 4+2k−s+e+n,
    2(u+w) ≤ 2(k−2s)+e,        0 ≤ e ≤ 2(u+w)+p.

Indeed the 2s star bases at doubled normals supply no blockers
for paths or singletons. Since k ≥ 12, s ≤ 6 and u ≥ 1,
we have n ≤ N−23 ≤ 7. Also n ≥ 3 since otherwise m < 3.
In particular k ≤ 14. Counting available occurrences gives
2n ≥ u+4w+2p+3(m−u−2w−p) ≥ 3m−2n, so T ≤ 23 suffices.

## 2. Generating residual graphs

Use [box_frames.py](box_frames.py). On n vertices put down
the singletons, paths and isolated edges first. All further
triangles of available rays must be required, and no existing
edge can occur in a triangle, since only its own blocked
slot could complete it.

Add triangles as in [101i §4](101i-four-diagonals.md#4-a-graph-lemma-on-available-rays).
Their three vertices must have pairwise distance at least
four in the graph so far. Distinct rays have at most one
common neighbour, so a four-cycle is impossible. Keep
multiplicities at most two and consider every stage with
all vertices covered and m ≥ 3.

On available rays set F(x) = P(x)/(pqr) in the notation of
101j, using the product of the three overlap values there.
These values of F are nonzero and sum to one on each residual
requirement. Use rational elimination to reject inconsistency
or a forced zero in these linear equations.

Each of the following sets of vertices needs an internal edge.

* A set meeting every residual requirement. Otherwise it
  extends D to a colouring.
* A set of more than m−3 twice-used available rays. Otherwise
  it could be added independently to D, raising the weight
  k−4 of D past T−7 in 096c.

For each graph still needing such an edge, take one of these
unsatisfied conditions with fewest available edges. Try every
such edge, requiring distance at least four before insertion
because all triangles have now been specified. An unsatisfied
condition with no possible edge rules out the branch. Once
the conditions are satisfied leave all further edges for §5.

For fixed u,w,p skip equal labelled graphs at each stage.
After this search minimize the residual graph under permutations
of the components of each kind, reversals of edges and paths
and permutations of the vertices in no size-one or size-two
requirement. These relabellings preserve all designated
requirements, with the full triangles read from the graph.

## 3. Restoring the stars

Index D from 0 to 3 to match the program. List the four
star sizes in nondecreasing order, each from three to five
by the degree bound of [030e](../active-extension/030e-nineteen-companions.md).
Choose s unordered pairs S of labels with a doubled normal,
using one star basis at each end. There is no further
identification among the 2k mate occurrences. In particular
a common normal present at only one of its two star labels
can be treated as an ordinary mate for now. Its extra
perpendicularity is allowed later.

Put dᵢ equal to the number of star bases remaining free at
index i in the following count, namely the size of that star
minus the degree of i in S. At fixed i these dᵢ free bases
are interchangeable. Assign a distinct blocker with its label
i to every blocked position of a residual basis. Use all
possibilities,

1. an extra ray outside the star bases, using e such rays,
2. either mate in a free basis at i,
3. the fixed mate wᵢⱼ of a doubled normal mᵢⱼ at i.

Option 3 is only for isolated edges by 101j. The blockers
on any one singleton basis and those on the two edges of
a path have distinct labels within each of these groups.
Blockers occupying the two slots of one free basis cannot
have a common available slot or a contact between their
available slots by the argument of 101k §4. Nor can they
serve two singleton bases with identical label pairs
by 101l part 4.

For symmetry keep a least S under permutations preserving
the star sizes. These label permutations are valid since
the rectangular box allows arbitrary reassignment of the
indices, with relabelling and reflection of its coordinate
axes. Order the two blockers in each singleton by label and
number free bases at a diagonal by first use. Minimize the
blocker assignment under remaining label permutations and
all the residual graph symmetries from §2. For the latter the
inverse maps run over the same group. The first blocker must
already have a least label in its orbit since it belongs to
a singleton ordered by label. The code need not suppress
further duplications.

## 4. Geometric information in each record

A record gives all bases, the edges forced in §2 and the
perpendicularities of the extra blockers to their labels.
Specify also the following forbidden edges.

* A diagonal cannot be perpendicular to another diagonal
  or an available ray. Fixed mates and residual blockers
  have just their indicated label. A doubled normal has
  just its two labels. Among unused slots of free bases,
  a new perpendicularity to another diagonal is impossible
  when their common normal is already doubled.
* Use the nonperpendicularities of 101l parts 1–3 between
  singleton bases, normals and fixed mates. For a residual
  blocker at i other than a fixed mate, exclude also its
  contacts with wᵢⱼ,wⱼᵢ, by 101l §1.
* Exclude contacts at all pairs for which a nonzero dot
  product is specified next.

### Signed dot products

Use dᵢ again for the unit diagonals. Orient the fixed rays
by mᵢⱼ = dᵢ × dⱼ with i < j and wᵢⱼ = dⱼ−pᵢⱼdᵢ, where
pᵢⱼ = dᵢ·dⱼ. Normalization is by positive factors. Encode
a negative sign by one. The sign of pᵢⱼ depends only on i
exclusive-or j, so use three variables. The checker allows
all choices of these bits.

* For a doubled mᵢⱼ the sign against a third diagonal dₖ
  is the parity of the permutation i,j,k,l of 0,1,2,3.
  Indeed det(d₀,d₁,d₂) > 0 and the four vectors sum to
  zero. Against wₖₗ with l outside the pair, use the same
  sign as against dₗ, since the dot with dₖ is zero or
  the negative of that with dₗ, and |pₖₗ| < 1. When l
  is in the pair and k outside, use −pₖₗ times the dot
  with dₖ.
* Two normals with a shared first label have negative
  dot product, since pⱼₖ−pᵢⱼpᵢₖ < 0 for distinct indices
  by 101j §4. Reverse a sign on reversing a normal.
  The same inequality gives wᵢⱼ positive against dⱼ
  and negative against every diagonal other than dᵢ,dⱼ.
  It also makes two fixed mates with the same first index
  nonperpendicular, with negative dot product. Against
  wⱼₖ the sign of wᵢⱼ is that of pᵢⱼ if k differs from i,
  and the opposite if k = i. Indeed the product equals
  −pᵢⱼ times dᵢ·wⱼₖ up to positive factors.
* At a singleton with labels i,j orient the available ray
  U positive against dᵢ. Then the sign against dⱼ is
  that of pᵢⱼ and the product of the signs against the
  other two diagonals dₖ,dₗ is that of pᵢₖpᵢₗ by 101l §1.
  Orient the blocker at i positive against dⱼ, and conversely.
  These blocker orientations are independent since no
  blocker serves two residual bases.
* At a path centre with labels i,j the dot products with
  dᵢ,dⱼ have opposite signs and likewise for dₖ,dₗ by
  the coordinate plane statement of 101k §1.

Use these specifications with the affine sign equations
of [057zzaj §1](../path-signs/057zzaj-signs-and-rank.md#1-all-wedges-and-all-paths).
For every walk a,x,y,b without immediate reversal,

    a·b = det(a,x,y) det(x,y,b).

Each wedge uses the determinant sign variable for its unordered
endpoints, with a sign change for reversal. Compare every path
product with the first for the same endpoints, or with the
prescribed sign if there is one. A return must give a positive
product. Use the incremental elimination of
[097c §4](../six-choices/097c-counting-repeated-supports.md#4-checking-path-signs-after-each-insertion),
placing the reserved sign columns before the wedge variables.

## 5. Searching for the other edges

Use [box_edges.cpp](box_edges.cpp), compiled by
[build_box.py](build_box.py). A nonbasis perpendicularity
is called an extra pair. Reject four-cycles and any triangles
outside the listed bases. Every added edge must have distance
at least four beforehand. At a ray x let r(x) count its
bases, M(x) its extra neighbours in number, and

    d(x) = 2r(x)+M(x),
    K(x) = Σ_{mates y} (r(y)−1) + Σ_{extra neighbours y} r(y).

The mates are the rays sharing a basis with x. Use the
following tests during edge insertion.

* Require d(x) ≤ N−20 by 030e. Thus r(x) ≤ T−11 except
  possibly at T = 15 with r(x) = 5, which
  [091m](../cubic-zero/091m-forced-zero-through-twenty-three.md)
  excludes.
* Use degree sum at most N−12 at every basis and N−15
  on each extra pair by
  [047f](../interior/047f-fourteen-interiors.md).
  The latter implies r(x)+r(y) ≤ 6 ≤ T−9 there.
* By [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md),
  K(x) ≤ T−6−r(x). On an extra pair x,y impose
  K(x)+K(y) ≤ T−4 by the
  [frame lemma](../../notebook/23-sharper-rules.md). Indeed
  K(x),K(y) count bases avoiding the given endpoint but
  meeting its perpendicular plane. Their counts are disjoint.
  A basis containing x cannot contribute to K(x), and a
  basis containing neither cannot meet both planes. The
  common normal is absent, and perpendicular slots in the
  two planes would force one of the axes. At least four
  bases miss the entire frame.

At each basis B use [Rule B](../../notebook/23-sharper-rules.md)
as in [056v §4](../base-types/056v-two-nonorthogonal-high-stars.md#4-a-local-count-on-each-basis).
The side count at x in B is M(x) plus the number of mates
of x outside B that are shared anywhere in the system. The number of
untouched bases is

    T−1 + Σ_{x in B} (r(x)−1) − Σ_{x in B} K(x).

It must be at least four when a side count vanishes, at
least three when two counts equal one, at least two when
one count equals one, and nonnegative always. Use the
current upper bound on K(x) from the preceding tests to
bound possible increases in the side count. Try all side
counts in range, clipped at two, charging at least one
untouched basis per unit increase.

Use the independent transversal search of
[092](../eight-off/092-nine-off-a-frame-at-fifteen.md).
All reservations in its degree test are set to zero.
A transversal of the current basis list respecting all
current edges must contain an additional edge in any
uncolourable completion. Branch on a transversal with as
few such possibilities as the search finds, trying all
of them and excluding previous alternatives. Test the sign
equations at every insertion, also using them independently
on candidate edges every fourth depth. An empty set of
possibilities rules out the branch. A node with no transversal
would be left unresolved. There were none.

## 6. Replay

Use Python 3.10 or later, a C++20 compiler and Bash with
assertions enabled from this directory.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/box.XXXXXXXX")
python3 -B build_box.py "$w"
for n in 26 27 28 29 30
do
    python3 -B box_frames.py "$n" | "$w/box_edges"
done
~~~

Records count initial graphs, nodes the edge search after
the initial filters and rows the branching nodes.

| N | Records | Nodes | Rows | Unresolved |
|---:|---:|---:|---:|---:|
| 26 | 0 | 0 | 0 | 0 |
| 27 | 5 | 10 | 6 | 0 |
| 28 | 239 | 1,978 | 1,381 | 0 |
| 29 | 3,435 | 163,489 | 122,257 | 0 |
| 30 | 35,614 | 10,952,229 | 7,982,412 | 0 |
