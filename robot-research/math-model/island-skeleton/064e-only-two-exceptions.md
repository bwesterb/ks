# Only two exceptions to reconstruction by the selection alone

Take a ray-critical uncolourable family X of at most thirty
distinct real rays in dimension three with at most fourteen
geometric bases. Impose all perpendicularities and all
geometric bases. Take any independent S which meets all
bases except F and can be oriented with all mutual dot
products positive. This includes every island selection.

**Theorem, partly computer-assisted.** Close S by adjoining
any ray in X with two neighbours already known. Then either
S recovers X, or the unrecovered rays have one of two forms.

1. Just F. All three of its rays are private of degree three,
   and their three distinct outside neighbours are forced to
   one by the rest of the system.
2. F and four further rays making a pentagon at one of its
   axes. This requires exactly thirty rays and fourteen bases.
   All three axes are private, two have degree three, and
   the 23 recovered rays force two ones on eleven bases.

A private ray means one in just one geometric basis. A
particularly simple consequence is that **a single shared ray
in the missed basis suffices for complete reconstruction**.
Another is that **unless the missed basis has two degree-three
rays**, reconstruction is complete. These are sufficient tests.
The two exceptions are necessary forms and might be impossible.

By [064c](064c-the-unreached-component.md) and
[064d](064d-thirteen-and-fourteen.md) it remains to exclude
m ≥ 15, using their notation R for the closure and O for
the m unreached vertices. We now generate R and add just
enough edges in O to prevent every possible repair. Even
the resulting partial graphs fail real sign tests.

## 1. The recovered side

Let r = |R|. By [064](064-one-failure-generators.md) there
are at least four selected rays and four further recovered
interiors. Thus 8 ≤ r ≤ 15 and 15 ≤ m ≤ 22.

Write q for the number of matched edges in O and k for the
number of bases in R. By 064c §1 the matched edges cover
O outside F and e of the axes. Hence

    2q = m−3+e,      T = k+q+1,      q ≥ 6,      3 ≤ k ≤ 7.

As in 064d, generate J, the induced graph on the union of
the k bases, then S ∩ J, the three axis blockers in S ∩ J,
and the neighbourhood in J of each of the p new selected
rays of R−J. These rays must all occur as normals of matched
edges disjoint from F, since the axis blockers are already
in J. In particular 2p ≤ m−3 ≤ 27−r. No assumption on which
ones have the same neighbourhood is necessary.

Use exactly the degree and three-loss conditions from 064d §4.
For each colouring of J omitting an axis blocker, select every
compatible new blocker and record the subset of S at zero,
called a loss set. Each member of S must be selected in at
least one such extension. Indeed the graph H on R ∪ F has
k+1 ≤ 8 bases so each individual selection is possible by
[027c](../zero-arcs/027c-nine-required.md). Extending
maximally in R−J will retain it.

Use the real sign equations of 064c §3 on H with S positive.
For equal sets of lost axis blockers retain only inclusion-
minimal losses. Each retained loss comes from a genuine
colouring of R. Since X is uncolourable, **each** such
colouring must be impossible to extend over O.

The generator uses 63,061 triangle-covered graphs J. After the
degree and loss tests and the size bounds there are 742,646
choices before the individual-selection test. The next table
counts choices of R, S and the axis blockers with repetitions.

| r | After individual selections | After H signs |
|---:|---:|---:|
| 8 to 10 | 0 | 0 |
| 11 | 10 | 2 |
| 12 | 270 | 198 |
| 13 | 3,610 | 2,898 |
| 14 | 46,317 | 36,181 |
| 15 | 685,808 | 511,312 |


## 2. Attaching the pairs

Try each 15 ≤ m ≤ 30−r and each subset of the axes to be
matched, requiring q integral and T ≤ 14. For each s in S
let b(s) count matched edges at s. Distribute the q pairs
subject to the following necessary conditions.

* The blocker of a matched axis has at least one pair, as
  does every ray of R−J.
* The final degree of s is its degree in R plus 2b(s) plus
  one if it blocks an unmatched axis. It must be at least
  three.
* Its multiplicity in R plus b(s) is at most T−9 by 027c.

Put one partner at each matched axis. The other matched edges
are free pairs. Their order and endpoint names are arbitrary.
Insert the contacts to their respective normals. The only
undecided edges now join vertices of O.

For each retained loss C, the active pairs are those with
normal in C. The available axes have blocker in C. The
following two tests save work.

1. At least three distinct labels are lost by 064d §2.
   These are members of C that block an axis or have at least
   one matched edge.
2. If at least two axes are available there must be at least
   **four active pairs**. Otherwise the unmet requirements
   are F and at most three bases at the lost normals.
   Each has at least two available members, since every
   ray of O has exactly one blocker and no other neighbour
   in R. The four-context lemma of
   [027e](../zero-arcs/027e-propagating-margins.md)
   would extend the colouring.

## 3. Blocking every repair

For each retained loss C generate all these rows of vertices
in O.

* Choose one available axis.
* At every other available matched axis take its partner.
* Choose one endpoint of every active free pair.

Every row would complete its colouring of R if its members
were independent. Thus each row must contain an edge. The row
list depends on the counts and the labels but not on the
remaining contacts.

An edge can be added in O only if the present distance between
its ends is at least four, allowing infinite distance. A
shorter path would give a new triangle or a square. Use the
whole graph in computing distances, including R. Among the
rows without an edge take one with the fewest permitted edges.
Reject if that number is zero. Branch on adding one of its
permitted edges, excluding previous alternatives. After
insertion of ij the new paths of length at most three have
one of two forms up to reversal.

* They start at i or j, use ij and take at most two further
  old steps.
* They use one old step, then ij, then one old step.

All corresponding options are removed. A graph where all
rows are blocked goes to the sign test. Further conditions
such as degree three on O, connectivity, or the full list of
loss sets are unnecessary.

### Equivalent branches

At a given normal consider all free pairs still untouched by
extra edges at either endpoint. Permute these pairs arbitrarily
and flip their endpoints independently. This preserves the
graph and the collection of rows, since activity of the pairs
depends only on their normal. It also preserves earlier
exclusions by the following rule.

After trying one option ij in a branch, exclude its entire
orbit from later alternatives at the node. If a valid
completion contains **any** edge in this orbit, relabel it to
contain ij. This works even if the original edge did not
itself lie in the chosen row. The option ij lies there and
the collection of rows is preserved. The groups used in
descendants are subgroups of the present group, since the
touched pairs can only increase. In code the orbit is the
product of the two endpoint orbits. Two endpoints at the
same normal are never candidates for an extra edge, so the
permutations at the two ends are independent.


### Sign equations on incomplete graphs

The sign equations in 064c use only paths of three known
edges. They remain valid even though the graph is partial.
Indeed in x,i,j,y the component of each endpoint along
i × j is nonzero by distinctness, including when x = y.
The signs of det(i,j,x) and det(j,i,y) therefore give
the sign of x·y with a minus sign. Use one variable for
det(i,j,x) in the order j < x and flip sign for the reverse
order. It can be indexed by the unordered pair j,x since
there is at most one common neighbour i. Give the known
positive dot products on S their values. Apply the test
after five, eight and eleven additional edges, and on every
otherwise surviving leaf.

## 4. Counts and reproduction

The allocation column includes the degree and multiplicity
bounds. The next column uses both loss tests in §2. Leaves
are counted when all rows are blocked and the final sign
test is reached. All 73 fail that test.

| m | Allocations | After both tests | Search nodes | Leaves |
|---:|---:|---:|---:|---:|
| 15 | 54,148,533 | 1,374,851 | 16,265,667 | 0 |
| 16 | 5,344,635 | 339,464 | 4,415,770 | 0 |
| 17 | 670,241 | 90,011 | 1,387,826 | 0 |
| 18 | 78,056 | 18,171 | 282,181 | 73 |
| 19 | 912 | 588 | 10,926 | 0 |
| 20 to 22 | 0 | 0 | 0 | 0 |

Compile with a C++20 compiler and assertions enabled. Use
[larger.cpp](larger.cpp) with the same [support generator](supports.hpp)
as 064d and the covered graphs of 051g. The renamed unused
entry point from 028b can give a compiler warning.

    set -o pipefail
    g++ -std=c++20 -O3 ../connectivity/low_degree_mates.cpp -o /tmp/ks-covered
    g++ -std=c++20 -O3 -march=native larger.cpp -o /tmp/ks-larger
    /tmp/ks-covered --list 15 | /tmp/ks-larger

For a second check I compiled with Clang and added
`-DKS_NO_ORBITS` to the second compilation, so every edge
is tried separately. The allocation counts and both loss
tests agree with the table. The search order can affect how
early the sign contradictions are found. These are the counts
without the permutation reduction.

| m | Search nodes | Leaves | Passing final signs |
|---:|---:|---:|---:|
| 15 | 59,148,580 | 0 | 0 |
| 16 | 18,998,170 | 0 | 0 |
| 17 | 9,360,180 | 208 | 0 |
| 18 | 2,803,867 | 38,048 | 0 |
| 19 | 65,313 | 0 | 0 |

Again m from 20 to 22 gives no allocations. No numerical
geometry is used.
