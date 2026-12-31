# Testing both sides of an island at thirteen and fourteen

Use X, S, F, R, O and m from
[064c](064c-the-unreached-component.md). In particular R is
the closure of S by common perpendiculars and m counts the
unreached rays. S meets every basis except F and admits
orientations with all mutual dot products positive.

**Theorem, computer-assisted.** On at most thirty real rays
with at most fourteen geometric bases, m cannot be thirteen
or fourteen. Thus either **R has at most fifteen rays**, or
S generates everything except possibly

* the missed basis alone, with all three of its rays of degree
  three, or
* the seven-ray graph of 064c at order thirty and fourteen bases.

This gives a sufficient condition for the selected squared
cosines to give the entire field by [064b](064b-the-field-from-an-island.md).
If R contains sixteen rays and neither small exception occurs
then the selected squared cosines suffice, with no quadratic
step.

We retain ray criticality and require the full geometric graph.
The search checks two small graphs separately and compares
their boundary types. No lower bound on T is used in this
comparison.

## 1. What the two sides can say to one another

The only edges from O to R go to S. In O the triangle F has
three distinct blockers in S, called the axis blockers. A
matching of q edges covers all other vertices and possibly some
axes. Endpoints of each edge have the same blocker, called its
normal. A **label** denotes a distinct member of S occurring
as normal or as axis blocker, with the three axis blockers
first. An axis not in the matching has just its one label.
Several matched edges can use the same label, even an axis
blocker.

For m = 13 there are q = 5 or 6 matched edges and at most
eight labels. For m = 14 there are q = 6 or 7, again with at
most eight labels. In particular at most five labels are free,
meaning different from the three axis blockers.

Let H denote R with the three axes of F restored. Every member
of S can be selected in a colouring of H. Indeed H has at most
twenty rays and at most nine bases, so this follows from
[056bl](../base-types/056bl-forced-zero.md).
The following test of the two sides is exact for fixed graphs
and a fixed assignment of labels.

* The R side supplies the words on the labels realised by
  colourings of R in which the first three bits are not 111.
  These are precisely the words realised on H.
* The O side records words with those same three-bit options
  for which **no** independent set meets F and every matched
  edge whose normal has bit zero, while avoiding every vertex
  with blocker at one. Use the actual matching even when
  there are repeated labels.

Every supplied word must belong to the outside record.
Conversely this inclusion proves uncolourability. The words
with prefix 111 can never give F a selection.

For fixed axis bits the outside record is downward closed in
the free bits. Turning a zero into a one lets a successful
selection drop the corresponding endpoints. None is an axis
and each belongs to just one pair. This also holds if we
temporarily split free labels into separate slots, one per
matched edge disjoint from F, before fixing which coincide.

## 2. A short repair needs at least three losses

In any colouring of R missing an axis blocker **at least three
members of S are lost**, where lost means given zero. In fact
at least three labels are lost.

Suppose only one or two labels are lost and take an axis f
whose blocker s is lost. We need to hit only the matched
edges with those one or two normals, as well as F. Choose f.
If it is in a pair, prescribe this choice in that pair.
Otherwise it cannot hit a leaf at s. In the plane s⊥ that
leaf would have its own perpendicular partner in the pair.
At the other normal f can hit at most one leaf, so there is
at most one prescription. In the first case, a hit by f on
the other star is already included among the ordinary
contacts of its prescribed pair.

The contacts between the two stars form a matching of leaves.
The corresponding graph on pairs is a union of paths and
cycles, in which any one prescription works by
[056br §1](../base-types/056br-two-stars.md). One star by
itself is easier. Thus the active edges can all be met.
If f is paired its contacts to other axes in pairs are already
respected. If f is outside the pairs, any such contact has
just been counted. This gives a colouring, proving the claim.

## 3. Generating the O records

As in 064c generate connected square-free graphs of minimum
degree two, keeping those with a single triangle F. Enumerate
matchings covering every non-axis vertex and using no edge of
F. Use one initial label for each axis with its mate if any
and one for each other edge. Try independent choices by
fixing an allowed axis and choosing one endpoint at each
remaining active pair.

There is no selection when all these labels are zero, by
064c §1. Also each label must occur at one in a failed
word by §1 above. To check a particular free label at one
it suffices to try it alone among the free labels, by
downward closure. Then compute the entire failure record.

| m | Graphs | Unique triangle | Matchings | All zero fails | Each slot can occur |
|---:|---:|---:|---:|---:|---:|
| 13 | 199,507 | 27,332 | 113,055 | 27,267 | 464 |
| 14 | 2,090,509 | 226,668 | 1,124,024 | 306,227 | 7,350 |

Try all partitions of the slots, keeping the three axis
blockers different. Endpoints of two slots merged must be
at graph distance at least three from one another, by 064c
§2. Compress to words respecting the partition and check
again for a one at each label. Use the sign equations of
064c §3 on O with its actual distinct labels added, imposing
positive dot signs on the labels. For each triangle impose
also that a determinant sign is unchanged by cyclic permutation.

Store the remaining records, including all permutations of
the three axis blockers and, independently, all permutations
of the other labels. The last three columns of the table
give minima over records. They are used only to accelerate
the comparison with R.

* W counts unordered pairs of labels never both at one.
* I counts implications from a label at one to a **different**
  axis blocker at one.
* D counts labels implying at least two other axis blockers.

| m | q | Labels | Partitions after signs | Different permuted records | W | I | D |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 13 | 5 | 7 | 151 | 2,934 | 5 | 5 | 1 |
| 13 | 5 | 8 | 247 | 38,430 | 4 | 5 | 1 |
| 13 | 6 | 6 | 43 | 90 | 7 | 2 | 1 |
| 13 | 6 | 7 | 150 | 2,358 | 10 | 4 | 1 |
| 14 | 6 | 6 | 25 | 252 | 7 | 4 | 1 |
| 14 | 6 | 7 | 3,784 | 41,202 | 5 | 3 | 1 |
| 14 | 6 | 8 | 5,756 | 579,630 | 4 | 2 | 0 |
| 14 | 7 | 6 | 33 | 241 | 9 | 0 | 0 |
| 14 | 7 | 7 | 676 | 28,783 | 7 | 0 | 0 |

For example, at m = 13 some label at one forces two other
axis blockers to one in **R alone**. In the missing case 111
this is automatic.


## 4. Generating R

Let J be the union of the k bases entirely in R. Then
k+q+1 = T and k ≥ 3 since each axis blocker occurs in its
own basis of R by 064 §2. Every ray of R outside J belongs
to S and is a free label. Indeed it must occur in a basis
and therefore has to be a normal of a matched edge. Thus
there are at most five such rays.

Use [051g](../connectivity/051g-low-degree-mates.md) to
generate every square-free triangle-covered graph J through
order 30−m. This step uses the graph generator only. Try
every colouring of J as S ∩ J. Choose three of its selected
vertices as axis blockers. Since S is independent, a new
vertex in R−J can only have neighbours in J−S within R.
Such a neighbourhood can be any set with pairwise distances
at least three in J. At distance one a new triangle would
result, and at distance two a square. Two new vertices may
share at most one neighbour. Try multisets of these
neighbourhoods within the order and label bounds.

Use these tests during generation.

* Every vertex of J−S still of degree two must acquire a
  neighbour in R. It cannot have any in O.
* In each colouring of J losing any axis blocker, select
  every new vertex whose neighbourhood misses this colouring.
  Enforce §2. For instance, losing just one in S ∩ J requires
  that at least two of the appended neighbourhoods meet
  this colouring. The axis blockers themselves belong to J.
  A candidate causing a shortfall even with all remaining
  places in R is impossible.
* Every selected vertex of J still of degree two and every
  appended vertex must be a label. Try all completions of
  this list to a set of labels including the axis blockers.
  The bound k+q ≤ 13 is used for each comparison.

In comparing with the outside records, it suffices to keep
just the maximal extension of each colouring to R−J, as
described in the second test. Removing any further new
vertices from the selection can only drop free bits. Count
W,I,D over **all** of S on these extended colourings with
the 111 case omitted. Their totals must be at least the
minima in the table for the relevant q and label count,
since restricting to fewer words preserves every prohibition
and implication. Each member of S must also occur somewhere,
by §1. The checker then requires actual inclusion in a
single outside record. For speed it starts with the supplied
word belonging to fewest outside records.

## 5. Joining the two sides

Retain the assignments of R, S, the three axis blockers,
q and the set of free labels passing the comparison. Test
the sign equations on H with S positive. For every survivor
recompute the full projection of R, now including all
nonmaximal extensions, and try every permutation of the
two groups of labels against the original O records.
For each join independently check the basis count and
uncolourability. Finally use the same sign equations on
the entire graph, with S positive.

| m | Graphs J | After degree and loss tests | After comparison | After H signs | Joins | Pass full signs |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | 5,783,223 | 222,338,489 | 5,853 | 80 | 320 | 0 |
| 14 | 551,519 | 11,178,059 | 223 | 8 | 30 | 0 |

Counts after the loss tests include choices of S, axis
blockers and appended neighbourhoods. The next two columns
also include q and the free label set. Joins count labelled
maps with repetitions. There is no need to test whether S
really generates all of R, since even this relaxation leaves
nothing.

## 6. Reproduction

Run in this directory with Python 3.10 or later, nauty geng
and a C++20 compiler, keeping assertions enabled.

    python3 -B join.py --geng /path/to/geng

The [driver](join.py) builds [component.cpp](component.cpp)
and [inside.cpp](inside.cpp) as well as the existing
[covered graph generator](../connectivity/low_degree_mates.cpp).
Use `--compiler clang++` to change compilers. An optional
`--cores` accepts the graph generator's output with
`--list 17`. The driver uses [remainder.py](remainder.py)
for the graph6 reader, signs and final colouring tests.
