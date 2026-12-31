# Ten geometric bases on 25 rays cannot force two ones

**Theorem, computer-assisted.** On at most 25 distinct
real rays in dimension three with all perpendicularities
and at most ten geometric bases, at most **one ray can be
forced to one**. For any two specified rays there is a
colouring giving at least one of them zero.

This improves [057zzac](057zzac-ten-bases-three-centres.md)
from three to two specified rays. The extra room for
contacts after reducing the number of specified rays is
offset by a limit on the neighbours of the two forced
rays and a requirement on every slot outside their wings.

## 1. Two centres and six remaining bases

Assume p and q are forced to one. As in 057zzac §2
and [057zzaa §4](057zzaa-five-bowties.md) there are
exactly 25 rays, all covered, and ten bases. Both p and
q occur twice. They are nonorthogonal since ten bases
admit a colouring. Each centre has two bases called
wings and four private mates in them. Every other
perpendicular neighbour of either centre is also
private. Call a perpendicularity outside a basis an
extra edge. Each centre has exactly two extra edges
by 057zzac §1.

The six remaining bases cover the remaining 15 rays R.
There are three excess occurrences. This gives seven
cases, numbered as in the checker.

* Case 0 has one fourfold ray and two isolated bases.
* Cases 1 and 2 have one threefold ray and one ordinary
  ray occurring twice. In case 1 they have no basis in
  common and in case 2 they share a basis.
* In cases 3 to 6 the three repeated rays are ordinary.
  Join bases meeting at one of them. Ignoring isolated
  bases the graph consists of three independent edges,
  a path of two edges and a separate edge, a path of
  three edges, or a star of three edges. A triangle
  would force the three intersection rays into one
  basis by uniqueness of the common perpendicular.

We retain even case 0, already excluded by
[056bp7](../base-types/056bp7-the-other-repeated-rays.md).
All repeated rays are selectable, by
[027c](../zero-arcs/027c-nine-required.md) on the at
most eight bases away from such a ray.

## 2. Two requirements at the wings

Write r(x) for the number of bases containing x. Each
neighbour of either centre has degree at most six by
[037](../prescribed/037-horizontal-choice.md).
At each wing mate the sum of r over extra neighbours
is at most five, with each summand at most two,
as in 057zzac §2.

For each extra neighbour y of p require

    Σ_{z perpendicular to y} (r(z) − [y,z in a common basis]) ≤ 4.    (1)

Indeed at p there are six untouched bases, those
disjoint from p and its perpendicular neighbours. The
two extra neighbours of p occur in two different bases,
and each is unpaired in the plane perpendicular to p.
In the sum, p accounts for two. Every remaining term
counts occurrences in untouched bases. For z distinct
from p, any basis containing z but not y has no member
w perpendicular to p. Otherwise z and p are common
perpendiculars of y,w, or z itself is perpendicular
to p, making a basis with p,y. Also two neighbours of
y cannot be in one untouched basis by uniqueness of
completion. The remaining terms therefore total at
most two by [051l](../connectivity/051l-quadrant-switches.md).
The same bound holds at q.

For each of the eight bases B away from p, every slot
x of B needs a perpendicular neighbour in a basis
disjoint from B among those eight. This is the blocker
observation of 056bp7 §1. It continues to hold if we
thin extra edges while preserving that p is forced.
To see this, omit B and one wing, prescribing one of
that wing's mates at one by 027c. Choose the mate so
neither it nor the selected mate in the other wing
conflicts with x. Indeed at most one of the four mates
is perpendicular to x, so omit the wing containing
that one if needed. Restore the omitted wing. B must
be missed. Try selecting x and erasing conflicts. A
selected conflict z in the eight bases cannot belong
to B. Any such basis through z that meets B must
contain x, since meeting B at a different slot would
put z in B by uniqueness of the common perpendicular.
Erasing the conflicts thus works unless there is a
blocker.

Apply the observation at both p and q. Each wing mate
needs a neighbour in R. Call a member x of R needy if
at some occurrence it lacks a blocker among the six
bases on R. It needs a neighbour among p and its four
mates, and likewise at q.

## 3. Generating R and the edges at p and q

The [checker](two_ordinary.cpp) grows all extra edges
on R using graph keys and strict projection tests from
[051k](../connectivity/051k-degree-four.md). At each
node it considers the current graph as the full graph
on R, then also tries each further edge at distance
at least four. Shorter distances would give an unlisted
triangle or a square.

At most one edge joins a centre to a mate of the
other, by uniqueness of the common perpendicular of
p,q. Thus either there is none (d = 0), or up to
symmetry q is perpendicular to mate 16 of p (d = 1).
Mark private sets X,Y in R of sizes 2 and 2−d for
the extra neighbours of p and q. Within either set
two members must be nonadjacent without a common
neighbour. The sets are distinct and in case d = 1
disjoint. Enforce (1) on edges so far, counting two
for each newly marked centre adjacency.

Let U be R minus X, the neighbours of X within R,
and all rays occurring three or more times. By the
square exclusion, triangle exclusion and §2 each
mate of p must have a neighbour in U. These neighbours
are distinct by uniqueness of the common perpendicular
with p. Thus U has size at least four, and all needy
rays lie in X or U. Define V in the same manner for q.

Enumerate independent selections meeting the six bases
in R. Those avoiding both X and Y must exist and
collectively select every repeated ray in R, by §1.
Each selection avoiding Y must use at least 2−d
members of U. Otherwise we could select q, omit p
and take an available mate from each wing of p.
Indeed each selected ray other than q blocks at
most one mate and must be in U to do so. Similarly
a selection avoiding X must use at least two members
of V. Check also for squares, unintended triangles
and strict projection contradictions.

## 4. Completing the contacts

First select q and omit p. For every R selection
avoiding Y try each still compatible mate in each
wing of p. To prevent a resulting colouring we need
a new edge from one of those mates to a selected
member of R. Branch on the shortest list of options,
banning earlier alternatives of that list within this
stage. At each step enforce the degree and extra
multiplicity bounds of §2 on the mate.

When these rows are all blocked, apply strict projections
and do the same with p selected and q omitted. Neither
stage invalidates any of the rows of the other. We can
therefore take a minimal subset of the actual edges for
each stage and defer all remaining edges. Each such
minimal subset is reached by following the first option
in it at each branch.

At the end of each stage we may order the two masks of
R contacts in each wing and then the two pairs of masks.
When q contacts mate 16 the ordering at p applies only
to the other wing. These permutations preserve the
problem before the stage and take minimal subsets to
minimal subsets. The checker has also been run without
this ordering.

Finally omit both centres. Enumerate the surviving
selections of one mate per wing together with a
selection in R. Take a minimal further edge set
blocking these rows. Each needed edge has both ends
together in some surviving row until added, and goes
from a mate to R or to an opposite centre's mate.
When rows remain, branch on the shortest list among
them and the outstanding blocker requirements of §2.
Check upper bounds and strict projections throughout,
then apply squared-cosine interval tests at depths
1, 8 and 34 to each completed cover.

## 5. Reproduction

From this directory use C++20 with assertions enabled.
A warning from the renamed entry point is harmless.

    g++ -std=c++20 -O3 -march=native two_ordinary.cpp -o /tmp/two-ordinary
    /tmp/two-ordinary

There are 35,659 graphs on R after strict projection
tests, 765,632 pairs of marks considered, and 259,918
starts of the solver in §4. The table gives total
counts over all seven cases. Add `-DNO_SYMMETRY`
when compiling to reproduce the second row.

| Order masks | Single omission nodes | Double omission starts | Double omission nodes | Intervals | Left |
|---|---:|---:|---:|---:|---:|
| yes | 27872173 | 419319 | 428768 | 92 | 0 |
| no | 50510052 | 6795421 | 6940593 | 1508 | 0 |

These runs took about seven and twenty CPU seconds
respectively.
