# The ordinary rays around an isolated threefold ray must split

**Theorem, computer-assisted.** Suppose a ray-critical uncolourable
family of 29 distinct real rays in dimension three has exactly twelve
geometric bases. Impose all geometric perpendicularities and bases.
Let X occur three times and have only private neighbours. A private
ray occurs once and an ordinary ray twice.

There are five ordinary rays. **Their graph of common bases is
disconnected.** Equivalently, on the nine bases away from X, join
two bases when they share an ordinary ray. At least two connected
components contain edges. In particular at most two of these nine
bases are loose, meaning that all three of their rays are private.

Indeed if at least two components have edges, no cycle can occur,
since a cycle needs at least five edges. A forest with five edges
in at least two nontrivial components uses at least seven vertices
there.

The proof below excludes all five connected shapes directly from
the obligation to meet the nine bases with X prescribed at one,
using the local degree restrictions around X. It needs no estimate
on the total number E of extra perpendicular pairs. In particular
it extends the pentagon and double-star exclusions at E = 26 in
[056ba](056ba-isolated-threefold.md) to all E.

## 1. Reduction

Use [056v](056v-two-nonorthogonal-high-stars.md) for uniqueness of
the threefold ray, together with the multiplicity bound there.
A ray in no basis would be removable. Thus the five ordinary rays
follow from counting occurrences. The number b of extra neighbours
of X, private rays in the set P, is two or three by
[056y §5](056y-the-cost-of-a-common-mate.md).

Assume all ordinary rays are in one connected component of the
graph on the nine bases. We call this component the core. It is
subcubic of girth at least five. There are exactly five possibilities.
The labels in the second column give the sorted ordinary codes of
[056ba §1](056ba-isolated-threefold.md), recording the counts of
ordinary mates in the two bases of each ordinary ray.

| Type | Codes | Core bases | Loose bases |
|---:|:---|---:|---:|
| 0 | 11 11 11 11 11 | 5 | 4 |
| 1 | 20 20 20 20 22 | 6 | 3 |
| 2 | 10 11 20 20 21 | 6 | 3 |
| 3 | 10 10 20 21 21 | 6 | 3 |
| 4 | 10 10 11 11 11 | 6 | 3 |

The only possible cycle is a pentagon. Among trees the number of
degree-three vertices is zero, one or two. With one such vertex
the three branch lengths are 1,1,3 or 1,2,2. With two such vertices
they are adjacent with two leaves each.

Apply the active reduction of 056ba §1. Keep X and the nine bases
away from X. The rays in these nine bases outside P are active.
Select an inclusion-minimal set F of extra pairs between active
rays that still precludes independent choices meeting every basis
exactly once while avoiding P. Every active private ray and every
ordinary ray of code i0 needs an edge in F. For active v put

    k_F(v) = number of ordinary mates + Σ_{uv in F} r(u),

where r counts bases. Then 056ba (1) gives

    k_F(v) ≤ 5−r(v)+[v has a mate in P],
    k_F(v)+k_F(u) ≤ 8 on every edge of F.

Each of these inequalities also holds for any partial set of
edges. This is the entire degree input to the search.

## 2. Canonical obstructions

[active_components.py](active_components.py) checks the core list
against [flat-data](../flat-data/check.py). It generates the
placements of P and the internal core edges of F as in 056ba §4.
The [checker](active_components.cpp) chooses the edges among the
loose bases, then the crossings needed to block every pair of
choices. As in 056ba §4, additions that would create a triangle or
square are impossible. The checker branches on a first crossing
for a presently compatible pair, applies the degree input in §1,
and finally requires a witness for each edge of F as the only
conflict. These steps apply for either three or four loose bases.

The further symmetry reduction below keeps the number of
realisability tests small even with no pressure bounds on E or
private degrees. It is useful independently of this particular
calculation.

### Recording the loose part

For each slot in a loose basis record the mask of loose bases
it contacts by an edge of F. Sort the three masks in each basis.
Up to permutations preserving which loose bases contain a member
of P, keep a least list of such records. Save **all** orders
attaining this list. Each edge between two loose bases is unique,
so the masks specify the graph up to permutation of the active
slots. Ties within a basis can occur only at the zero mask. A
member of P occupies a zero mask and has a specified slot in its
basis.

### Comparing the crossings

Compute the automorphisms of the labelled core preserving ordinary
and private types, membership in P, and the two kinds of adjacency
from bases and extra pairs in the core. Test all such permutations
by extending an injection one ray at a time. Preserving the basis
edges preserves the bases themselves since no additional triangle
is allowed.

For each loose slot record the mask of its neighbours in the core
by crossing edges in F. These are the crossing records. Within
each loose basis use the slot order by loose masks above, sorting
ties by crossing records. A member of P has both records zero.
Sorting ties including this slot preserves its effective position
at the front of the zero block.

Require slots unused by the loose edges to be ordered by crossing
record already in the original labelling. This is free since these
active slots were interchangeable throughout the generation of
the loose graph. Then take the least vector of crossing records
over all saved loose orders and all core automorphisms. Keep a
terminal graph only if its vector in the original order attains
that minimum. All comparisons are within the same choices of the
internal core and loose graphs. Every solution has at least one
representative, since the search on crossing edges was complete
before these final symmetry tests.

### Geometric check

Every retained graph must embed on distinct rays. Apply
[squared_intervals.hpp](../squared_intervals.hpp) to the graph
on X and the rays of the nine bases, using only the required
edges. Try a degree order at depth six, then the original labels
at depth 64 if necessary. A successful refutation in either
order suffices. Every graph is refuted.

## 3. Reproduction

Run in this directory with assertions enabled.

    g++ -std=c++17 -O3 -march=native active_components.cpp -o /tmp/active-components
    python3 -B active_components.py /tmp/active-components 29

Loose graphs are counted with repeats over core inputs. Nodes count
calls to the crossing search, including roots and immediate failures.
The last column counts graphs reaching the interval check.

| Type | b | Core inputs | Loose graphs | Nodes | Interval checks |
|---:|---:|---:|---:|---:|---:|
| 0 | 2 | 3 | 312 | 7267697 | 13884 |
| 0 | 3 | 3 | 349 | 13524518 | 53322 |
| 1 | 2 | 60 | 492 | 8038611 | 4688 |
| 1 | 3 | 72 | 620 | 14293406 | 18053 |
| 2 | 2 | 255 | 2038 | 25427671 | 42340 |
| 2 | 3 | 332 | 2900 | 74501971 | 229404 |
| 3 | 2 | 381 | 3154 | 10959812 | 23575 |
| 3 | 3 | 441 | 3930 | 28797495 | 163758 |
| 4 | 2 | 673 | 5558 | 40179730 | 102538 |
| 4 | 3 | 751 | 6802 | 85040615 | 456498 |
