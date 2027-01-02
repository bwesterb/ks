# A lower bound of 27 from base graphs and active rays

**Theorem, computer-assisted.** Every finite uncolourable family
of distinct real rays in dimension three has at least **27 rays**.
Here and throughout one chooses at most one ray of each perpendicular
pair and exactly one ray of each required orthogonal triple.

This is a route to part of the known lower bound of 29. It uses no
previous enumeration result at order 26, no library of forbidden
graphs for the solver, and no archived incidence data. The flat
case reuses the extra-pair solver of the enumeration project.
There is no claim of independent verification of that solver.

## 1. Why threefold rays can be placed last

Impose all geometric bases and pairs and pass to a ray-critical
subset. Use [048f](048f-twenty-five-rays.md) for lower orders.
Assume N = 26. Every ray belongs to a basis. Write T for the number
of bases, r for multiplicity, and d for degree in the graph of all
perpendicularities.

* T ≥ 13 by [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
* 3 ≤ d ≤ 6 by criticality and
  [030e](../active-extension/030e-nineteen-companions.md).
  In particular r ≤ 3. Call the three types private, ordinary
  and high in order of increasing r.
* The sum of the degrees on a basis is at most 14 and that on an
  extra perpendicular pair at most 11 by
  [047f](../interior/047f-fourteen-interiors.md).
  Thus **high rays are mutually nonperpendicular**, since each
  has degree six.

At a high ray X all six neighbours are in its three bases. There
are exactly nineteen active rays outside X and its perpendicular
plane. When X is chosen, a basis off X which contains a neighbour
of X requires one of its two active rays. These pairs all span X.
Each comes from an ordinary neighbour and each such neighbour
yields only one. Two neighbours in one basis off X would force
its third member to be X.

The requirements on the active rays cannot have an independent
transversal, as it would extend with X chosen and all six neighbours
zero. By [030i](../active-extension/030i-twelve-at-any-order.md)
even a minimal sublist of pairs, keeping all active triples,
has at least five pairs and at least twelve contexts in total.
Hence **T ≥ 15 and at least five neighbours of every high ray
are ordinary**.

Let h be the number of high rays. There are s = 3T−26−2h ordinary
and p = 52−3T+h private rays. Since no two high rays can share a
basis, 5h ≤ 2s and 3h ≤ T. Thus

    9h ≤ 6T−52 ≤ 52+2h.

First h ≤ 7, so T ≤ 19 from p ≥ 0, and now h ≤ 6.

Form a graph H on T vertices, one for each basis. Each ordinary
ray gives an edge between its two bases. This graph has maximum
degree three and girth at least five. In fact no two bases share
a pair. Three distinct edge rays on a triangle would be pairwise
perpendicular, forcing all three bases to be the same. Four on a
square would contradict uniqueness of the common perpendicular.
In addition to H we need only **disjoint triples of vertices**,
one triple for each high ray, and the remaining slots are private.

## 2. Flat case

Here 13 ≤ T ≤ 17, H has 3T−26 edges, and no triples have to be
placed. For a ray x let z count its ordinary mates in the bases
through x. An extra pair is one belonging to no basis.

* A private ray with z ≤ 1 needs two extra neighbours. Otherwise
  delete all private slots in its basis. At most 24 rays remain.
  Assign the possible sole extra neighbour zero by
  [093](../forced-one/093-two-wings-at-twenty-four.md), or colour
  freely if none. If the basis is unhit, select x. Otherwise
  make all deleted rays zero.
* An ordinary ray with z = 0 needs two extra neighbours by the
  same argument, deleting it and all four mates and then selecting
  it. At z = 1 it needs an extra neighbour by
  [046f §1](../winner-backup/046f-both-mates-and-high-rays.md).

Search for extra pairs blocking every independent transversal of
H's bases. Use [032f](../flat-cost/032f-two-angles-during-search.md),
mode 1, with the clauses above, preserving all bases and excluding
new triangles and squares. The local pair rules of the solver
require five bases avoiding every neighbour of one specified
ray, and four avoiding every neighbour of both ends of an extra
pair. The first follows from the bound of six in
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
For the second use the four octants as in
[056aw](../base-types/056aw-six-alternating-paths.md). No upper degree or degree-sum bounds
are needed here. After emitting a graph the solver may skip further
supergraphs of it. Rule out each of these graphs, including every
supergraph, with the depth-one test of
[squared_intervals.hpp](../squared_intervals.hpp). The test uses
only edges that are present.

| T | Graphs H | Solver conflicts | Graphs passed to intervals | Unresolved |
|---:|---:|---:|---:|---:|
| 13 | 1,962 | 30,924,852 | 0 | 0 |
| 14 | 7,926 | 14,758,194 | 64 | 0 |
| 15 | 16,182 | 3,389,858 | 155 | 0 |
| 16 | 10,984 | 162,571 | 784 | 0 |
| 17 | 972 | 14,711 | 467 | 0 |
| All | 38,026 | 49,250,186 | 1,470 | 0 |

## 3. One or more high rays

Start with H having 3T−26−2h edges. Place each triple for a high ray
on vertices of degrees 1,2,2 or 2,2,2 by §1. Add its three clique
edges before placing the next triple. At insertion its three vertices
must have pairwise distance at least four, including infinite distance.
Indeed a shortest path does not use two consecutive edges of any
previous clique. A shorter path closed by the new high ray would
repeat a pair, collapse a triangle or give a square as in §1.
Order triples by least vertex. No quotient by stabilisers is needed.

Assign each ray the provisional degree max(3,2r). An ordinary ray
at a basis of provisional degree sum 14 is fixed at degree four.
All three rays in such a basis have no extra neighbours, since
the only possibility here is one high and two ordinary rays.
Reject a fixed ordinary ray y whose other basis has two private
mates. Indeed delete y and those two mates. On the 23 remaining
rays we can give both perpendicular mates in the first basis zero
by [093](../forced-one/093-two-wings-at-twenty-four.md), then
restore y at one. This argument uses the sharp cost of **two
perpendicular zeros**.

For the other tests use only the upper bound six on degrees and
fourteen on basis sums, reserving degree three even at unfinished
private rays. First try to colour while forbidding every individually
possible extra pair simultaneously. Next branch on a transversal
still available, adding in turn a possible extra pair within it.
A pair needs endpoints at distance at least four, since the list of
bases is complete. Forbid earlier alternatives in later branches.
If no transversal remains, use the same interval test as in §2.
It is also safe to test an ancestor after two more leaves below it.
The last two columns count visits, including repeated graphs.

| T | Graphs H with admissible h | Triple placements | After fixed-ray check | After first colouring | Branch nodes | Leaves |
|---:|---:|---:|---:|---:|---:|---:|
| 15 | 51,038 | 357,479 | 201,682 | 199,777 | 120,237,144 | 211,767 |
| 16 | 247,149 | 1,493,403 | 1,159,823 | 866,906 | 42,319,580 | 244,421 |
| 17 | 1,027,105 | 2,378,700 | 2,247,838 | 926,165 | 6,517,405 | 182,217 |
| 18 | 4,229,339 | 535,558 | 534,391 | 40,390 | 106,549 | 14,435 |
| 19 | 5,704,945 | 7,662 | 7,662 | 467 | 467 | 467 |

All leaves fail. At T = 19 every case needing the branching
routine had no transversal already at the root.

## 4. Replay

From this directory use Bash, Python with assertions, C++20 and
nauty geng. Set PREFIX to the install prefix of nauty and CaDiCaL
as for [032g](../flat-cost/032g-which-pairs-to-try.md). Use
a fresh work directory. The flat driver [degree26.py](degree26.py)
installs [these clauses](degree26.inc) in place of the order-29
ones and checks the output with [degree_check.cpp](degree_check.cpp).
The high case uses just [hubs26.cpp](hubs26.cpp) and the interval
header. Graph order, labelling and solver versions can affect the
search counts.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/degree26.XXXXXXXX")
python3 -B degree26.py "$w/flat" "$PREFIX" geng
g++ -std=c++20 -O3 -I.. hubs26.cpp -o "$w/hubs"
for t in 15 16 17 18 19
do
    hmin=$((3*t-52))
    if ((hmin<1)); then hmin=1; fi
    hmax=$(((6*t-52)/9))
    lo=$((3*t-26-2*hmax))
    hi=$((3*t-26-2*hmin))
    geng -qtfD3 "$t" "$lo:$hi" | "$w/hubs" > "$w/left$t"
    test ! -s "$w/left$t"
done
~~~

For each h the high checker prints T, h, count in range, count
with enough vertices of degrees one and two, placements, after
fixed rays, after first colouring, unresolved, nodes, leaves and
ancestor tests. The graph generator also supplies intermediate
edge counts of the wrong parity, discarded on input.
