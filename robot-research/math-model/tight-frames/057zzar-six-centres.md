# Six threefold rays in separate bases on 30 rays

**Theorem, computer-assisted.** There is no list of
22 distinct real orthogonal triples on 30 distinct rays
in dimension three with the following multiplicities.

* Six rays occur three times each. No listed triple
  contains two of these six centres.
* The other 24 rays each occur twice.

Unlisted triples and further perpendicular pairs are
allowed without restriction. This includes the directed
octahedron of [057zzak](057zzak-directed-octahedron.md),
which has a separate hand proof.

## 1. A graph with ten vertices

There are eighteen bases through centres and four bases
without centres. Call the latter loose. Make a vertex per
centre and per loose basis. Each ordinary ray gives an
edge between the two vertices corresponding to the bases
containing it.

This is a simple graph. Two appearances through one
centre would force the same completing third ray. Two
common neighbours of different centres cannot occur,
by uniqueness of the common normal. Two edges between
a centre and a loose basis would make the centre the
third member of that basis. Two edges between loose
bases would make the bases coincide.

The graph has degrees six at the centres and three at the
loose vertices. It cannot have a triangle with one centre
and two loose vertices. Indeed the two rays on the edges
at the centre would both be perpendicular to the centre
and to the ray shared by the two loose bases.

Let L be the graph induced on the loose vertices, with
t edges. The degree sums give

    centre–loose edges = 12−2t,
    centre–centre edges = 12+t.

Thus 0 ≤ t ≤ 3. On the six centres the missing edges
give a graph K of size 3−t. The loose neighbours of
a centre x form an independent set in L of size
1 + degree in K at x.

The [first checker](six_shapes.py) constructs K and L
up to permutations. Choose those independent sets to
complete the loose degrees and discard duplicates by
the permutations preserving K and L. The counts for
t = 0,1,2,3 are 39,23,9,3 respectively.

## 2. Completing the bases

The [second checker](six_pairings.cpp) makes the ray
graph of known perpendicularities. Initially each of
the four loose bases supplies a triangle, and each
centre has six ordinary neighbours. In every possible
way partition these six neighbours at each centre
into pairs and join the members of each pair. A square
at any stage is impossible by the common-normal rule.

Across 25,467,901 nodes the search gives 5,367,655
square-free lists before any quotient by symmetries
of the pairings. Of these 131,804 are already uncolourable
on just the specified constraints. This last number is
diagnostic only. Every list goes through
[057zzaj](../path-signs/057zzaj-signs-and-rank.md),
with the following disjoint exclusions.

| First exclusion | Lists |
|---|---:|
| Binary sign consistency | 5,367,597 |
| Edge against basis signs | 12 |
| Full rank modulo five | 40 |
| Kernel lift | 6 |
| Unresolved | 0 |

## Reproduction

From this directory use Python with the standard library
and C++20 with assertions enabled.

    g++ -std=c++20 -O3 six_pairings.cpp -o /tmp/six-pairings
    g++ -std=c++20 -O3 ../path-signs/sign_rank.cpp -o /tmp/even-rank
    python3 -B six_shapes.py | /tmp/six-pairings | /tmp/even-rank

The counts include repeated isomorphic pairings. The last
step leaves standard output empty.
