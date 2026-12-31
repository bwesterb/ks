# Integral incidence rank through 31 real rays

**Theorem, computer-assisted.** On at most 31 distinct
real rays in dimension three, take any list of distinct
geometric bases. Write A for its basis-by-ray incidence
matrix. Then

    rank over Fₚ = rank over ℝ       for every odd prime p.

There is just one possible nonunit nonzero invariant
factor in the Smith normal form of A. It is a single 2
and occurs precisely for the twenty dodecahedral bases
on thirty rays, possibly with an unused ray.

In particular for every KS system through 31 rays the
basis matrix has an **integer right inverse**. Any
prescribed integer basis totals admit simultaneous
integer ray values, which may have either sign.

## 1. Reduction to finite profiles

By the minor criterion the rank over a prime field
does not exceed the real rank. The case p = 3 is
[057zzav](057zzav-ternary-rank.md). If equality fails
at p ≥ 5, take a real row basis and in it a dependence
modulo p. Restrict to the nonzero terms. This gives
t real independent bases covering n ≤ 31 rays, with
each coefficient nonzero modulo p.

Use [057zzav §§1–3](057zzav-ternary-rank.md). Every ray
occurs two through five times, with counts m,h,k,l
respectively. Call the latter three types high and put

    H = h+k+l,     W = 3h+4k+5l,      E = h+2k+3l.

Thus n = m+H and 3t = 2m+W. At each ray x of multiplicity
r(x), write s(x) = r(x)−2 and d(x) for the sum of s over
its mates in the bases. Write C for the sum of s(x)s(y)
over unordered mate pairs. We have

    t ≤ n−5,                        H ≤ E = 3t−2n ≤ 16,
    n ≥ 1+6r(x)+2d(x),
    max(0,W−t,2W−3t) ≤ C ≤ (n−15)E/6 − h−4k−9l.

Moreover [057zzaw §4](057zzaw-sparse-frame-identities.md)
gives

    4h + 6k + 9l ≥ 36,

with strict inequality when h and k are both positive.
Hence H ≥ 4 and E ≥ 9. The projection inequality of
057zzav can therefore be taken strict at every high ray,

    t > 5r(x)+2d(x).

Indeed equality would leave all the rays besides x and
its mates as ordinary further pair endpoints. Thus
d(x) = E−s(x) ≥ 11−r(x), giving t ≥ 3r(x)+22 > 26.

## 2. Ordering the high rays

The [checker](odd_rank.cpp) uses the [same graph on bases](frame_profile.hpp)
as 057zzav. Each ray installs its whole clique, always
on vertices at current pairwise distance at least four
or disconnected. That distance restriction, the use of
one representative for isolated vertices and the slot
bookkeeping are justified in 057zzav §3.

Install the high rays first in decreasing multiplicity.
At each step retain only placements where the **last**
installed ray minimises the following pair lexicographically
among those of its multiplicity in the current prefix,

    ( d(x),   Σ d(y) over high mates y of x ).

Here d uses the installed high rays. Every admissible
pattern has such an order. Delete a minimiser among
the rays of smallest multiplicity, repeat to exhaustion,
then reverse the deletion order.

The partial d and C increase weakly, so §1 gives cuts
on each prefix. Two further bounds in the code are
as follows.

* Suppose R high slots remain to be filled. Let f and
  g count bases with at least three, respectively at
  least two, free slots. The further cost in C is at
  least max(0,R−f)+max(0,R−f−g). Each new high ray
  contributes at least one per already placed ray at
  a basis. There are at most f slots of cost zero
  and at most f+g slots of cost below two.
* When only threefold rays remain, let a ≥ 2 count
  the threefold rays already placed and V be their
  sum of d. If the next threefold ray adds y to C,
  it has d = y on insertion. The new sum V′ is at
  most V+2y, since the increments to old threefold
  rays sum to at most y. Also V′ ≥ (a+1)y by the
  chosen order. So y ≤ floor(V/(a−1)). Iterating
  these upper bounds on C and V must still allow
  the lower bound on C from §1.

Every basis must also have at least as many available
partners as remaining slots. Use only partners that
still have a free slot and pass the distance restriction.

Repeated high-ray patterns can be recognised by the
graph on installed high rays joining mates, with
multiplicities marked. Indeed any triangle must be
the three rays of a single basis by unique completion.
Edges outside triangles give bases with two high rays.
The other bases through each high ray and the number
of unused bases are then determined. This argument
applies to the installed rays of a prefix. Fivefold
rays are isolated by the bound on n in §1, so the
checker omits them at each fixed depth and marks
fourfold vertices by loops. The relabelled adjacency
rows fit in 16 bits each. Clearing a cache only allows
duplicate work.

## 3. Completing ordinary edges and testing every prime

After the high rays are placed, each twofold ray gives
an edge between bases. Fill all slots of one deficient
basis at a time in every way. As in 057zzav retain
only one copy of any identical relabelled basis graph
when using a cache.

On ordinary edges the two nonzero coefficients must
be opposite. Thus their graph is bipartite, including
isolated vertices as components. During insertion,
maintain the two sides at every component. No threefold
ray can have vertices on both sides of one component,
since two terms would cancel. It cannot have all three
on one side since p ≥ 5.

At completion take one variable per component. Within
a component every basis coefficient is that variable
up to its side sign. This works over ℝ and over Fₚ.
The remaining homogeneous equations are given by
an H by c matrix D on c components, with entries

    Dₓⱼ = signed number of occurrences of high ray x
           in component j.

Thus D has full column rank over ℝ, but loses rank
modulo p. No row can have only one nonzero entry
with absolute value one through four.

We can also require c ≤ H−3. Indeed each column of
D gives a relation on the high traceless projectors
Pₓ−I/3 by summing signed basis identities. These
projectors span at least three dimensions. Among H ≥ 4
rays choose three that do not form a basis. A relation
on their traceless projectors would express a scalar
multiple of I as a nontrivial sum of their ordinary
projectors. A zero scalar is impossible by rank after
separating signs. A nonzero scalar requires all three
coefficients of the same sign as the scalar, forcing
a basis by rescaling the three columns.

For each remaining D find a nonzero maximal minor by
fraction-free elimination, rejecting if none exists.
Only its prime divisors can lower the rank. Test each
one above three by modular elimination and send the
graph to [057zzaj](../path-signs/057zzaj-signs-and-rank.md)
if at least one rank drops.

For clarity, the exact elimination step on the trailing
matrix, with row swaps to obtain a nonzero pivot, is

    b′ᵢᵤ = (bᵢᵤ bⱼⱼ − bᵢⱼ bⱼᵤ) / d,

where d is the preceding pivot, initially one. The
entries are signed bordered minors by the two-row
determinant identity. Equivalently take a Schur
complement in the preceding pivot block and expand the
next two-by-two determinant. Every row of D has sum of
absolute values at most five, so every minor has
absolute value at most 5¹³ by Hadamard, since c ≤ 13.
The code stores them in signed 64-bit integers with
128-bit intermediate products.

## 4. Integral consequences

By [057zzau](057zzau-all-even-patterns.md), binary
and real rank are equal except in the dodecahedral
case. The rank over each prime counts the nonzero
Smith factors coprime to that prime. Thus outside
that case every nonzero factor equals one.

On the dodecahedron A is the unoriented vertex-edge
incidence matrix of a connected graph with an odd cycle.
Take the edges of an odd cycle and enough tree edges
to attach every other vertex. The corresponding maximal
minor has absolute value two. Expand away the leaves
and use the two contributing permutations on the odd
cycle. Together with the binary deficiency one this
gives exactly the claimed factor. The dodecahedron
allows no other basis through order 31 by 057zzau.

Finally [057zzaq](057zzaq-full-binary-rank.md) gives
full binary row rank for KS systems through 31 rays.
Smith reduction now supplies an integer right inverse.

## 5. Reproduction

Run in this directory with assertions enabled.

```sh
g++ -std=c++20 -O3 odd_rank.cpp -o /tmp/odd-rank
g++ -std=c++20 -O3 ../path-signs/sign_rank.cpp -o /tmp/odd-paths
set -o pipefail
/tmp/odd-rank 2> /tmp/odd-counts | /tmp/odd-paths > /tmp/odd-open
wc -l /tmp/odd-open
```

The check took about 39 CPU minutes with local optimisation.
To split it the generator accepts two arguments specifying
an inclusive range on 100n+h. The verification used the
ranges [1,3107], single values 3108 through 3114, and
[3115,3199]. Setting the environment variable `TRACE`
adds progress lines on the diagnostic stream.

Each completed profile reports n,t,h,k,l followed by
the number of starts for the ordinary edges, search
nodes on those edges, complete lists, minor tests, and
graphs sent to the path equations. Repeated isomorphic
lists are allowed.

| n | Profiles | Starts | Nodes | Complete lists | Minor tests | Graphs |
|---:|---:|---:|---:|---:|---:|---:|
| 27 | 1 | 31 | 81,140 | 430 | 430 | 0 |
| 28 | 2 | 888 | 924,126 | 5,309 | 5,309 | 2 |
| 29 | 12 | 5,966 | 8,546,182 | 122,402 | 122,391 | 4 |
| 30 | 16 | 348,836 | 524,054,579 | 5,061,731 | 5,061,141 | 1,021 |
| 31 | 31 | 6,952,849 | 9,200,717,605 | 118,773,995 | 118,135,322 | 11,478 |
| Total | 62 | 7,308,570 | 9,734,323,632 | 123,963,867 | 123,324,593 | 12,505 |

There are no lower-order profiles. All 12,505 graphs
fail the initial affine binary path identities, leaving
zero lines in `/tmp/odd-open`.
