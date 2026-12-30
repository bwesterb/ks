# How many loose bases can the geometry alone exclude?

A flat family has at most two required bases through each ray. Count
only rays in bases. Write T for the number of bases, n for the number
of rays and w = 3T−n for the number of shared rays. A loose base
contains no shared ray. The graph G has bases for vertices and shared
rays for edges. At each vertex fill its three places with the incident
edges and enough private rays.

**Classification for w ≤ 13.** Suppose G is simple, subcubic and has
girth at least five. There are exactly four minimal forbidden subgraphs
A–D below. If G contains one, it admits no realization by distinct real
rays, even allowing extra perpendicularities. Otherwise it admits a
realization in which **the only perpendicular pairs are the required
ones**. Such a realization can be chosen over ℚ(√11), over ℚ if w ≤ 11.
It can also be chosen with full row rank of the orthogonality Jacobian.

The four obstructions themselves are old. Their graphs on shared rays
contain respectively patterns 1, 52, 46, 1027 in the zero-based library
of Li and Ganesh used by the search. Compare the project’s
[Lean library](../../lean-unembeddable/Sines/Library/L0.lean) for
pattern 1. The proof here is independent of those refutations.
The result of the enumeration is **completeness** through thirteen
shared rays, including explicit placements on the positive side.

## Consequences for loose bases

The following upper bound on the number L of loose bases is sharp
for realizable flat families with the indicated w. It makes no claim
of sharpness for KS families.

| w | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| minimum T−L | 0 | 2 | 3 | 4 | 5 | 5 | 6 | 7 | 7 | 8 | 9 | 9 | 10 | 10 |

Minimize component by component. To compute entry w, take the minimum
of |V(H)| plus the entry for w−e over admissible connected graphs H
with e edges, 1 ≤ e ≤ w. Loose bases can always be added. In particular
**L ≤ 4 at 29 rays with 13 bases, and at 29 or 30 rays with 14 bases**.

Here is the complete exclusion count starting from the squarefree flat
lists. See the [fourth handoff](../../for-math-model/004-flat-structures.md).

| rays | 11 bases | 12 bases | 13 bases | 14 bases |
|---|---:|---:|---:|---:|
| 29 | 0 of 7 | 0 of 53 | 1 of 426 | 21 of 3480 |
| 30 | 0 of 4 | 0 of 28 | 0 of 218 | 7 of 1913 |

The single exclusion at 13 bases is [line 92](../flat-data/flat13.txt#L92)
with five loose bases. Ray 0 has leaves 1,2,3,4 in its two bases.
Ray 9 has leaves 5,11,7,10. The four remaining non-loose bases give
a perfect matching in this order between these two sets, impossible
by the dilation argument of [020](../threefold/020-two-stars.md),
which works unchanged for four leaves. This is obstruction A.
At 14 bases on 29 rays the rejected counts by L = 0,1,2,3,4 are
1,2,6,6,6. At 14 bases on 30 rays the counts by L = 2,3,4,5 are
1,2,3,1.

Thus among the 134 structures with three or more loose bases in
the 29-ray lists through 13 bases, 133 have faithful placements.
The proposed KS bound L ≤ 2 still calls for a colouring argument
or restrictions on extra edges. The counts above do not imply
a corresponding search speedup, since the four obstructions
are already available to the search.

## The four obstructions by hand

Pairs ij below are edges of G with endpoints i and j, in order from
left to right. Call the shared rays on those edges 0,1,2,… in that
order. The second row of each example is a permutation of the ray
indices.

    A   06 07 15 17 24 26 34 35 47 56
        0 5 9 1 4 8 3 2 6 7

    B   08 09 17 19 26 28 34 35 47 48 56 59 67
        0 5 9 4 6 8 12 2 10 7 11 1 3

    C   08 09 17 19 26 28 35 37 45 46 49 58 67
        0 5 11 1 6 8 10 3 9 4 12 2 7

    D   08 09 17 19 26 28 36 37 45 47 48 56 59
        0 5 10 1 8 9 12 3 2 7 11 4 6

Two rays must be perpendicular whenever their edges meet. Read in
permuted order. Set the first three rays to the coordinate axes x,y,z
in that order. Each of the next two is perpendicular to one axis.
For perpendicularity to x,y,z respectively use the representative

    (0,1,t),   (1,0,−t),   (1,t,0).

Use t = a for the fourth and t = b for the fifth. Every choice is
covered since these rays differ from each coordinate axis, so a,b
are finite and nonzero. Continue with the cross product of the
first two earlier required neighbours in permuted order. It is
nonzero in any realization. Only the very last ray has a third
earlier neighbour. Its dot product with this neighbour must vanish.

Writing X = a² and Y = b², direct expansion without normalizing any
cross products gives the following dot products.

    A   ab (X+Y+2)
    B   X Y² (XY+X+1)
    C   b (Y+1)(XY+X+Y)
          × (X²(Y+1)² + 2XY² + 3XY + X + Y)
    D   b (Y+1) (X²(Y+1)² + 3XY + 3X + 1)

None vanishes. For a Lean proof one can keep the earlier vectors
unnormalized and use parallelism to each next cross product.
The [checker](022-check.py) performs the expansions independently,
testing the coefficient signs and parity of exponents.

## Sufficiency

Remove loose bases and repeatedly prune vertices of degree one.
This gives the 2-core. A pruned base can be restored using a ray
that is private at the time of restoration. Choose a new perpendicular
pair in its normal plane. Only finitely many lines are forbidden by
coincidences or unwanted perpendicularities with the old rays. The
only old ray perpendicular to this entire plane is the intended
shared ray. Lines over the same field suffice by taking rational
linear combinations of two spanning vectors and using a cross
product for the mate. A tree can start with one base. Components
can be rotated independently to avoid all accidental coincidences
and perpendicularities. Rational rotations suffice, for example by
approximating unit quaternions with nonzero rational quaternions
and dividing the rotation formula by their squared norm.

For a connected 2-core assign vectors to its edges. A degree-two
vertex then needs one private ray, uniquely the cross product of its
two edge vectors. The following is a finite computer-assisted check,
using only Python integer arithmetic. Run

    python3 robot-research/math-model/loose/022-check.py

It calls [the flat enumerator](../flat-data/check.py). Starting with
a single vertex, add a new pendant edge or an edge between vertices
at distance at least four, keeping maximum degree three. This covers
every connected graph in question by growing a spanning tree first.
Canonical relabelling only identifies isomorphic copies. Retain the
connected graphs of minimum degree two for this table.

| edges | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| connected cores | 1 | 1 | 1 | 2 | 4 | 6 | 12 | 26 | 52 |
| impossible | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | 5 |

Of the seven impossible cores, four are A–D and the other three
contain A, checked by deleting an edge and pruning. The remaining
98 are witnessed as follows.

* In 95 cases, successively remove edges meeting at most two other
  remaining edges. In reverse order use a fresh small integer vector
  with no earlier neighbour, its cross product with the earlier
  vector for one neighbour, or the cross product of the two earlier
  vectors for two neighbours. The choices use fixed seeds. Acceptance
  depends only on the exact check of every pair of rays.
* Three explicit tables in the function `explicit` handle all other
  cases. Two use integers. The third is the graph obtained by
  subdividing all six edges of K₄ once. It uses t = 1−√11.
  For example at one original vertex use the coordinate axes. At the
  other three use the frame (0,1,−2), (5,2t,t), (t,−2,−1) and its
  two cyclic coordinate permutations. Pair the second frame vector
  with the third of the preceding frame cyclically. The identity
  t² = 2t+10 gives perpendicularity. The checker verifies the private
  rays and all nonedges too.

## Degrees of freedom before extra pairs

At these positions the 3T equations on the ray vectors have
independent differentials. In the 95 greedy cases the new constraints
at each step have independent rows in the new vector's coordinates
since the earlier neighbours are distinct lines. The three exceptional
cases use exact row reduction on the shared rays modulo a prime,
sending √11 to a root of 11 modulo that prime. Full row rank after
reduction implies full row rank in characteristic zero by a nonzero
minor. Each private completion adds two independent rows. Each
restored pendant vertex adds three independent rows on the two
new vectors, as can be checked in coordinates with the old shared
ray vertical. Adding a separate orthogonal triple also gives three.

Consequently near each constructed placement the realization space
modulo rescaling rays and rotating space has dimension

    3n − 3T − n − 3 = 3T − 2w − 3

for any nonempty family, by the implicit function theorem. Distinctness
and absence of extra perpendicularities persist on an open neighbourhood.
The checker also verifies at least four degree-two vertices in every
admissible connected 2-core. Hence each nontrivial connected component
admits a positive-dimensional family of placements, even before
allowing different components to rotate relative to one another.
