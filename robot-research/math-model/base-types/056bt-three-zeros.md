# The sharp cost of forbidding 000 at three independent rays

Take three pairwise nonorthogonal terminals X,Y,Z among distinct
real rays in dimension three. Impose all perpendicularities and
a list of orthogonal triples.

**Theorem, computer-assisted.** To forbid 000 requires at least
**fourteen rays and five listed bases**. At five listed bases
one also needs at least **eight extra perpendicular pairs**,
counting pairs in no listed basis. The three bounds are attained
together by an integer example in which the full terminal type is

    001  010  011  100  101  110  111.

The basis bound is by hand. The other lower bounds use a short
combinatorial enumeration and a projection identity. All bounds
continue to hold when requiring every geometric basis.

Compared with [056bs](056bs-three-centres.md), bases missing all
three terminals are allowed. The sharp example uses one of them.

## 1. Five bases are necessary

With at most four bases each supplies at least two eligible
slots after removing X,Y,Z. By
[056al §1](056al-splitting-repeated-slots.md), it suffices to
choose independently among the slots, forbidding perpendicular
choices in disjoint original bases. This use for arbitrary
excluded slots is explained in [056bs §2](056bs-three-centres.md).
In particular no odd incidence cycle is possible here. A
three-cycle using three distinct shared rays would make the
three bases identical. Each pair of bases supplies at most
one forbidden slot pair.

If every basis contains a terminal use 056bs §1. Otherwise
keep one full triple F, restricting each other basis to two
eligible choices. These at most three pairs are solvable on
their own. Under independent uniform choices each forbidden
combination costs a quarter, and there are at most three.

If any member of F is free of contacts, use it. Otherwise
each meets a different pair. Selecting one member of F
forces the opposite choice in that pair. Call this the
forced option of the pair. Failure requires this option
to block a slot at each other pair, with the remaining
two slots in mutual conflict. Indeed a free choice at
either other pair suffices since the two pairs have at
most one contact. If all three starting choices fail,
each pair of pairs must thus have its unique contact
between their forced options. This precludes the required
conflict between their remaining slots.

## 2. A five-base pattern that cannot be realised

Suppose five bases on eleven distinct rays are

    (u,v,w),     (X,v,p),      (X,a,a′),
                 (Y,w,q),      (Y,b,b′).

If a′ ⊥ q and b′ ⊥ p then **a and b cannot be perpendicular**.

Use axes u,v,w and representatives

    X = (x,0,1),     p = (1,0,−x),
    Y = (y,1,0),     q = (1,−y,0).

The assumptions place a,b respectively along the projections
of q onto X⊥ and p onto Y⊥. These are proportional to

    (1,−y(1+x²),−x),       (1,−y,−x(1+y²)).

Their inner product is strictly positive, proving the claim.
One can also use this implication as a local pruning criterion.

## 3. Excluding thirteen rays

For this part strengthen the list to all geometric bases.
Enumerate systems on the union of their bases. Every terminal
may be assumed in this union. In fact no eight bases fit on
thirteen rays by the count below. If a terminal is uncovered,
use [027c](../zero-arcs/027c-nine-required.md) to select a
common perpendicular to the other two on the covered rays,
adjoining it if needed. Drop an adjoined perpendicular
afterwards and give every uncovered ray zero.

Start with one basis. Add one basis at a time, using any new
slots and any old vertices at pairwise graph distance at least
four. Keep the union size at most thirteen. These are necessary
conditions in the graph consisting of edges from the bases
inserted so far. Distinct bases cannot share an edge. A path
of length two would already give the common perpendicular,
so the third ray would be old and at least one of the proposed
edges already present. A path of length three would produce
a square, impossible by uniqueness of the common perpendicular.

Record each ray by the mask of bases containing it. Up to
permuting basis labels, the multiset of masks gives the full
incidence data. Singleton masks are recoverable by completing
each basis to three slots. Group basis labels by the sorted
multiplicities of their rays, try all permutations within
groups, and keep the least relabelled multiset of nonsingleton
masks. This discards isomorphic data only.

Mark every triple of rays with no two in one basis. If the
marked rays already meet every basis, 056bs rules out failure.
Otherwise enumerate all independent selections in the graph
of basis edges that meet all bases and avoid the marked rays.
Branch on one new edge to destroy a selection, choosing a
selection with the fewest available edges. Exclude earlier
choices on later branches of the same selection.

Here each new edge must avoid creating a triangle, since all
geometric bases have already been inserted. Again exclude
squares. If a selection has no possible new edge the branch
cannot obstruct 000. When all selections are destroyed, check
for the forbidden pattern of §2. This suffices on every branch.

| Bases | Incidence systems | Markings tried | Search nodes | Rejected by §2 |
|---:|---:|---:|---:|---:|
| 5 | 18 | 1,464 | 16,546 | 0 |
| 6 | 23 | 2,761 | 4,277 | 8 |
| 7 | 2 | 206 | 208 | 1 |
| 8 | 0 | 0 | 0 | 0 |

## 4. Eight extras are necessary at five bases

Return to just the listed bases. As in §3 the terminals
must occur among them. By the ray bound just proved, the
five bases cover fourteen or fifteen rays. At fifteen the
bases are disjoint, giving only one marking up to symmetry.
At fourteen there is one intersection. Either the common
ray is marked, or the two intersecting bases contain
zero, one or two of the three marked rays. This gives
four markings up to symmetry.

Use the same search for extra pairs through seven additions,
**allowing triangles** this time. The four markings at
fourteen use 5,532 nodes altogether and the one at fifteen
uses 13,346. No branch destroys every selection.

## 5. A sharp integer example

Number the rays from zero. These are all the bases, with
the terminal X occurring twice.

| Slots | First | Second | Third |
|:---|:---|:---|:---|
| 0,1,2 | (1,0,0) | (0,1,0) | X = (0,0,1) |
| 3,4,2 | (1,1,0) | (−1,1,0) | X |
| 5,6,7 | (0,1,3) | (−3,3,−1) | Y = (−10,−9,3) |
| 8,9,10 | (1,0,3) | (3,3,−1) | Z = (−9,10,3) |
| 11,12,13 | (0,1,−1) | (−2,−3,−3) | (−3,1,1) |

The extra pairs are

    0–5,  1–8,  3–6,  4–9,  5–9,  0–11,  6–12,  8–13.

Suppose X,Y,Z all receive zero. Selecting ray 1 forces
9, then 3, then 5, in conflict with 9. Thus 0 is selected.
This forces 6, then 4, then 8. Now 0,6,8 block all slots
of the last basis.

Run `python3 -B three_zero.py` in this directory with assertions
enabled. The [checker](three_zero.py) does the enumerations
of §§3–4, checks every dot product of the example, and verifies
all seven other terminal patterns. The calculation uses integer
arithmetic throughout.
