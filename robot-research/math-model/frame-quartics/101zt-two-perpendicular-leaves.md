# A high star with two perpendicular leaves

**Theorem, computer-assisted.** Take an uncolourable family of at
most thirty distinct real rays in dimension three with all
geometric bases and perpendicularities. A ray is high if
it occurs in at least three bases. Suppose e is high with
three high neighbours X,Y,D and X perpendicular to Y.
Then the geometric basis quartics have **rank ten**.

Together with [101q](101q-full-rank-at-a-high-star.md) this
covers every high star. In particular **if rank is lost and
there are at least four high rays, there are exactly four,
and their perpendicularity graph consists of two disjoint
edges or a path of length three.** Indeed
[101h](101h-high-rays-force-factors.md) leaves only a star,
two perpendicular pairs or four box diagonals.
[101m](101m-four-independent-high-rays.md) gives full rank
for four pairwise nonperpendicular high rays. In the case
of two pairs there can be at most one more edge. Two more
would give a star or a four-cycle. Two distinct rays cannot
have two different common perpendiculars.

## 1. The central basis is tight

By [101h](101h-high-rays-force-factors.md), rank loss forces
every geometric basis to be level for the quartic

    P(q) = (e·q)(X·q)(Y·q)(D·q).

This means P sums to zero over the three unit slots. The
pencil bound gives at most two level bases at any ray besides
these four, even counting bases outside the family.

Retain only the N covered rays. At the basis X,Y,e the sum
of perpendicular degrees is at least 18. By
[047f](../interior/047f-fourteen-interiors.md) this sum is
at most N−12. Thus **N = 30 and each of X,Y,e has exactly
three bases and no extra neighbour**. In the horizontal
plane e⊥, besides X,Y, there are exactly two perpendicular
pairs. Write them D,M and H,J. With signs chosen as in
[101zu](101zu-two-horizontal-sides.md), use coordinates
along X,Y so that

    D = (a,b),        M = (−b,a),       a,b > 0,
    H = (u,v),        J = (−v,u),       u,v > 0.

Write r for the multiplicity of D, from three to five by
[030e](../active-extension/030e-nineteen-companions.md).
Both X and Y have two further bases each, and D has r−1.
Call a ray outside the leaves X,Y,D blocked if perpendicular
to a leaf. Let g count extra neighbours of D, outside its
bases, and n count available rays, those outside the leaves
and blockers. This includes H,J. A blocker other than e has
a unique leaf label. Counting the seven rays e,X,Y,D,M,H,J
first gives

    30 = 7+8+2(r−1)+g+(n−2) = 11+2r+g+n,       n ≤ 13.

## 2. A matching even at zero overlap product

Consider the remaining bases after listing all those on
the leaves and e. In each, a blocked slot has one of the
following forms up to scale, according to its label,

    X       Y+s e,             s ≠ 0,
    Y       X+s e,             s ≠ 0,
    D       M+s e.

The other slots cannot be horizontal since the only
horizontal perpendicular to a displayed ray is its leaf.
Thus if there is another blocker, the zero sum of P forces
three. Their labels must all differ, since two blockers at
one label would complete a basis on that leaf. But the
first two displayed forms have nonzero product.

Hence the requirements on available rays are full triangles
and pairs of nonhorizontal rays. Each blocker has at most
one such pair by the pencil bound and its level basis at
its leaf. A horizontal slot in a full triangle forces the
other two to have squared height 1/2 by 101zu §1, also true
of the pair on M.

**The pairs form a matching.** The argument of
[101n §2](101n-a-unique-hexagon.md#2-a-repeated-endpoint-forces-a-continuation)
needs only its first two identities. Suppose two distinct
pairs share a unit endpoint U. Their labels i,j must differ
since the other endpoint at a given label is the normalised
projection of that leaf. Let k be the remaining leaf. Use

    x = i·U,    y = j·U,    z = k·U,    h = e·U.

All four are nonzero. The determinant calculation of 101n
uses only the linear relation among the three leaves, the
level equations, and |i·j| < 1. It gives

    i·j = (1+2h²)xy ≠ 0.

So one of i,j is D. Choose i to be X or Y, hence i·k = 0.
At the other endpoint V of the pair at i write primed
coordinates. Then V = (i−xU)/√(1−x²), giving y′ = −2hh′y.
Now yz = y′z′ by levelness, so z = −2hh′z′ and

    i·k = xz+x′z′ = (1+2h′²)x′z′ ≠ 0,

a contradiction.

## 3. Signs at the pair endpoints

Orient every nonhorizontal available ray U towards e and
use x = X·U, y = Y·U, h = e·U. On a pair the products
with its label have opposite signs by orthogonality of
that label to e. More precisely, if the blocker is as in
§2 the signs obey

| Label | Products at each endpoint |
|:---:|:---|
| X | sign(y) = sign(D·U) = −sign(s) and sign(M·U) = −sign(x) |
| Y | sign(x) = sign(D·U) = −sign(s) and sign(M·U) = sign(y) |
| D | x,y,D·U have one sign, and M·U = −sh |

For label X, levelness requires y(D·U) to have the same
value at both unit endpoints. Compute the sum instead
on the orthonormal pair X,(e−sY)/√(1+s²). This gives

    y(D·U) = b s²/[2(1+s²)] > 0,       y = −sh.

If x and y have opposite signs, M·U = −bx+ay already has
the claimed sign. Otherwise

    a|xy| + b y² = b s²/[2(1+s²)],

so y²+h² < 1/2 and x² > 1/2. Then a|xy| < b/2 < b x²,
giving the same conclusion. For label Y interchange X,Y
and reverse M. For label D, the identity of 101zu §1
gives xy = ab/[2(1+s²)] > 0.

## 4. Search

Use [right_stars.py](right_stars.py). By
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
at least six bases avoid horizontals. Each needs at least
two nonhorizontal available rays, with multiplicity at most
two. Thus n ≥ 8. The total number of bases is at least
r+6+6 ≥ 15 and at most 24 by the pencil bound.

For each n use [blocked_frames.py](blocked_frames.py) as
in 101q §1 with no completely blocked basis, one horizontal
pair H,J and no other available horizontal. For these graphs
the horizontal pair counts the basis with e. Restore the
pairs with their indicated blockers as in 101q §2, using

* two free bases each on X,Y and r−1 on D,
* exactly g new extra blockers, all at D,
* M as the only possible horizontal blocker.

A nonhorizontal pair on M consumes one of the provisional
bases avoiding horizontals. Keep t ≥ 6 of those bases in
total. Their counts of neighbours of X and Y are respectively
the numbers of pairs with these labels. By the imbalance
bound of [051l §2](../connectivity/051l-quadrant-switches.md#2-a-local-count-at-every-group)
the counts differ by at most t−4.

Reduce by exchange of X,Y and use the same pair permutations
and first-use ordering as in 101q. Try both ways to place H,J,
since their signs have already fixed their names. The solver of
101q §5 uses the signs from §3 and the following elementary
ones.

* The six horizontal directions have known products up to
  the sign of D·J = −M·H. This product is nonzero.
* The products of a nonhorizontal blocker with a horizontal
  ray follow from the displayed forms in §2. Within each
  free leaf basis the two blocker heights have opposite
  signs. The product of blockers of labels X,Y equals the
  product of their heights in these representatives.

Besides the nonzero products, forbid contacts of leaves
with available rays, and of a nonhorizontal slot in a
triangle on H or J with any different horizontal ray.
A nonhorizontal ray other than e has just one horizontal
perpendicular.

## 5. Replay

Use Bash, Python 3.10 or later and a C++20 compiler with
assertions enabled from this directory. Profiles count the
residual graphs before assigning blockers, records the
inputs to the solver.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/rightstars.XXXXXXXX")
python3 -B build_blocked.py "$w"
for n in 8 9 10 11 12 13
do
    python3 -B right_stars.py "$n" | "$w/blocked_edges"
done
~~~

| n | Profiles | Records | Nodes | Branching nodes | Intervals | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|
| 8–10 | 0 | 0 | 0 | 0 | 0 | 0 |
| 11 | 10 | 782 | 21,696 | 15,739 | 0 | 0 |
| 12 | 135 | 9,580 | 2,491,546 | 1,748,465 | 0 | 0 |
| 13 | 733 | 58,556 | 58,557,212 | 42,891,818 | 0 | 0 |

No record reaches the interval test. Thus every contact
search closes already with the sign, counting and transversal
tests of 101q. Rank loss is impossible.
