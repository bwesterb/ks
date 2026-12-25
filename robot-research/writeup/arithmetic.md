Colourings from arithmetic
==========================

[write-up](README.md) | [results](../README.md) | [index of ideas](../IDEAS.md)

Hand proofs by subagents, checked by computation as stated; not reviewed.
Closest earlier work found: Ben-Zvi, Ma and Reyes (arXiv:1509.03618);
Cortez, Morales and Reyes (arXiv:2211.13216).  The colouring of weight 1
is older: Godsil and Zaks (1988), Meyer (1999).  See
[literature](literature.md#colourings-from-arithmetic).

Over Q
------

Write a ray as a primitive integer vector.  Its *weight* is the number
of odd coordinates: 1, 2 or 3.

**Colouring.**  The rays of weight 1 and 2 are 010-coloured by:

 * weight 1: colour 1 iff the odd coordinate is the first;
 * weight 2: colour 1 iff the even coordinate is not the first and the
   product of the two odd coordinates is 1 mod 4.

Checked on the 765 such rays with coordinates up to 6 (4182 orthogonal
pairs, 274 triples).  The reason: orthogonal rays are orthogonal mod 2
and mod 4.  Mod 2, a ray of weight 1 is e_i; of weight 2 is a_i (even
coordinate at i); orthogonal triples are {e_1,e_2,e_3}, {e_i,a_i,a_i} or
{a_i,a_i,weight 3}; and two orthogonal rays a_i, a_i have different
products mod 4.

![The classes of rays modulo 2 and the kinds of base they form](img/parity-classes.svg)

![The colouring of the rays with coordinates up to 3, drawn on a cube](img/parity-colouring.svg)

**Consequences** for a Kochen-Specker system over Q, or over a field
that embeds in Q_2 with the same residues:

 * it contains a ray with three odd coordinates;
 * it contains triples of all three types;
 * mapping rays to classes mod 4 (28 classes, 84 orthogonal pairs, 32
   triples) is a homomorphism, and the image must be non-colourable; the
   smallest such part has 17 classes, so at least 17 rays.

The system of Conway and Kochen is the 37 rays of the cube with
coordinates in {0, ±1, ±2} minus 6; exactly six 31-subsets of those 37
are non-colourable and no 30-subset (also in Trandafir and Cabello, and
Kernaghan: [literature](literature.md#rigidity-and-families)).

![The 37 rays on a cube; Conway-Kochen leaves out three rays in a line on each of two adjacent faces, and the six ways to do so are the only ones](img/conway-kochen-37.svg)

**In the search** the labelling does not help: the share of structures
that admit one is flat (33 to 45% at orders 20 to 24), and it removes the
structures with many bases, which are cheap.

Over Q(sqrt 2)
--------------

Let K = Q_2(sqrt 2).  The form x^2 + y^2 + z^2 is isotropic over K, so
there are orthogonal triples whose three rays agree modulo any power of
sqrt 2: no colouring by residues exists.  Instead SO(3) over K acts on
a 3-regular tree.

**Theorem.**  All rays of K^3 whose norm is a square, in particular all
unit rays of Q(sqrt 2)^3, are 010-colourable.  (They are not
3-colourable: Godsil and Zaks, [literature](literature.md#colourings-from-arithmetic).)

Sketch: the half-turn about a unit ray fixes a set of vertices of the
tree whose centre is an edge.  The three axes give the three edges at
one vertex, and so does every orthonormal frame, at another vertex.
Colour a ray 1 iff its edge lies in a fixed perfect matching.  The
identification of the edges for the three axes is an exact computation
(`~/ks-results/agents/p4/tree.py`).

![The 21 rays of square norm of Peres as edges of a tree with a perfect matching, and the 12 rays of norm 3 at three vertices](img/peres-tree.svg)

 * An explicit rule colours 10 of the 16 square classes of K.
 * Peres: the 21 rays of square norm are the 21 edges within distance 3
   of a vertex; the 12 rays of norm 3 lie on its three neighbours, and
   they are what defeats the matching.
 * The analogue of "weight 3 is necessary" fails: there are
   non-colourable sets over Q(sqrt 2) without the class of norm 3.
 * A Kochen-Specker system over Q(sqrt 2) need not contain a ray of
   square norm: there is one of 231 rays without
   ([round 17](../notebook/17-motions-and-left-field.md)).

Odd primes
----------

From `~/ks-results/agents/oddp`; proofs by hand.

For pairwise orthogonal primitive integer vectors u, v, w the product
N(u) N(v) N(w) is the square of det(u, v, w).  If an odd prime p divides
one of the norms it divides at least two.

 * p = 3: the rays with 3 not dividing N are 010-colourable by residues
   mod 3 (Ben-Zvi, Ma and Reyes), and remain so after adding any set of
   rays with 3 | N that has no orthogonal pair.  So a Kochen-Specker
   system over Q contains two orthogonal rays with 3 | N, and it
   contains rays with N/3 = 1 and with N/3 = 2 mod 3 unless it has a ray
   with 9 | N.
 * p = 5 and 7: only the rays whose norm is a non-zero square are
   colourable by residues.  From p = 11 on not even those.
 * The rule for 2 and the rule for 3 cannot be merged: there is a
   non-colourable set of integer rays without a ray that has three odd
   coordinates and 3 | N.

Bounds from residues
--------------------

Let G(m) be the graph on the primitive vectors mod m up to units, with
edges for inner product 0 mod m, and b(m) the size of its smallest
non-colourable induced subgraph.  For 4 | m no class is orthogonal to
itself, so a Kochen-Specker system over Q maps onto a non-colourable
subgraph and has at least b(m) rays.

| m | 4 | 12, 20, 28, 36 | 8 | 16 | 32 |
|---|---|----------------|---|----|----|
| b(m) | 17 | 17 | 22 | 24 | 25 or 26 |

![The bounds 17, 22, 24 and 25 or 26 from residues mod 4, 8, 16 and 32](img/residue-tower.svg)

b(8) = 22: a witness with 13 triangles and 47 edges, and no set of 21
(CaDiCaL, split by the image in G(4) up to the 48 symmetries; no proof
log; `../experiments/mod8-notes.txt`).  Odd primes add nothing because
the form is isotropic over Q_p.  The values b(2^k) increase to the
minimum size of a Kochen-Specker system over the 2-adic rationals, which
is at most 31.

b(16) = 24 and b(32) >= 25 come from listing all critical sets of G(8)
with up to 24 vertices (48,074 orbits) and testing every lift; b(32) <= 26
is a witness with 13 triangles and 54 edges.  So a Kochen-Specker system
over Q has at least 25 rays by arithmetic alone.  The gain per level is
down to 1 or 2 while the lists grow about 16-fold per vertex, so the
tower does not reach 28 with this method.  The limit is a minimum over
Q_2, which need not be realised over the reals.

Tolerance instead of residues
-----------------------------

The same idea over the reals (22 December; numerical, main session, not
reviewed): let b(eps) be the smallest set of rays without a
010-colouring when every pair with |<u, v>| <= eps counts as orthogonal.
It is a lower bound for every eps and equals the true minimum for small
eps.  It is not a practical route:

![Seven rays on a cone and the graph of their nearly orthogonal pairs](img/cone-family.svg)

 * n rays equally spaced on a cone, each joined to the two rays nearest
   to 120 degrees away, are uncolourable when 3 does not divide n, at
   tolerance eps(n) = (c1 - c2)/(2 - c1 - c2) with c1, c2 = cos(2 pi k/n),
   cos(2 pi (k+1)/n), k = floor(n/3); n eps(n) tends to pi/sqrt 3.  So
   b(eps) is at most about 1.74/eps: 4 at 1/3, 7 at 0.217, 10 at 0.160
   (these three are optimal by enumeration), 25 at 0.069, 28 at 0.062.
 * The candidates of orders 25 to 27 need tolerance 0.042 to 0.16; one
   symmetric candidate on 30 vertices needs only 0.0073.
 * So a bound of 27 needs eps < 0.063 and 28 needs eps < 0.042: a net of
   more than 2,400 or 5,400 points where mod 16 had 448 classes.
 * By enumeration the cone family is optimal up to 12 rays (numerical).

![Tolerance needed for an uncolourable set of n rays: the cone family and the best candidates of the search](img/tolerance-staircase.svg)

Details: [round 8](../notebook/08-tolerance.md), scripts in
`../experiments/tolerance/`.
