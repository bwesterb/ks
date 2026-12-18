Colourings from arithmetic
==========================

Hand proofs by subagents, checked by computation as stated; not reviewed.
Closest earlier work found: Ben-Zvi, Ma and Reyes (arXiv:1509.03618);
Cortez, Morales and Reyes (arXiv:2211.13216).  No proper literature
search was done.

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

**Consequences** for a Kochen-Specker system over Q, or over a field
that embeds in Q_2 with the same residues:

 * it contains a ray with three odd coordinates;
 * it contains triples of all three types;
 * mapping rays to classes mod 4 (28 classes, 84 orthogonal pairs, 32
   triples) is a homomorphism, and the image must be non-colourable; the
   smallest such part has 17 classes, so at least 17 rays.

The system of Conway and Kochen is the 37 rays of the cube with
coordinates in {0, ±1, ±2} minus 6; exactly six 31-subsets of those 37
are non-colourable and no 30-subset.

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
unit rays of Q(sqrt 2)^3, are 010-colourable.

Sketch: the half-turn about a unit ray fixes a set of vertices of the
tree whose centre is an edge.  The three axes give the three edges at
one vertex, and so does every orthonormal frame, at another vertex.
Colour a ray 1 iff its edge lies in a fixed perfect matching.  The
identification of the edges for the three axes is an exact computation
(`~/ks-results/agents/p4/tree.py`).

 * An explicit rule colours 10 of the 16 square classes of K.
 * Peres: the 21 rays of square norm are the 21 edges within distance 3
   of a vertex; the 12 rays of norm 3 lie on its three neighbours, and
   they are what defeats the matching.
 * The analogue of "weight 3 is necessary" fails: there are
   non-colourable sets over Q(sqrt 2) without the class of norm 3.
 * Open: must a Kochen-Specker system over Q(sqrt 2) contain a ray of
   square norm?
