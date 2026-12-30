Seven tests for unembeddability
===============================

[write-up](README.md) | [results](../README.md) | [index of ideas](../IDEAS.md)

A graph is embeddable if its vertices can be given pairwise non-parallel
vectors in R^3 with adjacent vertices orthogonal.  If a non-colourable
graph on n vertices has a realisation with parallel vectors, identifying
them gives a smaller Kochen-Specker system; so below the minimum the
non-parallel conditions may be dropped.

1. Polynomial systems (known)
-----------------------------

Fix a triangle as the coordinate axes, give each further vertex a
parameter or a cross product of two neighbours, and decide the remaining
orthogonality equations.  Used by all earlier searches, with cross
products in Kirchweger, Peitl and Szeider
([literature](literature.md#lower-bounds-methods)).

![Placing the rays of the 8-vertex gadget: one base as axes, two parameters, and cross products](img/building-coordinates.svg)

 * z3 (`../search/embed.py`): about 16 s per candidate at orders 25 to
   30; fails on some graphs with 3 or 4 parameters.
 * Feeding z3 only the violated conditions (`../embeddability/oracle/`)
   yields a small unembeddable subgraph in about 3 s.
 * Singular: Groebner basis over Q, saturated by the non-parallel
   conditions, cross-checked with msolve (`../embeddability/algebra/`).
   Decided every graph z3 could not, in seconds.  The choice of triangle
   matters.

Of the 1038 library graphs of Li and Ganesh only 59 are unembeddable
over C.  978 have complex solutions and no real ones:
typically one equation remains whose last factor is positive, such as
x^2 + 2.

![Of the library graphs 978 have complex but no real solutions and 59 have none at all](img/real-or-complex.svg)

2. A linear program in squared cosines
--------------------------------------

Bu, Wu and Xu (17 December 2026) use the same quantities with triple
products; independent of this
([literature](literature.md#embeddability)).

Unknowns y_uv = <u,v>^2 for unit vectors, for all pairs.

![A ray against a base: its three squared cosines add up to 1](img/squared-cosines.svg)

 * y_uv = 0 on edges; 0 <= y_uv <= 1.
 * For a triangle {a,b,c} and any w: y_wa + y_wb + y_wc = 1.
 * For an edge ab and any w: y_wa + y_wb <= 1.
 * Cut, for any a, b, w and s > 0: y_wa + y_wb <= 1 + s/2 + y_ab/(2s).
 * Cut, for any real z: sum over pairs of z_u z_v (y_uv - 1/3) >= 0
   (the matrix (3y - 1)/2, with 1 on the diagonal, is positive
   semidefinite).

![The largest value of y_wa + y_wb as a function of y_ab is a concave curve; the first cut is its tangent at y_ab = s^2](img/cosine-cut.svg)

Infeasible means unembeddable, and the dual solution is a rational
certificate of about 1 kB, checked by a 90-line program
(`~/ks-results/agents/lp/q34/check.py`).

 * All 31 candidates of order 25 and all 1067 of order 26 have such
   certificates (16 of order 26 need the first cut).
 * It refutes almost no library graph, and it is always feasible when
   the triangles are pairwise disjoint.

3. Signs
--------

A public archive of 13 December 2026 has the same identity with complex
phases, a few days before this; found by us only on 25 December
([literature](literature.md#embeddability)).

Unknowns: the sign of <u,v> for every pair (0 on edges) and the sign of
det(u,v,w), for some choice of representative vectors.

Main rule.  If p is orthogonal to a and b, and q to c and d, then
a x b is parallel to p, c x d to q, and

    <a x b, c x d> = <a,c><b,d> - <a,d><b,c>,

so <p,q> det(a,b,p) det(c,d,q) is a positive multiple of the right-hand
side.  As a sign constraint: if one term on the right is positive and
the other not, the left-hand side has that sign.  Second rule: if d is
orthogonal to a and b then det(a,b,d) is not 0.  If the constraints are
unsatisfiable the graph is unembeddable.

![The main sign rule as a picture: a, b at p and c, d at q](img/sign-rule.svg)

The two refutations that occur most often inside the search (half of the
1180 collected, see [cost.md](cost.md)) also have short proofs by hand.  Found on
25 December while drawing them; not read by anyone else, the identities
checked numerically (`figures/embeddability.py`), the literature not
searched.

*Two bases {v, a, a'}, {v, b, b'} through v and two through w cannot all
be joined by four pairs that avoid v and w.*  The rays joined to a, a',
b, b' are their cross products with w.  Those of a and a' lie in
different bases at w, otherwise there would be a square; the same holds
for b and b'.  Say those of a and b lie in one base, those of a' and b'
in the other.  With w a unit vector and
<w x a, w x b> = <a,b> - <w,a><w,b> this gives <a,b> = <w,a><w,b> and
<a',b'> = <w,a'><w,b'>.  In the plane orthogonal to v let A be the angle
from a to b'; with suitable signs <a',b'> = sin A = -<a,b>.  Subtracting,
2 sin A = r^2 sin A, where r is the length of the projection of w on
that plane.  As a and b' are different rays, sin A is not 0 and r^2 = 2,
but r <= 1.

![Two bases at v and two at w with four joining pairs: seen along v, the unit vector w would have to lie at distance root 2](img/joined-bow-ties.svg)

*If three disjoint bases are pairwise joined, by pairs that use two rays
of each, the three remaining rays a, b, c are not orthogonal to a common
further ray n.*  Otherwise each base is given by its ray on the great
circle orthogonal to n and one turning angle, and the three joins are the
equations in the figure.  (The tangents are finite and not 0, since n is
in none of the bases.)  Their combination is
cos(a,b) cos(b,c) cos(a,c) = 1, so a, b and c are the same ray.

![Three pairwise joined bases whose remaining rays are orthogonal to n: the three equations for the turning angles force the rays to coincide](img/three-joined-bases.svg)

Both use that a square is at most 1.

In C++ with CaDiCaL (`~/ks-results/agents/signs/`), instantiating the
rule lazily and fixing the sign of each vector:

| set | refuted | time per graph |
|-----|---------|----------------|
| library, 1038 graphs | 986 | 5 ms |
| candidates of order 25 | 31 of 31 | 45 ms |
| candidates of order 26 | 1067 of 1067 | 54 ms |
| symmetric candidates of order 29 | 575 of 575 | 83 ms |
| open symmetric sets of orders 28 and 30 | 4186 of 4193, 2769 of 2798 | 90 to 100 ms |
| graphs that only Singular decided | 63 of 64 | 104 ms |
| embeddable controls | 0 of 1259 | |

![Share of each set of graphs refuted by the sign test](img/sign-test-power.svg)

 * With two more rules (Jacobi identity; a coplanarity rule) the first
   Python version refuted 998 library graphs.
 * As a source of obstructions (a failed core becomes a forbidden
   subgraph) it lets the search run without the library: no candidate at
   orders 21 to 23 and on two parts of 24, at the same cost, with 47
   learned patterns.
 * Putting the sign variables into the search's SAT problem is slower
   (1.3x at order 21, 2.3x at 22).

Not verified: fixing the sign of each vector is argued by hand and only
lightly tested; DRAT proofs (109 of 109 sampled check) certify the SAT
step, not the encoding.

A remark on `graphs/min-unemb-fd3.g6`: 4 of 150 sampled graphs remain
unembeddable after deleting an edge (z3 and Singular agree), so the list
is not edge-minimal.  Kirchweger, Peitl and Szeider noted this for two
graphs ([literature](literature.md#known-before-us)).

4. Products of sines
--------------------

This test was published first by ZchengH20, in the archive of 13 December
2026, under the name logarithmic length contradictions; there it closes
114 graphs of order 26, also over C.  We came to it on 25 December, from
Gauss's pentagram, and use it for every graph
([literature](literature.md#embeddability)).

For unit vectors with p, q orthogonal, q, r
orthogonal and r, t orthogonal:

    cos^2(p,t) = sin^2(p,r) sin^2(q,t)

![Four rays in a row: with q and r on two axes the inner product of p and t is a single product of sines](img/four-in-a-row.svg)

Round five rays, each orthogonal to the next, this holds five times.
This is the pentagramma mirificum of Gauss, where the idea came from.

![Five rays, each orthogonal to the next, and the star with five right angles](img/pentagram.svg)

Take one such equation for every path of three edges and multiply powers
of them.  If everything cancels except sines and cosines of angles that
are not 0 or 90 degrees, a product of numbers below 1 equals 1, and the
graph is unembeddable.  The powers are found by a linear program in the
logarithms and checked with whole numbers.

![A graph on 10 vertices refuted by multiplying three equations](img/sine-proof.svg)

 * Refutes 1777 of the 1781 candidates of orders 25 to 28 (order 28 is a
   sample of 159), also the one of order 27 that the sign test leaves.
   The other four are of order 26.  Recomputed with a second program.
 * That none of the 1622 candidates of orders 25 to 27 is embeddable is
   proved in [Lean](../lean-unembeddable/README.md); for those four by
   adding squared cosines.
 * Refutes 845 of the 1038 library graphs; the sign test 986; together
   1011.
 * Refutes none of 212 real systems, as it should.
 * The relation also holds for complex rays.
 * The relation itself is one of Napier's rules (1614) for right-angled
   spherical triangles.

5. Angles forced by the colouring
---------------------------------

The other tests use the graph only as a list of right angles.  This one also
uses the rules for colouring.  Suppose v and w are both 1, and the rules lead
to a contradiction without a choice.  If that takes only two forced new 1s,
the angle between v and w is at least arccos(1/3), so its squared cosine is at
most 1/9; with three it is at least arctan 2.  Both are proved by hand
([round 27](../notebook/27-loose-bases-and-angles.md)).

![The smallest angle between two 1s that lead to a contradiction in 2 to 7 steps](img/leaf-angles.svg)

But the squared cosines of one ray with a base add up to 1.  If all three are
at most 1/9, the graph does not exist in space.

Added to the linear program of section 2, with the products of sines in a
linear form:

 * Refutes all 1622 candidates of orders 25 to 27, with only the bound 1/9, and
   200 of 200 tried of order 28.
 * The certificates for 25 to 27 are in `../experiments/angle-rule/`, and are
   checked with whole numbers and fractions.
 * Refutes no known system.
 * No use inside the search: it acts too late.
 * That a gadget's angle excludes graphs in this way was not found in the
   [literature](literature.md#embeddability).

![Of the 524 candidates of order 27: 296, 461, 521 and all 524 excluded, as conditions are added](img/angle-counts.svg)

6. Three squares round a base
-----------------------------

Let a, b, c be a base, u perpendicular to a, v to b and w to c.  Then the
squared cosines between u, v and w add up to at most 1.  The proof takes a few
lines ([round 28](../notebook/28-three-forced-ones.md)).

![A base with the three circles perpendicular to its rays, and one ray on each; the squared cosines between them add up to 0.75](img/three-squares.svg)

Added to the linear program of section 2, with nothing about colourings:

 * Refutes all 1622 candidates of orders 25 to 27, and 200 of 200 tried of
   order 28.  Certificates in whole numbers: `../experiments/three-squares/`; also
   checked in Lean (`../lean-structure/`).
 * Refutes none of 240 known systems.
 * No use inside the search: it acts too late.
 * Not found in the [literature](literature.md#embeddability).

7. An interval for every angle
------------------------------

For four rays in a row, p - a - b - q, each perpendicular to the next, c(p,q) = (1 - c(p,b)) (1 - c(a,q)) for the squared cosines.  Give every c an interval and shrink it
with this equation, the sums over bases, and the bounds for pairs whose colouring v = w = 1 is refuted in at most five forced moves ([round 38](../notebook/38-all-angles-at-once.md)).

![Four directions in a row: two angles fix the third](img/row-of-four.svg)

 * Refutes all 494 graphs tried, on 26 to 30 rays with 10 to 18 bases.  43 of them satisfy the linear program of section 5.
 * Refutes none of 50 known systems.
 * Floating point, no certificates; the bounds for four and five moves come from one program.
 * Too late for the search.  49 uncolourable graphs with 17 and 18 bases on 29 and 30 rays pass; section 8 refutes them.

8. Rings of five
----------------

In a ring of five right angles the squared cosines of the five other pairs add up to at most 2 ([round 39](../notebook/39-rings-of-five.md)).

![A ring of five right angles; the five other pairs have squared cosines that add up to at most 2](img/ring-sum.svg)

Added to the linear program of section 2, without its cuts and with nothing about colourings:

 * Refutes all 155,613 candidates of orders 25 to 28 and all 494 + 49 graphs of section 7.  Certificates in whole numbers: `../experiments/ring-of-five/`.
 * Not all graphs: one with 11 bases on 29 rays and no colouring passes.  Two more linear rules exclude it: the ring adds up to at least 1.9098, and c(p,q) + c(p,b) + c(a,q) ≥ 1 for four in a row p, a, b, q.
   The rule and the checker are proved in [Lean](../lean-structure/README.md), with those 494 graphs.
 * Refutes none of 50 known systems.
 * Cannot refute a graph with a colouring in three colours, so almost no library graph.
 * Not found in the [literature](literature.md#embeddability) we opened.

