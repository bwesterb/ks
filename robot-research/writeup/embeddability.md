Three tests for unembeddability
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
orthogonality equations.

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
over C.  The other 978 have complex solutions and no real ones:
typically one equation remains whose last factor is positive, such as
x^2 + 2.

![Of the library graphs 978 have complex but no real solutions and 59 have none at all](img/real-or-complex.svg)

2. A linear program in squared cosines (new here)
-------------------------------------------------

Unknowns y_uv = <u,v>^2 for unit vectors, for all pairs.

![A ray against a base: its three squared cosines add up to 1](img/squared-cosines.svg)

 * y_uv = 0 on edges; 0 <= y_uv <= 1.
 * For a triangle {a,b,c} and any w: y_wa + y_wb + y_wc = 1.
 * For an edge ab and any w: y_wa + y_wb <= 1.
 * Cut, for any a, b, w and s > 0: y_wa + y_wb <= 1 + s/2 + y_ab/(2s).
 * Cut, for any real z: sum over pairs of z_u z_v (y_uv - 1/3) >= 0
   (the matrix (3y - 1)/2, with 1 on the diagonal, is positive
   semidefinite).

Infeasible means unembeddable, and the dual solution is a rational
certificate of about 1 kB, checked by a 90-line program
(`~/ks-results/agents/lp/q34/check.py`).

 * All 31 candidates of order 25 and all 1067 of order 26 have such
   certificates (16 of order 26 need the first cut).
 * It refutes almost no library graph, and it is always feasible when
   the triangles are pairwise disjoint.

3. Signs (new here)
-------------------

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
is not edge-minimal.
