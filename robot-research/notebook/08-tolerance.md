Eighth round (22 December): tolerance instead of residues
=========================================================

[index](../IDEAS.md) | [previous](07-reassessment.md) | [next](09-known-systems-and-gadgets.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

**Changed since:**

 * The entry "Later runs" supersedes the figures before it.

Suggested by a colleague: the real analogue of the tower mod 4, 8, 16.
Call a set of rays eps-uncolourable when the graph of the pairs with
|<u, v>| <= eps has no 010-colouring, and let b(eps) be the smallest
size of such a set.  A Kochen-Specker system is eps-uncolourable for
every eps, so b(eps) is a lower bound, and by compactness it equals the
true minimum for all eps below some positive threshold.  Scripts in
`experiments/tolerance/`, runs in `~/ks-results/agents/tolerance`
(NOTES.txt).  Main session, about an hour; numerical; not reviewed.

 * For a graph G let eps(G) be the least tolerance at which it can be
   drawn: the minimum over unit vectors of the largest |<u_a, u_b>| on
   an edge (`eps.py`: L-BFGS on a p-norm, then SLSQP, 12 to 40 starts;
   upper estimates, about a second per graph).  Then b(eps) <= n as soon
   as some uncolourable G on n vertices has eps(G) <= eps.
 * The candidates of the search are 4 degrees or more from real:
   eps(G) is 0.076 to 0.122 on the 31 of order 25, 0.066 to 0.159 on 535
   of order 26 (median 0.104), 0.072 to 0.138 on 338 of order 27 (the
   runs were stopped there).  The witnesses of the residue tower are
   further off: 0.161 to 0.190 (17 classes mod 4), 0.134 and up (22 mod
   8), 0.122 and up (24 to 26 mod 16).
 * But the small eps-uncolourable sets are of another kind.  All
   edge-critical uncolourable graphs on up to 11 vertices (1, 1, 5, 21,
   133, 1087 on 4, 7, 8, 9, 10, 11 vertices; K4-free only at 11;
   `crit.cpp` on geng): the least eps(G) is 1/3 for 4 to 6 rays, 0.2172
   for 7 to 9, 0.1604 for 10 and 11.  The optima are circulants.
 * **Cone family** (`cone.py`).  Take n rays equally spaced on a cone
   around an axis, n not divisible by 3, k = floor(n/3), and join i to
   i +- k and i +- (k+1).  The triangles {i, i+k, i+2k+1} cover every ray
   three times, so a colouring would have n/3 rays of colour 1: there is
   none.  With c1 = cos(2 pi k/n), c2 = cos(2 pi (k+1)/n) and the cone
   chosen so that the two inner products are +eps and -eps,

       eps(n) = (c1 - c2) / (2 - c1 - c2),   n eps(n) -> pi/sqrt 3 = 1.81.

   n = 4 is K4.  eps(n) = 0.1269, 0.1050, 0.0895, 0.0780, 0.0691,
   0.0620, 0.0563 for n = 13, 16, 19, 22, 25, 28, 31.  It is the frame
   rotating about (1,1,1): a continuous obstruction that has nothing to
   do with Kochen-Specker systems, and it caps b(eps) at about 1.74/eps.

![Seven rays on a cone and the graph of their nearly orthogonal pairs](../writeup/img/cone-family.svg)

 * Consequence: b(eps) <= 26 for eps >= 0.0657 (a candidate of order 26)
   and <= 28 for eps >= 0.0620, so a bound of 27 or 28 by tolerance
   needs eps < 0.066, and 29 needs eps < 0.062.  The finite version (map
   each ray to the nearest point of a net of covering radius eta; exactly
   orthogonal rays land within sin 2 eta) then needs a net of more than
   2,200 points of degree about 150, against 448 classes for mod 16,
   which gave 24; a net of 448 points cannot give more than 13.  The
   graph-first version is the exact search with a weaker library (4-cycles
   are no longer forbidden), so it costs more than the exact search and
   proves less.  **Not practical as a route to the bound.**
 * What it does give: the staircase b(eps) itself, a statement about
   Kochen-Specker sets at finite precision.  Known now: b = 4 down to
   1/3, 7 down to 0.2172, 10 down to 0.1604 (numerical, by the
   enumeration), then upper bounds only.  Open: whether the cone family
   is optimal between 13 rays and the point where near-misses of real
   systems take over (0.063 at 26 rays against 0.069 for the cone).
 * The first step is a theorem up to the enumeration: four unit vectors
   with all |<u, v>| <= t < 1/3 have a Gram matrix with least eigenvalue
   at least 1 - 3t > 0, so they are independent, which is impossible in
   R^3; hence K4 needs 1/3, and there is no K4-free uncolourable graph
   on 4, 5 or 6 vertices (`crit.cpp`).  So b(eps) = 4 for eps >= 1/3
   and b(eps) >= 7 below.  The values 0.2172 and 0.1604 are optimiser
   estimates (the rank condition is not convex, so no easy certificate).
 * Later runs (23 December).  All candidates: the least eps(G) is 0.0633
   over the 1,071 of order 26 and 0.0421 (2.4 degrees) over the 506 of
   order 27, so the figures above are superseded: b(eps) <= 27 for
   eps >= 0.0421, and a bound of 28 by tolerance needs eps < 0.042.  A
   sample of the symmetric candidates: least 0.0516 on 310 graphs with 28
   vertices; on 355 with 30 vertices the least is 0.0073 (0.4 degrees;
   stable over 150 starts; graph 57 of `data/symmetric/open_all.g6`,
   refuted by Singular), the next 0.0225, the median 0.135.  So the last
   steps of the staircase lie below 0.01.

![Tolerance needed for an uncolourable set of n rays: the cone family and the best candidates of the search](../writeup/img/tolerance-staircase.svg)

 * Twelve rays: all 11,321 edge-critical uncolourable K4-free graphs on
   12 vertices (geng, 256 parts) have eps(G) >= 0.1604 (12 starts each;
   11 reach that value).  So, numerically, b(eps) = 10 for
   0.1604 <= eps < 0.2172 and b(eps) >= 13 below 0.1604: the cone family
   is optimal up to 12 rays.  The 13-ray cone (0.1269) is the next step
   it predicts; untested.
 * Literature (three web searches and two papers read by a subagent,
   not a proper search): nothing found that defines b(eps) or has the
   cone family.  Closest: Liu and Ramanathan, arXiv:2412.20126
   ("eps-orthogonality graphs": odd cycles with nearly orthogonal
   neighbours, for randomness from a single qubit; probabilistic models,
   no 0/1 colouring, no count of vectors); Mermin, quant-ph/9912081, and
   Appleby and Cabello in the finite-precision debate after Meyer, Kent
   and Clifton argue by continuity without any finite set.

*Added 25 December:* a wider search found no b(eps) and no cone family
either ([literature](../writeup/literature.md#finite-precision)).
