The number of bases
===================

[write-up](README.md) | [results](../README.md) | [index of ideas](../IDEAS.md)

**A Kochen-Specker system has at least 10 bases** (proved in Lean) **and
at least 11** (computer-assisted).  Hsu published both before us, on 2
and 5 December ([literature](literature.md#number-of-bases)); we found
them separately, with a different proof for eleven.  Conway-Kochen has 17,
Peres 16.

| part | section | status |
|------|---------|--------|
| at least 10 | Statement to Nine bases | Lean: `../lean-ten-bases/` |
| E' + S2 >= 39 for ten bases, used in the search | Lower bounds on E' + S2 | Lean |
| at least 11 | Exactly ten bases, A sharper inequality, Eleven bases | hand proofs, numerical enclosures, uncertified search |
| at least 12 or 13 | Twelve and more | open; numerical evidence |

The theorem, the inequality and the bound 39 for ten bases are proved in
Lean 4 with Mathlib in `../lean-ten-bases/`.  For 12, 15, 16 and 17 bases
the Lean proof gives one less than the table below.

Found by a subagent on 18 December 2026; the argument below was checked
by Claude, the constants recomputed in floating point and by Monte Carlo.
A bound of 9 is the covering lemma of Li and
Ganesh (arXiv:2611.35799, appendix D).  A search of the literature on 25
December found none above 9 and missed Hsu; it found a complex system with 14 bases
([literature](literature.md#number-of-bases)).  Certified constants: `../experiments/ten-bases-cert.py`.

Statement
---------

Let S be a Kochen-Specker system in R^3 with T bases.  Write E' for the
number of orthogonal pairs not contained in a base, k_v for the number of
bases through the ray v, and S2 for the sum of k_v over the rays with
k_v >= 2.  For every t with 1/3 <= t < 1/2,

    T z(t) + (E' + S2) q(t) >= 1,

where, with c = sqrt(t),

    q(t) = 1 - (4c/pi) acos(c / sqrt(1 - c^2)) - (2/pi) atan(c^2 / sqrt(1 - 2c^2)),
    z(t) = 3c - 2 + 3 q(t).

Consequently T >= 10.

Preliminaries
-------------

1. *Every ray may be assumed to lie in a base.*  A ray in no base can be
   coloured 0, so removing it leaves a Kochen-Specker system with the
   same bases.  Hence n <= 3T.
2. *Two bases share at most one ray.*
3. *An orthogonal pair a, c outside the bases joins disjoint bases:* if a
   base through a and a base through c shared a ray w, then {a, c, w}
   would be a base.
4. *Two disjoint bases A, C carry at most one such pair.*  Take A as the
   coordinate axes.  If a1 ⟂ c1 and a2 ⟂ c2 then c1 = (0, x, y) and
   c2 = (p, 0, r) with yr = 0, so c1 = a2 or c2 = a1.  If a1 ⟂ c1 and
   a1 ⟂ c2 then a1 = c3.
5. So E' <= C(T,2) - sum_v C(k_v, 2): pairs of bases, minus those that
   meet.

![Left: if two bases share w, a pair a ⟂ c between them makes {a, c, w} a base.  Right: c1 moves on the great circle orthogonal to a1, c2 on that of a2, and they are orthogonal only if one of them is a ray of A](img/joined-bases.svg)

![Two bases share a ray, are joined by one orthogonal pair, or are unrelated; two joining pairs are impossible](img/pairs-of-bases.svg)

The rule
--------

Let u be uniform on the sphere and x_v = <u, v>^2.  In a base the three
x_v sum to 1.  Colour v with 1 iff x_v > t and x_v is the largest value
in every base through v.  Ignore ties (probability 0).

![The cap around a random direction u, and the regions of the sphere where a base gets no 1 or two rays exceed the threshold](img/threshold-rule.svg)

No base gets two 1s.  So the colouring is valid unless one of these
happens:

 (a) Some base has no 1.  Let w be its largest ray.  Either x_w <= t, so
     all three values are at most t; or x_w > t and w is not the largest
     in another base through it: some base-mate w' of w has
     x_w' > x_w > t.
 (b) Two orthogonal rays in no common base are both 1, so both exceed t.

![The three ways the rule fails, with the term each contributes to the inequality](img/rule-failures.svg)

Probabilities, for orthogonal rays a, b:

 * P(x_a > t) = 1 - c (a zone of the sphere).
 * q(t) = P(x_a > t and x_b > t), given by the formula above.
 * P(all three of a base <= t) = 1 - 3(1 - c) + 3q = z(t), by
   inclusion-exclusion; three values above t > 1/3 is impossible.
 * P(x_b > x_a > t) = q/2.

![The three squared cosines of a base as a point in a triangle, divided by the threshold](img/base-simplex.svg)

Union bound: T z for the bases with all values small; E' q for (b);
and for each ray v with k_v >= 2, which has 2 k_v base-mates, 2 k_v q/2.
A Kochen-Specker system has no valid colouring, so the events cover the
sphere and the sum is at least 1.

Nine bases
----------

By 5, E' + S2 <= C(T,2) + sum over k_v >= 2 of (k_v - C(k_v, 2)), and
k - C(k,2) is 1 for k = 2 and at most 0 beyond.  The rays with k_v = 2
number at most 3T/2.  For T = 9: E' + S2 <= 36 + 13 = 49.  At
t = 607/1250: q = 0.0020866, z = 0.0968100, and

    9 z + 49 q = 0.97354 < 1.

Fewer bases only make it smaller.  So T >= 10.

![The bound on the total failure probability against t for 8, 9 and 10 bases: for 9 bases it is 0.974 at t = 0.4856](img/nine-bases.svg)

Lower bounds on E' + S2
-----------------------

| T | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|----|----|----|----|----|----|----|----|
| E' + S2 at least | 39 | 31 | 27 | 24 | 22 | 21 | 20 | 19 |

(Conway-Kochen: 17 bases; Peres: 16.  On both the rule fails in every
one of 20,000 sampled directions with one of the events present, and the
left-hand side is at least 1.5.)

![The least value of E' + S2 for 10 to 17 bases, the largest that fits, and the values of the two known systems](img/pairs-needed.svg)

Exactly ten bases
-----------------

Then n <= 30, and E' + S2 >= 39 is added to the SAT problem as a
cardinality constraint (`../experiments/bases-constraint.diff`, option
`-K`; the encoding was checked against unconstrained runs at orders 21
to 23).

| n | structures | outcome |
|---|-----------|---------|
| up to 25 | 4390 | no squarefree non-colourable completion at all; library not used |
| 26 | 18 | 67 completions, all unembeddable (z3) |
| 27 | 7 | all completions contain a library graph |
| 28 | 3 | one done under K = 39; the other two under the sharper inequality below: no candidate (under 5 s) |
| 29 | 1 | sharper inequality: 16 completions, all with a library graph (21 s) |
| 30 | 1 | ten disjoint bases.  E' = 45 and E' = 44: no candidate.  E' = 43: excluded without the search, see "Eleven bases" |

![The twelve structures of ten bases on 27 to 30 rays, with the number of further orthogonal pairs each needs and the largest number it can have](img/ten-base-structures.svg)

Under K = 39 alone the last four structures ran 6 hours each without
finishing.

A sharper inequality
--------------------

By hand, not formalised (`../experiments/eleven-bases/`).  Fix
1/3 < t1 < 1/2 and 0 < t3 < 1/3 with (1 - t3)/2 < t1.  For a direction u
sort the squared cosines of a base as x1 >= x2 >= x3.  The base *offers*
its largest ray iff x1 > t1 or x3 < t3.  A ray gets colour 1 iff every
base through it offers it.  With N the number of ordered pairs of
distinct bases sharing a ray,

    T Z + E' Q* + N sigma* >= 1,

where the three events are: a base offers nothing (probability Z); two
orthogonal rays outside a base are both offered (at most Q*); a ray is
offered by one base and is not the largest ray of another (at most
sigma*).  If none occurs the colouring is valid: a base offers only its
largest ray w, w is then the largest ray of every base through it, and
each of those offers it.

![The region where a base offers nothing, for the plain rule and for the sharper rule](img/sharper-rule.svg)

At (t1, t3) = (0.483, 0.128):

| constant | bound | how |
|----------|-------|-----|
| Z | 0.077621112 | interval arithmetic |
| Q* | 0.005263520 | closed form plus a supremum over two angles, enclosed on 1440 x 1440 boxes in padded floating point |
| sigma* | 0.005240779 | supremum over one angle, 5760 intervals, padded floating point |

![Two bases sharing v, turned by 30 degrees: the small regions where one offers v and the other has a larger ray, and their probability against the angle, almost constant from 25 to 65 degrees](img/sharper-angle.svg)

For T = 10 this gives E' >= 43 when n = 30 (N = 0), E' >= 41 when n = 29
(N = 2) and E' >= 39 for the two open structures with n = 28 (N = 4),
with 1.2% to spare on Q*.  The structures on 28 and 29 rays also close
when one pair fewer is required (3.6% to spare).  The inequality alone
excludes nothing: on 30 rays the left-hand side is 1.013 at E' = 45.

The last case is closed below, so a Kochen-Specker system has at least
11 bases.  That rests on the Lean proof for T >= 10 and E' + S2 >= 39, on this
hand proof with its numerical enclosures, and on uncertified search with
the library of 7257 unembeddable graphs.

Remarks
-------

 * The earlier inequality T f + E' q >= 1 with f = z + 3q charges every
   base for its three pairs.  Here a base is charged only for rays it
   shares.
 * Sharper would be to rescue a failure by switching a conflicting ray
   to a base-mate; that needs a supremum over local configurations and
   was not done.  No single-threshold rule proves T >= 11: the 30-ray
   case would need a bound above 45.
 * Effect on the search: with the constraint the 10-base structures of
   order 24 take 7 s instead of 187 s.  For 11 or more bases it binds
   only when the bases are nearly disjoint.

Eleven bases (20 December)
--------------------------

The last ten-base case, ten disjoint bases on 30 rays with E' >= 43, is
excluded without the search.  With at most two pairs not joined, eight
of the ten bases are pairwise joined, and any seven of them contain no
further base (it would be an eleventh).  But seven pairwise disjoint,
pairwise joined bases whose 21 rays contain no other base do not exist:
all 45,818 combinatorial patterns are unembeddable (library, sign test,
Singular, z3; `~/ks-results/agents/frames`).  So a Kochen-Specker system
has at least 11 bases.  This rests on the sharper inequality above (hand
proof, constants enclosed numerically, not in Lean), on the searches for
ten bases on at most 29 rays, and on that enumeration; none is certified
or reviewed.

![Ten bases of which at least 43 of the 45 pairs are joined contain seven pairwise joined ones](img/ten-bases.svg)

The same case has a second route that avoids the sharper inequality.
Colour greedily: go through the rays by decreasing <u, v>^2 and give a
ray colour 1 unless an orthogonal ray already has it.  The only failure
is a base without a chosen ray, and then every ray of that base has a
neighbour outside it with a larger value.  So the sum over the bases of
G(d1, d2, d3) is at least 1, where d_i is the number of neighbours of the
i-th ray outside the base and G is the supremum of the probability of
that event.  With upper bounds on G by branch and bound (doubles with
outward margins, a hand-proved splitting of the sphere checked by Monte
Carlo; `~/ks-results/agents/greedycert`), ten disjoint bases on 30 rays
give at most 0.9979 for E' <= 44.  E' = 45 means ten pairwise joined
bases, which the enumeration above excludes.

![The only failure of the greedy rule: each ray of a base is blocked by a neighbour outside it](img/greedy-failure.svg)

![The directions in which the greedy rule can fail at one base, for two, four and all possible neighbours per ray: polygons with 3 and 6 sides, then the cusped triangles](img/greedy-regions.svg)

For 11, 12, 13, 14 disjoint bases the greedy inequality asks for E' >=
33, 34, 35, 36 with the uncertified constants.  As a constraint on E' in the
search it saves no time.  Used base by base it doubles the speed on slow
structures with 11 bases ([round 25](../notebook/25-minimality-and-the-sphere.md);
the table was checked again in [round 26](../notebook/26-what-a-base-does.md)).

**A ray in only one base.**  If the other bases and one half of the gap of
its own base cannot cover the sphere, such a ray has a neighbour outside its
base on each side.  For 11 bases that is likely (ten bases and half a gap
leave at least 5.7% in every arrangement tried) but not proved.

![The gap of a base in two halves: one neighbour of a leaves a half open](img/leaf-rule.svg)

Twelve and more
---------------

At threshold 1/2 orthogonal rays never both exceed it, so T bases must
cover the sphere with T rotated copies of {max x_i <= 1/2}.  Numerically
12 copies do not cover (at best 1.8% is left) and 13 do (13 of the bases of
Peres), so T >= 13 would follow from a proof, and no more than that.  A
computer proof by brute force is out of reach: 5 copies are certified
not to cover, 10 would take an estimated 10^24 nodes.

![The failure regions of 10, 11, 12 and 13 bases on the sphere; only 13 bases leave nothing uncovered](img/covering.svg)

**Few rays do not prevent a cover.**  The conjecture that bases on at most
30 rays never cover is false: 17 bases on 28 rays do, certified by
computer ([round 21](../notebook/21-the-covering-conjecture.md)).  They
can still be coloured, so they are no system, and the bound is not
touched.  What may be true is that 13 bases need 33 rays.

![Sixteen bases on 25 rays leave three holes; one more base fails on triangles that contain all three](img/three-holes.svg)

**Bases that share nothing.**  A system does not need bases with common
rays: 69 bases on 207 rays, each ray in one base, have no colouring
([round 27](../notebook/27-loose-bases-and-angles.md)).  More such loose bases
mostly mean more rays; the system on 42 rays with seven of them comes from
balanced colourings ([round 28](../notebook/28-three-forced-ones.md)).

![Smallest known systems with 0 to 7 loose bases: 31, 33, 34, 36, 37, 39, 43 and 42 rays](img/loose-sizes.svg)

**Eleven bases on 29 rays** need at least three loose ones, and one of the 18
structures is excluded: the loose rays must stop the other bases for 27% of all
directions and can do so for 22% ([round 30](../notebook/30-rigidity-and-loose-bases.md)).
Both are proved in Lean ([round 31](../notebook/31-hand-proofs-in-lean.md)).
The structure with exactly three loose bases needs at least 29 right angles outside
its bases ([round 35](../notebook/35-taking-over.md)), and at most 43 fit ([round 32](../notebook/32-forcing-a-zero.md)); Lean has
"at least 14 and at most 43" ([round 34](../notebook/34-more-proofs-in-lean.md)).

**Cutting at a ray.**  The bases that do not contain a ray v force it to 0, so they
cover the cap of 45 degrees round v.  If eight bases cannot, no ray of a system
with 11 bases lies in three of them.  Numerically eight leave 2.1% open.

![The cap round v, and the part left open by 7 to 10 bases](img/cap-cover.svg)

**The pattern rule.**  Weigh a base that fails by which of its neighbours lie within 45
degrees of the chosen direction.  If the graph makes the weights add up to at least 1
wherever a base fails, and space keeps their average below 1, the graph is no system.
Space enters through three numbers: a base fails for 12.13% of the directions, together with one
given neighbour in the circle for at most 5.1%, with two of different rays for at most 2.3%.
All 39 graphs with 11 bases tried come out between 0.65 and 0.91, Conway-Kochen and Peres at 1.22 and
1.24.  The rule and slightly weaker numbers are proved in Lean, and with those 37 of the 39 are
excluded; the other two have a certificate.  The weights are still made per graph; whether every graph without a
colouring with 11 bases on 29 rays stays below 1 is open, and is a question about graphs only
([round 33](../notebook/33-the-pattern-rule.md)).

![Three cases of a base that fails, with a high, a lower and a low weight](img/pattern-rule.svg)

![The directions at which a base goes wrong, alone, with one neighbour in the circle, and with two](img/three-numbers.svg)

![39 graphs with 11 bases lie below 1, two real systems above](img/pattern-values.svg)

**Taking over the 1.**  A rule for all graphs.  Go through the rays from near a direction p to far away and give each
the 1 if no neighbour has it; a ray may take it away from a ray of its own base that lies in no other base.  In a system some base still fails, for almost
every p, and the shares of these failures add up to at least 1 (proved in Lean).  For 11 bases with exactly three
loose ones this gives the 29 right angles above; from 31 on it is open.  If half is paid when two bases
fail, the total is 1.014 in Conway-Kochen and 1.001 in Peres, so more may be possible
([round 35](../notebook/35-taking-over.md)).

![The left base keeps a 1 and the right one gains one](img/take-over.svg)

![Total blame in Conway-Kochen and Peres: every failure, with take-over, and with half payment](img/blame-sums.svg)

How often a base can fail has a formula, proved by hand and in Lean: three polygons round its rays are free of failures.  With two
neighbours at every ray at most 9.331% of the directions is left, and that is exact; 11 bases need 9.091% on average.

![Three polygons round the rays of a base leave eight small triangles; each polygon touches the circle of 45 degrees](img/blame-polygons.svg)

**The cap rule.**  One inequality for every ray v: among the directions within 45 degrees of v, which are 29.29% of all, some base
must fail everywhere, though v has the 1.  With two numbers from space this excludes all 31 candidates on 25 rays (in Lean), with 16 and 17
bases, and most on 26 and 27.  Conway-Kochen and Peres reach 36.7% and 37.3%.  The hardest graph with 11 bases found
reaches 27.7%; whether all stay below 29.29% is open, but more than 130,000 graphs made by a solver do ([round 36](../notebook/36-the-cap-rule.md)).

![Left: the circle of v on the sphere.  Right: in Conway-Kochen the regions where a base fails cover this circle](img/cap-rule.svg)

![A line from 14 to 40 per cent: graphs with 11, 12 and 13 bases left of 29.29, real systems right of it](img/cap-scale.svg)

**A formula.**  Let every base share at most one of its n rays with others, and every ray lie in at most three bases.  Then T bases need at
least n + 33 - 3T extra right angles, those in no base (in Lean).  With 11 bases that is one per ray.  Three loose bases and four
bow-ties need 31, by a certified computation ([round 37](../notebook/37-squeezing.md)).

![The most blame possible against the number of extra right angles: by hand it passes 100% at 29, by computation at 31](img/extra-31.svg)

**What is left for 11 bases on 29 rays** (rounds [41](../notebook/41-thirteen-structures-left.md) and [42](../notebook/42-nine-structures-left.md), from notes by a second AI model in [math-model/](../math-model/README.md)).
At most one ray lies in three bases and none in more, and nine of the 18 ways to share the rays are open.  Three loose bases and four bow-ties always have a colouring.  The open structures without a ray in three bases have 31 to 36 extra right angles.

![The 18 ways for 11 bases to share 29 rays; nine are excluded](img/nine-left.svg)

Another attempt at this, with nothing proved: [cells.md](cells.md).
History: rounds [2](../notebook/02-left-field.md) (thread 18), [3](../notebook/03-paths.md)
(path 6), [4](../notebook/04-sharper-inequality.md), [5](../notebook/05-more-left-field.md),
[6](../notebook/06-number-of-bases.md), [21](../notebook/21-the-covering-conjecture.md),
[25](../notebook/25-minimality-and-the-sphere.md),
[27](../notebook/27-loose-bases-and-angles.md),
[32](../notebook/32-forcing-a-zero.md),
[33](../notebook/33-the-pattern-rule.md),
[34](../notebook/34-more-proofs-in-lean.md),
[35](../notebook/35-taking-over.md),
[36](../notebook/36-the-cap-rule.md), [37](../notebook/37-squeezing.md),
[41](../notebook/41-thirteen-structures-left.md) and
[42](../notebook/42-nine-structures-left.md).

For 12 bases there is a condition ([round 38](../notebook/38-all-angles-at-once.md)).  If fewer than ten bases never force a 0, and ten bases that leave five untouched
never do, then a system with 12 bases has 36 rays.  Ten bases can force a 0, on as few as 25 rays; the four known examples leave four untouched.
