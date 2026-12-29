Twenty-seventh round (28 and 29 December): loose bases, case trees, angles
=========================================================================

[index](../IDEAS.md) | [previous](26-what-a-base-does.md) | [next](28-three-forced-ones.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Round 26 asked what a base does.  This round follows that question to its
end, and then turns to a second one: how short can the case distinction be
that shows that a system has no colouring?  The second question gave more
than the first: a test that uses colouring and space together.  Nothing here
changes a bound or was used in the run of order 28.
Raw work: `~/ks-results/agents/five28`.

| question | answer |
|----------|--------|
| does every system have a core of bases that share rays? | **no**: 207 rays, 69 bases, no ray in two of them |
| two loose bases on at most 30 rays? | none in the candidates of order 28; no proof |
| what is Conway-Kochen made of? | the 13 rays of Yu and Oh, and 13 bases that hang on them |
| how many cases does a proof of "no colouring" need? | at least six; Conway-Kochen has six |
| can colouring say something about angles? | **yes**: few steps to a contradiction, large angle |
| does that exclude candidates? | all 1622 of orders 25 to 27, by hand-proved ingredients and exact sums |
| does it make the search faster? | no, it acts too late |

1. Loose bases
--------------

A base is *loose* if it shares no ray with another base; the *core* is what
is left without the loose bases.  The guess was that the core of a system
has at least 25 rays.  It is false.

![Smallest known systems with 0 to 7 loose bases: 31, 33, 34, 36, 37, 39, 43 and 42 rays](../writeup/img/loose-sizes.svg)

The way it fails: take a few bases, list their good colourings, and for each
of them find three 1s on which a new base fits, by the angle rule of
[round 26](26-what-a-base-does.md).  Six bases in general position and 63
hung ones give a system on **207 rays in which every ray is in exactly one
base**.  With 24 rays in whole numbers and five hung bases there is one on 39
rays, smaller than the 41 known before for five loose bases.  Both are in
`experiments/loose-bases/`, to 45 digits; `check.py` confirms that they have
no colouring and need every ray.  We have not looked for systems without
shared rays in the literature.

 * **A pattern, not a theorem:** with k loose bases at least 31 + 3k/2 rays.
   It would exclude any loose base on at most 30 rays.
 * **One extra ray.**  A ray p added to a set stops a colouring exactly if the
   plane perpendicular to p has a 1 and two orthogonal 0s (by hand).  Of 3850
   loose bases in known systems 1728 can be replaced by one ray and 1565 by
   two; 29 cannot be replaced by three.
 * **Smallest instead of minimal does not help.**  Rays built from others by
   cross products alone stop nothing (by hand), so the graph does not show
   which exchange works.  Of 2467 known systems on more than 31 rays, 80%
   get smaller when two rays are exchanged for one, 17% when three are
   exchanged for two; eight, Peres among them, resist even four for three.
 * **Nine pairs.**  Two loose bases ask that for each of the nine pairs of
   rays, one from each, the rest has no colouring with both 1.  One of the
   nine angles is at most 48.2 degrees, and such a pair costs up to 21 rays.
   A bound for all nine together is missing.

2. Conway-Kochen is 13 + 18
---------------------------

![Conway-Kochen on the sphere: the 13 rays of Yu and Oh in orange, 18 further rays in 13 outer bases](../writeup/img/ck-skeleton.svg)

The rays in two or more bases are exactly the 13 of Yu and Oh.  They have 24
colourings.  Each is stopped by three outer bases together, never by fewer
(exact, checked twice).

By an agent, not checked again: leave out one ray and 2 to 57 colourings
appear; leave out one of the 20 pairs outside the bases and there are 1, 2 or
6, for eight of them exactly one.  This tightness belongs to this family.  No
property was found that all systems have and the candidates lack.

A search for other skeletons that are cheaper to complete found nothing below
31, but all its sets contain a cube.

3. Case trees
-------------

A proof that there is no colouring: fill in what is forced; if nothing is,
take a base without a 1 and try each of its open rays.  A branch ends in a
*leaf* when a base has three 0s or two orthogonal rays are 1.

![Case tree of Conway-Kochen: one of three axes is 1, then one of two rays of a second base, six leaves](../writeup/img/case-tree.svg)

> **Every system needs at least six leaves**, and Conway-Kochen has six.

By hand: suppose only v is 1.  Its orthogonal neighbours are 0, and nothing
more is forced, because two orthogonal neighbours of v are in a base with v.
So each of the first three cases splits again.  Peres needs nine, the other
systems with 33 and 34 rays that we tried six; the candidates of order 28
need 6 to 16 (`experiments/loose-bases/case-tree.cpp`).

In the words of the paper a leaf has a *type*: v and q are not both 1.  Two
leaves on a base with a ray perpendicular to v give "v is never 1"; three of
those on a base give a system.  With six leaves the two angles at v add up to
90 degrees, so one of them is at most 45.  A leaf at 45 degrees needs 19 rays,
as far as we know.  That six leaves need 31 rays is not proved.

4. The angle of a leaf
----------------------

Inside a leaf, every new 1 comes from a base with two 0s, and each of these
is 0 because of an earlier 1.  If c is the new 1, and p and p' the two
earlier ones, then for unit vectors

    (c.p)(c.p') = p.p'

So the new 1 is tied to the old ones, and a contradiction after a few steps
needs room.

![The smallest angle between two 1s that lead to a contradiction in 2 to 7 steps: 70.5, 63.4, 56.1, 49.9, 44.8 and 40.2 degrees](../writeup/img/leaf-angles.svg)

> With two derived 1s the angle is at least arccos(1/3) = 70.53 degrees; with
> three at least arctan 2 = 63.43 degrees.  (By hand.)

The first is the known angle of the 8-ray gadget.  Both rest on one lemma,
found by two agents apart:

> There is a c perpendicular to x with (c.p)(c.p') = p.p' exactly if
> det(p, p', x)^2 >= 4 (p.p')(p.x)(p'.x).  For three rays pairwise at acute
> angles: exactly if these angles add up to at least 180 degrees.

This is the same condition as for a base that fits on three rays.  Proved
with interval arithmetic: more than 56.0 degrees for four steps and more than
49.4 for five (`experiments/angle-rule/bb.cpp`; no second program has checked
this).  The values in the figure for four and more are numerical, and nothing
is proved for six and seven.

5. From angles to a test
------------------------

The squared cosines of the angles of one ray with the three rays of a base
add up to 1.  So write c(v,w) for the squared cosine of every pair, and ask
for numbers with

 * c = 0 for orthogonal pairs, and 0 <= c <= 1;
 * c(v,x) + c(v,y) + c(v,z) = 1 for a base x, y, z;
 * c(v,a) + c(v,b) <= 1 for an orthogonal pair a, b;
 * c(p,q) + c(p,b) + c(a,q) >= 1 for a row p, a, b, q;
 * **c(v,w) <= 1/9 if v = w = 1 is refuted with two derived 1s.**

If there are none, the graph is not embeddable.

![Of the 524 candidates of order 27: 296 excluded by Pythagoras over bases, 461 with the bound 1/9, 521 with one edge against a ray, all 524 with four rays in a row](../writeup/img/angle-counts.svg)

**This excludes all 31, 1067 and 524 candidates of orders 25, 26 and 27**, and
200 of 200 tried of order 28.  For orders 25 to 27 the certificates are in
`experiments/angle-rule/cert*.jsonl.gz`; `check-cert.py` checks them with whole
numbers and fractions only, and we compared the graphs with `data/`.  Half of them
use at most 13 to 16 equations over bases, some a single one.  No known system
is excluded.

Without the last line this is the linear program of
[embeddability.md](../writeup/embeddability.md), close to that of Bu, Wu and
Xu.  The row of four is the product of sines of ZchengH20 in linear form.  An
angle bound of a gadget as a test for whole graphs was not found in the
literature.  Everything needed is an identity between polynomials and one
inequality, so it could be proved in Lean; that is not done.

6. Not for the search
---------------------

Measured by two agents:

 * One ray against one base: never acts below 11 added pairs, in 1.4 million
   partial graphs.  Times 1.1 to 1.2 times as long at 11 to 13 bases.
 * The whole system: 67 of 3750 partial graphs were excluded, and 57 of those
   by the ring test as well.  A contradiction needs 6 to 17 added pairs.
 * With 28 rays, all 32 structures with 19 bases that were tried are excluded
   by their bases alone, but only 3 of 150 with 18.

7. Loose bases and angles
-------------------------

The 35 candidates of orders 26 and 27 with two or more loose bases are not
excluded by the equations alone, and all of them with the angles.  An agent
looked for a common reason.  There is none that belongs to loose bases:
candidates with few bases fail in the same way.  One graph of order 29 passes
the rule and needs algebra.  We stop here with loose bases as a separate
question.

8. What to follow up
--------------------

 1. A system on at most 30 rays has a ray in three bases
    ([round 15](15-flat-systems.md)).  It would remove the 67 structures that
    took more than half of the time at order 28.  An agent tried it once more
    with the angles and case trees of this round: **no proof, and no case from
    11 bases up is closed.**  The missing step is the covering question of
    [round 21](21-the-covering-conjecture.md), whether the gaps of 11 or 12
    bases can cover the sphere; that no ray is in three bases did not help.
    For 12 bases or fewer it would already remove nearly all of that time.
    So would a proof that these structures never have two or more loose bases:
    95% of it.  In that sense loose bases still matter.
 2. The angle of a refutation with one case distinction.
 3. The certificates of section 5 in Lean.
