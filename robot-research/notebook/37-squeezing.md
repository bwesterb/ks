Thirty-seventh round (30 December): squeezing 11 bases
======================================================

[index](../IDEAS.md) | [previous](36-the-cap-rule.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

[Round 35](35-taking-over.md) needed a computed table for "at least 29 extra right angles".  Now that has a short proof
in Lean, a certified computation gives 31, and the same rule is built into the search.  The bound stays 29.
Raw work: `~/ks-results/agents/outside/{TRADE,CERTU,GROUPS}`, `~/ks-results/order28/slow/take`.

| question | answer |
|----------|--------|
| how many extra right angles do three loose bases and four bow-ties need? | 29 in Lean; 31 by certified computation; they have at most 43 |
| is there a formula for more graphs? | 3T + E ≥ n + 33 if every base shares at most one ray, and every ray is in at most three bases |
| does it help the search? | with 11 bases a lot, about 50 times; with 12 and 13 not visibly |
| do pentagons cost something? | yes, but only just enough in one case (numerical) |
| do larger groups of bases go further? | hardly: they stop at about 32 (numerical) |
| does the cap rule exclude all graphs with 11 bases? | still open; no counterexample in more than 130,000 graphs |

1. Two of the neighbours are at a right angle
---------------------------------------------

A base fails at p only if each of its rays v has a neighbour nearer to p.  The directions nearer to v than to all its neighbours form
a polygon round v, and they are safe ([round 35](35-taking-over.md)).  The polygon is smallest if the neighbours are evenly
spaced round v.  But two of them are the other rays of the base, and those are at a right angle.

![Left: a regular hexagon from three evenly spaced lines.  Right: with two lines at a right angle the polygon is larger](../writeup/img/two-mates.svg)

So with an odd number of neighbours outside the base the polygon is never regular, and a little larger.  With d of them the best
is to divide them as evenly as possible over the two quarters.  This Q*(d) is a formula, and

> a base whose rays have d₁, d₂, d₃ neighbours that count fails for at most 1 - Q*(d₁) - Q*(d₂) - Q*(d₃) of all directions.

If every ray has at least two such neighbours this is as good as the computed table.

2. A formula for the number of right angles
-------------------------------------------

Q*(0), Q*(1) and Q*(2) lie on one line, and the other values are above it.  So the blame of all bases is at most linear in the number of
neighbours.  Together it must be at least 1.  Adding up gives:

> **Theorem** (in Lean).  A system has n rays, T bases and E extra right angles, those in no base.  Let every ray lie in one, two or three bases, and let each base
> share at most one of its rays with other bases.  Then 3T + E ≥ n + 33.

With 11 bases: **at least as many extra right angles as rays**.  For three loose bases and four bow-ties that is 29.  Before, 14 was
in Lean and 29 rested on the table.  For the two structures with 11 bases on 29 rays where a base shares two rays, 28 from the table remains.

None of the 63 systems and graphs we looked at has the shape that the theorem asks for, so we do not know how sharp it is.

3. Count a bow-tie once: 31
---------------------------

The two bases of a bow-tie tend to fail at the same directions.  So together they cost less than twice one base.
That was a numerical statement in round 35.  Now there are certified bounds for three types.

| neighbours of the four outer rays; of the common ray | twice one base | bow-tie, certified | worst position found |
|---|---|---|---|
| 2, 2, 2, 2; 2 | 18.67% | 17.35% | 16.8% |
| 2, 2, 2, 3; 2 | 18.9% | 18.6% | 16.9% |
| 2, 2, 2, 2; 3 | 19.2% | 18.6% | 18.0% |

![The most blame possible against the number of extra right angles: by hand it passes 100% at 29, by computation at 31](../writeup/img/extra-31.svg)

The method: cut the angles in 21,997 boxes and the sphere in cells.  Per box every cell is charged to one ray, and then each ray is at its
worst on its own.  A bad choice of charges gives a weak bound, never a wrong one.  The arithmetic is floating point with a
margin, so this is not a proof in Lean.  Checked: all 21,997 boxes recomputed in a second run of the checker, the final sum with a second program, and a separate search for worst positions stays below all three bounds.

At 30 the sum is 99.9%, at 31 it is 99.8% with numerical values only.  Certifying 31 would take about 100 CPU-hours, and 32 would stay open.

4. Pentagons
------------

The largest blame needs neighbours at exact angles.  If five extra right angles form a ring, that cannot hold at all five rays at once.  In all five together at
least 2.700% is lost.  With 11 bases and exactly two neighbours that count at every ray only 2.646% can be missed.  So then there is **no ring of five extra right
angles** (numerical, a minimum over two angles, found by two programs; margin 0.05%).

Rings of 7, 8, 10, 11, .. also lose something, by a hand proof.  Rings whose length is a multiple of three can cost nothing.  An idea that failed: "a base that costs
much has cheap neighbours" is false in the real systems.

5. Larger groups
----------------

Counting three or four bases as one unit goes a little further (by an agent, searches only, not checked by us).  With 31 extra right angles five of six cases
seem impossible, the sixth is 0.3% short.  With 32 it is out of reach.  The groups that every graph must contain cost at least 8.5% per base.  For 12
bases we would need 8.3%.  So blaming bases or groups ends here, at 11 bases.

6. In the search
----------------

The condition costs almost nothing to test.  A branch stops as soon as the right angles still possible leave too little blame.  We used the
take-over theorem with the table, for any graph.  Solved cases of the run of order 28, drawn in proportion to their time:

![Time with the test against the time in the run: with 11 bases all points are far below the diagonal, with 12 and 13 on it](../writeup/img/take-times.svg)

| bases | cases | time compared with the run |
|---|---|---|
| 11 | 14 | 2% (± 0.8%) |
| 12 | 14 | 108% (± 18%); one stopped after 1,500 s |
| 13, hard cases | 16 | 116% (± 9%), one stopped after 700 s; without the test 81% (± 5%) |
| 13, random structures, 28 rays | 50 | 20% slower than without |
| 13, random structures, 29 rays | 40 | same as without; 14 stopped after 300 s |

So 12 bases gain nothing we can see and 13 bases lose: the test belongs in the search for 11 bases only.  A first try with short cases gave 70% for 12 bases; that did not hold for
long ones.  The bow-tie bounds add nothing visible.

Of the 18 slowest structures with 11 bases six now finish within a minute, one of them in 0.2 seconds instead of 1.5 hours.
The other twelve were cut off after the minute.

Checks: Conway-Kochen is still found.  Of the candidates on 25 to 28 rays the test rejects 39, all with 11 to 15 bases, and all of these were known not to be
embeddable.

In order 28 the 11 bases took 30% of the time.  If that holds for 29, the estimate drops from 26,000 to 60,000 hours to very roughly 18,000 to 42,000.

7. The question of round 36
---------------------------

The [cap rule](36-the-cap-rule.md) needs two numbers, k = 5.071% and h.  The second is easier than it looked.

> **Theorem.**  Let u be orthogonal to the ray a of a base a, b, c, at an angle α to b.  Let φ(α) be the share of directions at which the base fails, u is within 45
> degrees, and a is nearer than b.  Then h is the largest φ(α).

*Proof.*  Let w be the other neighbour, orthogonal to b.  Reflecting in the planes orthogonal to a and b gives four disjoint copies of the set we want, of equal size.  Together
they are the directions p where the base fails, u or its image is near, and w or its image is near.  Outside it are two disjoint sets: where no image of u is near and a is nearer than b,
and where no image of w is near and b is nearer than a.  Subtract these; what remains is 2φ(α) + 2φ(β).  So one copy is at most the average of φ(α) and φ(β).

So h is a maximum over one angle.  A table with certified rounding gives **h ≤ 2.26%** (by an agent); we find 2.238% at 49.5 degrees with 6 million directions.  With this k + 10h is 27.7%, enough.

There is also a picture for the cap rule: a tree of forced moves.  Start with v = 1.  Take a base whose rays are not known to be 1, and let it fail or have a 1 at
one of the rays that are still possible.  Go on until nothing is left.  The failures in the tree are the events to pay for.

*A hard graph, and a correction.*  We first gave a graph with 31 extra right angles here as a counterexample: with only one branching base it would need k + 11h, too much.  That was wrong.
At ray 12 it needs one k and ten h, 27.7%, because the two branches share a failure and it is paid once (found by an agent, repeated by us with a separate search).  With two branches another ray
costs only 26.0%.  So the question with one k and ten h is still open.

A solver now makes graphs for three loose bases and four bow-ties and learns from each which others it may skip.  After 78,000 graphs with at most 43 extra right angles
and 54,000 with at most 31 none passes the cap rule.  But the loop shows no sign of ending, so this is no proof (by an agent).

8. Next
-------

 1. The bottleneck is now 12 and 13 bases.  The [cap rule](36-the-cap-rule.md) excluded every graph with 12 or 13 bases we tried: can it stop a branch early?  (Since then: no, and there are
    graphs with 12 and with 13 bases that pass it; those with 12 break rule 2, [round 38](38-all-angles-at-once.md).)
 2. The cap rule for all graphs with 11 bases: why is there always a cheap tree?  Often the best ray is an outer ray of a bow-tie, because the common ray is then 0 at once.
 3. The formula for bases that share two rays.

Programs: [`experiments/bow-ties/`](../experiments/bow-ties/README.md) (certificate), [`experiments/take-over-search/`](../experiments/take-over-search/README.md) (the test in the search);
Lean: `Mates/` in [`lean-structure/`](../lean-structure/README.md).
