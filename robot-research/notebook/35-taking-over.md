Thirty-fifth round (29 December): taking over the 1
===================================================

[index](../IDEAS.md) | [previous](34-more-proofs-in-lean.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

The pattern rule of [round 33](33-the-pattern-rule.md) has weights made for one graph.  This round
has a rule for all graphs.  The bound stays 29: 11 bases are not excluded yet, but
the argument needs no list of graphs, and it is nearly sharp in the real systems.
Raw work: `~/ks-results/agents/outside`.

| question | answer |
|----------|--------|
| a rule that works for every graph? | yes: a ray may take over the 1 from a ray of its base that lies in no other base |
| what does it say about 11 bases with three loose ones? | at least 29 extra right angles, before 27 |
| how far can it go? | in the real systems, with 13 and 17 needed bases, it wastes at most 1.4%, if half is paid when two bases fail |
| how often can a base fail at most? | with two neighbours at every ray exactly 9.331% of the directions, in Lean |
| does the pattern rule have a limit? | yes: it cannot exclude some graphs with 16 and 17 bases that are not embeddable |
| do two swaps in a row help? | not in the way we hoped |

1. The theorem
--------------

Fix a direction p and go through the rays from near p to far away.  Give each the 1, unless a
neighbour has it already.  In a system some base ends without a 1.

What is new is that a ray v may take the 1 *away* from a ray u of its own base, if u lies in
no other base.  That costs nothing: the only base of u contains v, and v has the 1 now.

![The left base keeps a 1 and the right one gains one](../writeup/img/take-over.svg)

So such a u never stands in the way of v.  Call the other neighbours of v, outside the base, the ones that *count*.

> **Theorem.**  In a system there is, for almost every direction p, a base that has no ray within 45
> degrees of p, and each of whose rays has a neighbour that counts and is nearer to p.

*Proof.*  Carry out the procedure.  Two 1s are never at a right angle.  A base that has a 1 at some
time keeps one.  There is no colouring, so some base never had a 1: each of its
rays was refused, by a neighbour that counts and was treated earlier.  A ray within 45 degrees of p is never refused, because
no two such rays are at a right angle.

Add up over all p: the shares of these events are together at least 1.  The same holds if the bases are
divided into groups and the event of a group is that one of its bases fails.  Both are in Lean, for any graph and any order of the
rays: `TakeOver/` in [`lean-structure/`](../lean-structure/README.md).  Checked at 20,000 directions in Conway-Kochen and Peres.

2. Eleven bases, three of them loose
------------------------------------

A bow-tie is a pair of bases with a common ray.  The other four rays lie in one base each, so only
the *extra* right angles of the common ray count, those in no base.  The table of
[round 26](26-what-a-base-does.md) gives the largest share for a base by the numbers of its neighbours.

![The largest total blame against the number of extra right angles, each base alone and with bow-ties counted once](../writeup/img/blame-extra.svg)

| extra right angles | three loose bases and four bow-ties |
|---|---|
| up to 28 | impossible (table by certified computation; the sum recomputed) |
| 29 and 30 | impossible if two numerical bounds hold: 29 with two at every ray, and 30, need a bow-tie to count once |
| 31 | open, 1.2% short |
| 32 to 36 | open, 2.6% to 6% short |

(Added: up to 28 is now in Lean without the table, and 29 and 30 are excluded by certified bounds, [round 37](37-squeezing.md).)

One bow-tie with two neighbours per ray costs at most 16.8% instead of twice 9.3%: at the
position that is worst for one base the other fails at the same directions.  (Numerical, by two programs that share no code.)

Of 386,135 graphs without a colouring that we listed for this structure 428 pass (count by an agent, numerical).  For 16 of
the 18 structures with 11 bases on 29 rays at least 29 extra right angles are needed, for the other two 28 (by an agent).

3. How far can it go?
---------------------

![Total blame in Conway-Kochen and Peres: every failure, with take-over, and with half payment](../writeup/img/blame-sums.svg)

If two bases fail at the same direction, half the blame for each is enough.  With that the
total is 1.014 in Conway-Kochen and 1.001 in Peres.  So the
method itself could exclude at most 12 bases.  (Corrected in [round 36](36-the-cap-rule.md); this said 14 or 15.
Peres needs only 13 of its 16 bases.)  What is lost is lost in the bounds:

 * we charge a base for its own worst position, 9.3% or more, while the average in Peres is 6.3%;
 * for the half we need to know how often a second base fails too.

4. The largest share, by hand
-----------------------------

The table of round 26 comes from a computation.  There is also a formula, with a proof by hand.  Take for each ray of the base the directions that
are nearer to it than to the other two and to all its neighbours that count.

![Left: three polygons and eight triangles fill the sphere.  Right: a polygon with eight sides touches the circle of 45 degrees](../writeup/img/blame-polygons.svg)

This is a polygon and its opposite, and every side touches the circle of 45 degrees round the ray.  In such a polygon the base does not fail,
and the three of them do not overlap.  So a base fails on at most what they leave free.

 * With d neighbours that count there are 2(d + 2) sides: each neighbour, and each of the other two rays of the base, gives two.
 * Such a polygon is smallest when it is regular.  Its share, with the opposite one, is then
   q(n) = 1 - n + (2n/π) arccos(sin(π/2n) / √2) with n = d + 2.

> **Theorem.**  A base whose rays have d₁, d₂, d₃ ≥ 1 neighbours that count fails for at most
> 1 - q(d₁ + 2) - q(d₂ + 2) - q(d₃ + 2) of the directions.

For two neighbours at every ray this is (6/π) arccos((2√2 - 1)/4) - 2 = 9.331%, and that is exact: if the neighbours are halfway
between the other two rays, polygons and failures fill the sphere.  In Lean: `Polygon/`.

 * For 11 bases 9.091% is needed on average, so this alone does not exclude them.  It does prove in Lean that a system has at least 11
   bases *if* no ray has more than two neighbours that count.
 * For rays with one neighbour the formula is weak, up to 2.8 times the table.  For three loose bases and four bow-ties it gives 28
   extra right angles, the table 29.
 * It is a sum over single rays, and each term depends on the angles at that ray only.  That may help to show that not all
   bases can be at their worst together.

5. Only one mistake
-------------------

For the weights of round 33 there is a bound from both sides.  Let L be the least cost of weights that
pay only for the sets of 1s where *exactly one* base fails.

> L ≤ value ≤ (T · 12.13% + L) / 2   for T bases.

*Proof of the right side.*  Every failing base pays 1/2, and half its weight in L.  If two fail, the halves
are enough; if one fails, it pays 1/2 + 1/2.

With 11 bases, L < 0.665 excludes a graph.  A first consequence for all graphs:

> In a system with 11 bases and no ring of four at least two bases have no ray that lies in one base only and has exactly one neighbour
> outside it.

*Proof.*  If a base has such a ray and is the only one to fail, that neighbour has the 1, else the ray could get it.
So its part of L is at most 5.153%.  With ten such bases L ≤ 10 · 5.153% + 12.13% = 0.637.

The bound itself is in Lean.  The open question of round 33 is **false** with the numbers proved in Lean: three graphs with 11 bases
have values 1.001 to 1.016.  With the true numbers they have 0.90 to 0.91, and no graph with 11 bases at 1 or above
is known.

6. Graphs that the pattern rule cannot exclude
----------------------------------------------

The 31 candidates with 25 rays have no colouring and are not embeddable.  With the finest weights (numerical):

| 31 candidates on 25 rays | pass | excluded | undecided |
|---|---:|---:|---:|
| 17 bases, none loose | 3 | 0 | 0 |
| 16 bases, none loose | 11 | 0 | 2 |
| 16 bases, one loose | 0 | 10 | 5 |

(Added: the cap rule of [round 36](36-the-cap-rule.md) excludes all 31.)

With only the three numbers 30 of the 31 pass.  The reason: each base with its neighbours fits in space, but not all of
them together, and the rule looks at one base at a time.

7. Two swaps in a row
---------------------

Round 33 had hopes for this recipe, from a model without rings.  Two things are wrong with it.

 * Further neighbours can stand guard next to the ray that must give up its 1.  Then no chain of swaps gets through, however long.
 * A graph without rings of right angles always has a colouring.  In a system a chain mostly fails because it runs into
   itself, and that happens only along a ring of 5, 7 or 9 right angles (by an agent).

A ring closes, so in space it is an equation.  That is where to look next.

8. Next
-------

 1. Larger groups that every graph must contain: rows, stars and rings of bases.
 2. Take-over with half payment as one theorem, and a lower bound for overlaps.
 3. If a base is at its worst position, its neighbours are not.  Let expensive bases pay cheap ones, as in the four-colour
    theorem.

Programs: `take-over.py` and `extra-pairs.py` in [`experiments/pattern-rule/`](../experiments/pattern-rule/README.md).
