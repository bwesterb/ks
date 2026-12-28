Fifteenth round (25 December): must a ray lie in three bases?
============================================================

[index](../IDEAS.md) | [previous](14-hubs-and-covers.md) | [next](16-minimal-systems.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Question from the user: can we prove that a system needs a hub base
([round 14](14-hubs-and-covers.md))?  Not in general, as real systems
without one exist from 36 rays on.  On 28 rays, if the hub search is
right, the statement is as strong as "there is no system on 28 rays".
This round is about a weaker one.  Main session; numerical, no proof,
not reviewed.  Raw work in `~/ks-results/agents/repair`.

Call a set of rays *flat* if every ray lies in at most two of its bases.

> **Conjecture.** A Kochen-Specker system on at most 30 rays is not flat.

The smallest flat system found has 72 rays (66 since
[round 25](25-minimality-and-the-sphere.md), 55 since
[round 26](26-what-a-base-does.md)).  The graph alone does not
suffice: there are 984 flat candidates of orders 26 and 27, all of them
unembeddable.

What can be assumed
-------------------

Take the system minimal.  Then every ray lies in a base (a ray in no base
can be coloured 0) and has at least three orthogonal rays; both are in
the paper.  Flat gives
3T <= 2n: at most 18 bases on 28 rays, 20 on 30.  Exactly 3T - n rays lie
in two bases.

The greedy rule
---------------

Take a random direction u, go through the rays from the nearest to the
farthest, and give a ray colour 1 unless an orthogonal ray has it
already ([bases.md](../writeup/bases.md)).  Two orthogonal rays never both
get 1, so the only failure is a base without a 1.  Let F be the average
number of such bases.  **If F < 1, some direction gives a colouring.**
Every system therefore has F >= 1.

Two searches looked for real sets with F as large as possible, under the
conditions above.

*Special sets.*  A random walk through subsets of 254 larger real sets
(`experiments/flat-greedy/walk.cpp`):

| rays | 24 | 26 | 28 | 30 | 34 | 40 |
|------|----|----|----|----|----|----|
| at most 2 bases per ray | 0.60 | 0.67 | 0.82 | 0.85 | 0.89 | 1.21 |
| at most 3 | 1.03 | 0.90 | 1.06 | 1.15 | 1.31 | |
| no limit | 0.80 | 0.89 | 1.18 | 1.21 | 1.53 | |

*Tuned sets.*  A flat set with few further pairs is flexible: it has about
2n - 3 - 3T - E' free angles.  `tuned.py` builds random flat structures,
embeds them and tunes the angles:

| bases | 13 | 14 | 15 | 16 | 17 | 18 |
|-------|----|----|----|----|----|----|
| 28 rays | 0.57 | 0.65 | 0.78 | 0.93 | none embedded | none embedded |
| 30 rays | | 0.59 | 0.77 | 0.93 | 0.97 | **1.03** |

![Average number of failing bases under the greedy rule against the number of rays: special flat sets stay below 1 until about 40 rays, but tuned ones reach 1 at 30](../writeup/img/flat-greedy.svg)

 * **F < 1 is false for flat sets on 30 rays.**  The set with 1.03 has 18
   bases and 57 pairs (`tuned-30-18.txt`; numerical coordinates; separate
   code agrees).  It is colourable all the same.  On 28 rays the worst
   value found is 0.93, too close to 1 to hope for a simple proof.
 * The special sets alone suggested room to spare.  Tuning was needed to
   see that there is none.
 * With three bases per ray there is no room at all, so this route gives
   nothing about hub bases.
 * Control: F is 1.27 for Conway-Kochen, 1.34 for Peres, 1.84 and 2.89
   for the flat systems on 72 and 96 rays, and at least one base fails in
   every sampled direction.  Separate code agrees to about 2%.

Repairing failures
------------------

Start with colour 1 for the rays within 45 degrees of u.  For a base
without a 1, give one to one of its rays and take it from the orthogonal
rays; if that breaks one other base, repair that one next.  In a flat set
a chain can go on like an augmenting path of a matching.  In the worst
flat sets found, this succeeds for 88% of the directions on 28 rays and
81% on 30; without the limit on bases 22% and 14%.

**The two rules fail on different sets.**  On all 27 tuned sets, the one
with F = 1.03 included, the repair succeeded in each of 20,000 sampled
directions.  They have many bases and few further pairs, and a chain is
almost never blocked.  The sets that are bad for the repair have fewer
bases and many further pairs, and there F is small.

An estimate that is not enough
------------------------------

If a base fails, each of its rays has an orthogonal ray outside the base
nearer to u.  Let G be the largest probability of that, given how many
such neighbours each ray has.  Then the sum of G over the bases is at
least 1.  A ray in two bases has two orthogonal neighbours in the other
one.  Numerical suprema (`experiments/flat-greedy/base-bound.py`):

| the three rays of the base | G |
|---|---|
| each in one base, one further neighbour | 0.024 |
| each in a second base | 0.094 |
| each in a second base, two further neighbours | 0.110 |
| no limit on neighbours | 0.121 |

For a flat system on 28 rays the sum can still reach 1 as follows:

| bases | 12 | 13 | 14 | 15 | 16 to 18 |
|-------|----|----|----|----|----|
| further pairs E' at least | 18 | 13 | 8 | 3 | no condition |

So the estimate excludes only sets with few further pairs.  For 16 or
more bases it says nothing, and with many pairs it reaches 1.3 to 1.9.

The obvious repair does not help.  A blocking ray must have colour 1
itself, and the estimate ignores that; but on the worst special sets this
is worth only about 10% (0.96 against 0.85 on 30 rays).  The loss is in
the angles: G takes the worst angles for each base separately, and one
set cannot have them all at once.

A rule that never fails on a base
---------------------------------

Call a choice of one ray in every base *consistent* if a ray chosen in
one base is chosen in all its bases.  For a direction u with x_v =
<u, v>^2, take the consistent choice M that maximises the sum over the
bases of x of the chosen ray, and give exactly the chosen rays colour 1.
In a flat set this is a maximum-weight matching (bases are vertices,
shared rays are edges, single rays are loose ends).  Every base has one 1,
so the only failure is a further pair a, b with both rays chosen.  Let R
be the average number of such pairs.

**Lemma 1.** If the bases have a consistent choice and R < 1, the set is
colourable.  So every system has F >= 1, and R >= 1 or no consistent
choice at all.  (Some direction has fewer failures than the average,
hence none.  Flatness is not used.)

**Claim 2** (one step only numerical).  If no two bases share a ray, a system has at least 33 further
pairs, whatever the number of bases.
*Argument.*  M takes the largest ray of each base.  Let a and b be
orthogonal rays of different bases.  The probability that both are the
largest is largest when the other rays of both bases are at 45 degrees to
b and a (numerically, on a grid of angles; **this step is not proved**).  With
u = (x, y, z) in the frame of a and b the event is then
sqrt 2 |x| >= |y| + |z| and sqrt 2 |y| >= |x| + |z|: eight spherical
triangles with vertices along (1, sqrt 2, 0), (sqrt 2, 1, 0) and
(1, 1, sqrt 2 - 1), of total probability 0.031105.  So 1 <= R <=
0.031105 E' and E' >= 32.15.

([bases.md](../writeup/bases.md) has 33 to 36 for 11 to 14 disjoint bases,
by a longer route.)

On flat sets of at most 30 rays, again searching for the worst:

| | greedy rule F | matching rule R | smaller of the two |
|---|---|---|---|
| special coordinates | 0.85 | 0.90 | 0.78 |
| tuned angles | 1.03 | 0.47 | 0.47 |
| flat systems on 72 and 96 rays | 1.85, 2.89 | 2.61, 3.69 | |

![Average failures of both rules for the worst flat sets found: none comes near the corner where both are at least 1](../writeup/img/two-rules.svg)

So R < 1 on every flat set found, and where one rule comes near 1 the
other is usually far below; one set (30 rays, 14 bases) has both at 0.8.  **The conjecture would follow from R < 1, or from min(F, R) < 1,
for flat sets on at most 30 rays.**

Where the proof stops
---------------------

 * *Shared rays.*  To bound the probability that a and b are both chosen
   one compares M with a choice changed near a.  If every base through a
   has two single rays besides a, one gets 0.031 per pair as above.  If a
   mate of a is itself shared, changing it disturbs the next base, and
   ignoring that mate gives only 0.33 or worse.  The sets found have 0.02
   to 0.13 per pair.
 * *Many further pairs.*  Even 0.031 per pair allows R >= 1 from 33 pairs
   on, and a squarefree graph on 28 rays leaves room for that many when
   there are 11 to 13 bases.  Needed: many pairs cannot all have the bad
   angles, or an upper bound on the number of pairs in a real set.
 * *Not useful in the search either.*  A larger required number of further
   pairs does not make the slow structures of order 28 faster.  The three
   of round 14 that finished (306, 448 and 785 s) were run again with E' >=
   2, 13, 20 and 26 and a limit of 280 s; none of the twelve runs
   finished.

What is left
------------

 * Bound the matching rule for a shared ray, one step along the chain.
 * Bound the probability that *some* pair fails instead of the average:
   on the worst sets 44% of the directions already give a colouring.
 * A proof would remove the slowest structures of order 28 (794 with 13
   bases, 103 with 12) and those of the flat candidates.  By itself it
   does not raise the bound.

*Added 25 December:* Li and Ganesh (arXiv:2611.35799, theorem 3) prove
the conjecture for 20 rays, computer-assisted, through the graph of
bases; arXiv:2612.27917, B.2, treats most of the case of 24 rays over C.
The matching rule was not found ([literature](../writeup/literature.md#known-before-us)).
