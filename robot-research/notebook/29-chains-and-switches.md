Twenty-ninth round (29 December): chains, gaps and switches
===========================================================

[index](../IDEAS.md) | [previous](28-three-forced-ones.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Round 28 ended with proofs that all stop at the same point.  So we played with
arguments that use the graph and the embedding at the same time, some of them
borrowed from other colouring problems.  There is one theorem of that kind.
Nothing here raises the bound.
Raw work: `~/ks-results/agents/chains` and `~/ks-results/agents/play`.

| question | answer |
|----------|--------|
| do chains as in the four-colour theorem exist here? | yes; with the sphere they say that only linked gaps count |
| does that exclude 11 bases? | no: it proves a loss of 21 to 22%, and 25% is needed |
| can one gap be more than half free of the others? | yes, 67.6% |
| is a real system always without closed rings of bases? | no: there is one on 39 rays |
| does every system have a ray with seven right angles? | no: one on 136 rays has at most four; open for a system with fewest rays |
| what does a ray in many bases do? | it couples pairs: all or nothing |
| does the topological Hall theorem help? | no |
| must a smallest system have a ray in three bases? | open; without one we can say what a switch costs |
| what do 11 bases on 29 rays need? | at least three loose bases; on 30 rays five |

1. Linked gaps
--------------

**Two colourings.**  Take two colourings of a set, each wrong somewhere.  Look
at the rays where they differ and join two of them if they are perpendicular.
In each connected part the two colourings can be exchanged without touching
the rest.  So in a set that cannot be coloured some part contains a mistake of
both, unless the two share a mistake: otherwise an exchange would repair one
of them.  This is the argument of
Kempe chains.

**One of them from the sphere.**  Leave out one needed right angle: there is a
colouring that is wrong only there.  For the second one choose any direction p
and give 1 to every ray less than 45 degrees from p.  Two such rays are never
perpendicular; its only mistakes are bases without a 1.  We say that p lies in
the *gap* of such a base.

> **Theorem.**  For every direction p a chain of right angles runs from the
> one wrong right angle to a base with p in its gap.  Its rays are in turn 1s
> of the colouring, at least 45 degrees from p, and 0s, less than 45 degrees
> from p.

(Corrected on 29 December: this said "more than 45 degrees", which is wrong for
p halfway between the two wrong 1s.  Found while putting the proof into Lean,
[round 31](31-hand-proofs-in-lean.md).)

![Conway-Kochen seen from p: a chain of perpendicular rays, in turn outside and inside the circle of 45 degrees, from the wrong right angle to a base round p](../writeup/img/linked-gap.svg)

We knew that the gaps of a system cover the sphere.  Now the linked gaps alone
must do so, for every such colouring.

| system | gaps per direction | linked |
|--------|---:|---:|
| Conway-Kochen | 2.06 | 1.60 |
| Peres | 1.94 | 1.43 |
| 39 rays, five loose bases | 2.18 | 1.59 |
| 42 rays, seven loose bases | 2.07 | 1.53 |
| 207 rays, all bases loose | 8.42 | 3.22 |

Proof by hand, read by a second reader; 240,000 random directions in these
five systems, no exception (`experiments/linked-gaps/linked.py`).  Not found
in the literature.

**Eleven bases.**  One gap has a share of 0.1213 of the sphere, so 11 gaps
cover it 1.33 times on average.  If a quarter of that were always lost, 11
bases would be impossible, for any number of rays.  What is proved (by the
agent): a gap whose 1 has k usable neighbours outside its base loses at least
58, 16, 12 or 7% for k = 1 to 4.  That excludes 13 of the 20 candidates with 11
bases, the same 13 as the greedy rule does.  The other seven miss by 4 to 6%.

2. Half a gap
-------------

With 11 bases half of each gap, on average, is covered by no other gap.  In the
five systems above the average is 0 to 24%.  Can one prove "less than half"?

Not for one gap.  Take the three axes and nine other bases of Peres's system, 21
rays in all.  The edge of the gap of the axes is covered by the others, and
67.6% of it is still covered by no other gap (recomputed).  The ten bases
leave 16% of the sphere open, so only an average can be true.  For sets of
bases alone that average is the old question whether 11 bases can cover the
sphere ([round 21](21-the-covering-conjecture.md)).

3. Rings of bases, and the rule of 23
-------------------------------------

Call a ray *weak* if it lies in two bases and has no other neighbour.  Weak rays
can close a ring of bases.

| | sets | with a closed ring | weak rays, average |
|---|---:|---:|---:|
| known systems | 21,153 | 0 | 0.9 |
| candidates of order 28 | 153,991 | 144,204 | 17.3 |

Counted with two programs.  The candidates are what our tests leave: none of an
early sample of 159 of order 28, made with fewer tests, has a ring.  And it is not a law: `ring-39.txt` in
`experiments/linked-gaps/` is a system on 39 rays with a ring of five bases, all
rays needed (coordinates in decimals).

What a ring of at least five bases does: on its third rays the 0s must stand in
groups of even length.  In space a ring of five is Gauss's right-angled
pentagon.  If at least four of its third rays lie in no other base, the ring
needs at least eight other bases: the circles of 45 degrees round the third
rays cover at least 87.6% of the sphere (recomputed, numerical), must lie in
gaps of the other bases, and seven gaps cover at most 84.9%.  In the candidates
the third rays always lie in other bases, so this excludes none.

**The rule of 23** ([round 17](17-motions-and-left-field.md)) got no closer to a
proof.  All candidates of order 28 have at most 18; an early sample of 159 had up
to 22.  The run used more tests during the search than the sample, so the
tests explain the drop, not the order.

4. A ray with seven right angles?
---------------------------------

All 21,153 known systems have a ray with at least seven neighbours, and up to
35 rays with at least eight.  Of the candidates of order 28 only 5% have one
with seven.  As a law it is false.  Round 19 left us a system on 136 rays in
which no ray has more than four neighbours, and counting shows why it cannot be
coloured.

![Two blocks of 45 bases, in which every ray but one lies in two bases; the two exceptions are perpendicular](../writeup/img/counting.svg)

`experiments/linked-gaps/check.py` confirms it (coordinates in decimals).  It is
a good test for every conjecture that comes from the known systems.

It is not a *smallest* system.  Each block of 68 rays only forces one ray to be
1, and 25 rays can do that.  So the claim is open for a system with fewest rays.

5. What a ray in many bases does
--------------------------------

Rays with at least seven neighbours are rare: 13% of all rays in the known
systems, two of 31 in Conway-Kochen, three of 33 in Peres.  Most lie in three or
four bases.

![A ray in four bases: if it is 1 all pairs are 0 and 0, if it is 0 every pair has one 1; without the ray the pairs are always mixed](../writeup/img/switch.svg)

Such a ray is a *switch*: the pairs that complete its bases must all have a 1,
or none may.  Without an axis Conway-Kochen has 14 colourings and Peres 64, and
in every one the pairs are mixed.  One ray couples four places.  With rays in
two bases only, as in the system on 136 rays, that takes long chains.

**The price of doing without.**  Suppose every ray lies in at most two bases.
Then a switch for three pairs needs two different rays that have the same
colour in every colouring.  A set that does this has 17 rays and six bases, with
the two rays 19 degrees apart (`link-17.txt`; all 82 colourings checked).  A
switch built from it has 21 rays, against 9 for a real one with four bases.
The idea of the chain is Kochen and Specker's.

This is no proof: a system could work without imitating any switch, and the
candidates seem to do so.  No case from 11 bases on is closed.

6. Eleven bases need loose bases
--------------------------------

> **Lemma.**  A system with n rays and T bases has at least 2n - 5T loose
> bases.

*Proof.*  In a critical system every ray lies in a base.  Count for every ray
the bases it lies in, minus one; together that is 3T - n.  A ray in k > 1 bases
adds k - 1 and keeps at most k <= 2(k - 1) bases from being loose.  So at
most 2(3T - n) bases are not loose.

| bases | on 28 rays | on 29 | on 30 |
|---:|---:|---:|---:|
| 10 | 6 | 8 | 10 |
| 11 | 1 | **3** | **5** |
| 12 | 0 | 0 | 0 |

So a proof that a system on at most 30 rays has at most two loose bases would
exclude 11 bases at orders 29 and 30 altogether.  Structures with 11 bases took
half of the time of the 67 slow ones at order 28.  This ties the two questions
of [round 27](27-loose-bases-and-angles.md) and of the number of bases
together.  The lemma holds in every candidate of orders 25 to 27 and every
known system, as it must.

7. What did not work
--------------------

 * **Topological Hall theorem** (holes in the complex of sets without a right
   angle): for real sets on 20 to 33 rays it gives about eight bases,
   colourable or not.
 * **Colour most of the sphere, then turn the set**, as for points at distance
   1 in the plane: can never prove more than 24 rays (by the agent).
 * **A plane that misses exactly four bases** forces these four to be quarter
   turns of one base (by the agent).  True, but no candidate has one.

8. What to follow up
--------------------

 1. At most two loose bases on 30 rays or fewer.  With 11 bases on 29 rays and
    every ray in at most two bases, the other eight bases have 20 rays; three
    loose bases must stop every colouring of them.  A finite list of cases.
 2. A ray in three bases, or with seven right angles, in a system with fewest
    rays: replace long pieces by shorter ones.
