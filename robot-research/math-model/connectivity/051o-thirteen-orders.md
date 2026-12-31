# Thirteen possible orders for five untouched bases

**Result.** Suppose a real ray v cannot be assigned zero. Use all
perpendicularities and bases. Suppose exactly five bases remain
after deleting v and its neighbours. Orient the surviving rays
towards v and project them to its perpendicular plane. Count a
ray in two surviving bases twice.

Up to reflection, rotation and renaming bases, the **fifteen
occurrences** have only thirteen possible circular orders. The
list is in §3. It includes a test for how many of the fifteen
successive steps in the order modulo 90° **cannot be actual
perpendicularities**. With two repeated rays at most four orders
survive. With just one group moving in the sense of
[051n §4](051n-winding-number.md), only the last order is possible.

## 1. Two orders on the same circle

Use groups as in [051l §1](051l-quadrant-switches.md). Each pair
of perpendicular neighbours of v gives one group, containing all
active rays perpendicular to either. An unpaired neighbour gives
one group, and an active ray with no horizontal contact gets its
own group. Rotate the projected directions of each group
infinitesimally, preserving the strict angular separation above
90° on perpendicular pairs. In this way separate all distinct
groups modulo 90°. This is a tie breaking rule for the order.
There is no change to the actual rays. All statements using
heights use the original angles.

In ordinary azimuth order, label the occurrences 0 to 14. Write
their angles as αᵢ in increasing order with ties allowed, extending
by αᵢ₊₁₅ = αᵢ+360°. Each generic open quadrant contains at most
four occurrences. Indeed all its active rays can be selected and
extended over the horizontals with v zero as in 051l. Five
occurrences would cover all five bases. Thus

    αᵢ₊₄ − αᵢ = 90° + δᵢ,       δᵢ ≥ 0,       Σᵢ δᵢ = 90°.          (1)

Since 4 is coprime to 15, repeatedly adding four visits every
occurrence. By (1) the residues of their angles modulo 90°
make exactly one revolution. Thus the **order modulo 90°**
is obtained by reading positions

    0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11.

Each group occupies a single block in this order. Within the
block the angle advances by 90° at each step. Two occurrences
in one group cannot belong to the same untouched basis, by
051l. Hence a block has at most five occurrences. A repeated
ray occupies the first and last positions of a five-letter
block. This follows since the two occurrences have equal
azimuth and every group occupies consecutive slots.
A five-letter block may instead have distinct rays at its ends.

Each untouched basis has three directed gaps between consecutive
members strictly between 90° and 180°. Indeed every two rays
have smaller separation above 90°, ruling out a gap of 180° or
more since the other two sum to more than 180°. The same holds
after the small rotations. The number of positions advanced
per gap in ordinary azimuth order is at most seven, since an
advance of eight costs at least 180° by (1). The complementary
advance of twelve costs at least 270° by (1), so an advance
of three or less cannot give a gap above 90°. Thus each basis
has one of the gap patterns

    (4,4,7),       (4,5,6),       (5,5,5)

up to cyclic order and reflection.

## 2. Comparing real heights

Use ρₓ for the positive height of the ray divided by the length
of its horizontal projection. For a perpendicular pair with
positive directed gap 90°+β, 0 < β < 90°,

    ρₓ ρᵧ = sin β.

For an occurrence i write s(i), p(i) for its successor and
predecessor **in its own basis**, in ordinary azimuth order.
Call a step i → j = i+4 direct if its rays are perpendicular.
For every direct step we have

    ρⱼ ≤ ρₛ₍ᵢ₎,         ρᵢ ≤ ρₚ₍ⱼ₎,                                (2)

with equality in either comparison only for two occurrences of
the **same ray**. The first compares the directed gaps starting
at i and the second compares those ending at j. In either
case the direct gap is no larger than the corresponding basis
gap since the latter advances at least four positions. The
inequality persists on removing the small rotations. The basis
gap is strictly below 180°, so the sine of the excess is strictly
increasing. At equality the two compared rays have both the same
azimuth and the same ρ, hence coincide.

For example, with fifteen distinct rays, at least one step must
fail to be direct. Otherwise multiply the first comparisons
around the order. The products coincide, so all are equalities
and s(i) = i+4 for every i. But s has five three-cycles while
adding four makes a single cycle of length fifteen.

## 3. Orders and lower bounds on steps failing to be direct

The letters below name bases. Each word is in the **order
modulo 90°** of §1. The three numerical columns give lower
bounds on the number of nondirect steps for zero, one or two
repeated rays. A dash means the repetitions are impossible.
A nondirect step can be internal to one group. It need not
consume a new ray.

| No. | Word | 0 | 1 | 2 |
|---:|:---|---:|---:|---:|
| 1 | AAACBBDDCEEEDCB | 3 | 3 | – |
| 2 | AAADBBCCCEEEDDB | 1 | – | – |
| 3 | AAABBBCCCEEEDDD | 1 | – | – |
| 4 | AAACBEDDCBEEDCB | 5 | 5 | 6 |
| 5 | AAACBEEECBDDDCB | 4 | – | – |
| 6 | AAABBEDDCBEEDCC | 3 | – | – |
| 7 | AAABBEEECBDDDCC | 1 | – | – |
| 8 | AAACBEDDCCEEDBB | 2 | 3 | – |
| 9 | AADCBEADCBEEDCB | 7 | 6 | 6 |
| 10 | AADDBEACCBEEDCB | 4 | 4 | 5 |
| 11 | AACCBEADCBEEDDB | 4 | 3 | – |
| 12 | AACDBEACCBEEDDB | 4 | 3 | – |
| 13 | AEDCBAEDCBAEDCB | 10 | 9 | 8 |

To reproduce the table run [five_orders.py](five_orders.py).

    python3 -B five_orders.py

Partition the fifteen numbered places into triples by trying
partners for the first unused position and requiring all three
gaps at least four. There are 174 partitions and thirteen after
taking the least image under rotations and reflections. For a
repetition, identify the two ends of a five-letter block with
distinct letters. For two, take disjoint blocks and exclude
identification of the same two bases twice. More repetitions
are impossible by 051l.

For each possible set of identifications, enter the strict
comparisons (2) for each proposed direct step, skipping comparisons
of a ray with itself. They cannot contain a directed cycle. Try
omitting steps in increasing number until the comparisons become
acyclic. The columns give the minimum such number over the allowed
identifications. Other necessary conditions, including (1) for
specific real angles, can rule out more.

If just one group moves, all other contributing groups have size
four. Since the sizes sum to fifteen, the blocks must have sizes
4,4,4,3. Trying those blocks with distinct letters in each leaves
just word 13. In all other cases the incoming and outgoing slots
of 051n are prescribed at every moving group.

## 4. At least one pair of horizontals must matter

If the system is ray-critical, the word must have a block of
length at least two coming from a pair of perpendicular horizontals.
The following repair works with any number of untouched bases.

Indeed, colour after deleting v. For every horizontal pair
still unhit, one could select a member h with no active neighbour
in an untouched basis. Erase any selected neighbours of h. The
only bases that could lose a selection then contain h, since an
active ray has at most one horizontal neighbour. Make this repair
at all unhit pairs. This would give v zero. Thus some pair must
have active neighbours in untouched bases on **both** sides.
