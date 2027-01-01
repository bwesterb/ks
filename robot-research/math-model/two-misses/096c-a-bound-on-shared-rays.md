# A weighted test on the shared rays

Use T distinct required bases of real rays in dimension
three with all perpendicularities imposed. Call a ray
shared if its multiplicity r is at least two.

**Theorem.** In an uncolourable system the perpendicularity
graph on just the shared rays, with weights r−1, satisfies

    α(r−1) ≤ T−7,                                                 (1)

where α is the greatest weight of an independent set.
Equivalently, if N counts only the rays in bases, every
vertex cover of the shared-ray graph has weight at least
**2T+7−N**.

The bound is sharp. In [097](../six-choices/097-six-is-sharp.md)
six mutually compatible rays each have multiplicity 15 in
a list of 91 bases, giving weight 84. Each listed basis is
essential even with all perpendicularities imposed.

A violation has a witness of at most six shared rays. Extra
perpendicularities between shared rays count in this test.
For applications to partial graphs, a witness found before
all perpendicularities are fixed requires some pair of its
members to be perpendicular. Thus it gives a clause, or an
exclusion if no such pair is possible.

## 1. Counting stars and separate bases

For any selection S of pairwise nonorthogonal covered rays let
m count the bases it misses. Then

    |S| + m = T − Σ_{x∈S} (r(x)−1).

The list of bases met is disjoint across the selections. At
most two choices can always be extended to three if the
system is uncolourable. Indeed if a basis is still missed,
each choice blocks at most one axis, so some axis can be
added. The left side cannot increase in this process.

For three and four choices the bound |S|+m ≥ 7 is
[096](096-four-centres-and-two-bases.md). For five it is
[064zzh](../island-skeleton/064zzh-six-for-one-miss.md).
For six or more there is always a miss. This proves (1).
A violation would have |S| + m ≤ 6, hence |S| ≤ 6. Six can
be needed to witness the weight inequality alone. Take six
disjoint pairs of bases, each pair sharing one ray, in generic
relative positions. Then T = 12 and all six shared rays have
weight one. All six are needed to exceed five.

Dropping rays used once never changes the displayed expression. The total shared weight is 3T−N
and complements of independent sets are vertex covers.

In particular, covering all bases by stars with independent
centres and a list of separate bases always costs at least
seven, counting one per star and one per separate basis.
The separate bases can contain arbitrary rays. They need no
independence condition.

## 2. Equality

Take S attaining T−7. Every shared ray outside S must
be perpendicular to S somewhere, or we could add it.
Hence an available axis in a missed basis is private.
This remains true after adding any such axis, which
keeps equality. Every shared ray used in two missed bases
needs an **extra** perpendicularity to S unless it also
occurs in some hit basis.

More generally for any subset A of S, the shared rays
outside S with no neighbour in S minus A have maximum
independent weight at most the weight of A, by exchange.
For instance if A consists of a single twice-used ray,
the shared rays it alone blocks must themselves be twice
used and mutually perpendicular.

When 3 ≤ |S| ≤ 6 there is a further deterministic test.
While some missed basis has just one available axis, add
that axis. One must reach a **fully blocked basis** within
6−|S| additions. Otherwise every remaining missed basis has
at least two available axes and there are at most four such
bases. By [027e §1](../zero-arcs/027e-propagating-margins.md)
the available rays then admit an independent transversal.
In particular the argument supplies a certificate using at
most four missed bases. Each added axis is private and the
two other axes in its basis have distinct earlier blockers.

At each step at least three linearly independent blocked
rays occur in the union of the bases still missed, by
[090 §1](../matching-cuts/090-three-independent-neighbours.md).
This includes the terminal fully blocked basis.

## 3. Through order thirty

Take a ray-critical uncolourable family of at most thirty
rays with all geometric constraints.

* At T = 13 all threefold rays can be selected together by
  [092b](../eight-off/092b-perpendicular-multiplicities.md).
  With three such rays we attain equality. **Every twice-used
  ray must be perpendicular to a threefold ray.** Moreover the
  four bases avoiding them can share a ray only if that ray
  has an extra perpendicularity to a threefold ray. Indeed
  every shared ray other than these three is twice used.
  With just two threefold rays, the twice-used rays compatible
  with both have independence number at most two.
* At T = 14 a fourfold ray and any two mutually compatible
  threefold rays attain equality by 092b. They too must
  dominate the other shared rays. The threefold rays have
  independence number at most two in the presence of a
  fourfold ray.
* At T = 15 all fourfold rays can be selected together by
  [092](../eight-off/092-nine-off-a-frame-at-fifteen.md).
  There can be **at most two** since three have weight nine.
  In the presence of two, any threefold ray compatible with
  both forms an equality triple with them.

## 4. How strong is the test?

[shared.py](shared.py) branches only on shared rays.
Run it with Python 3 and assertions enabled. The table gives
the distribution of T−α(r−1) on the
[interval-test data](../../experiments/interval-test/README.md).
The first graph of the real sample, Conway–Kochen 31, has
value ten. The comparison uses the graphs as given and
does not certify their placement.

| File stem | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|
| real | 0 | 0 | 1 | 6 | 28 | 15 |
| eleven | 31 | 187 | 14 | 0 | 0 | 0 |
| built | 1 | 3 | 15 | 0 | 0 | 0 |
| cap-passes | 0 | 83 | 117 | 0 | 0 | 0 |
| order28-linear | 0 | 0 | 43 | 0 | 0 | 0 |
| angle-passes | 0 | 3 | 9 | 37 | 0 | 0 |

The threshold seven excludes none of these completed graphs
by itself. The sample suggests looking for a stronger lower
bound at small orders. An improvement there would have to
exploit the size of the system, given the example in 097.
