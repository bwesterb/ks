# Counting each shared ray once in the candidate experiment

**Theorem.** Take an uncolourable family of T listed bases on n
covered real rays in dimension three. Impose at most one 1 per
orthogonal pair. Assume flatness, so every ray occurs once or
twice. Let H be the graph of bases, one edge per shared ray.
A contact is a pair of disjoint bases with a perpendicular pair
across them. Write N for the number of contacts.

* If n ≤ 30 and H is bipartite, **N ≥ 36**, with no limit on T.
* If n ≤ 31 and 3T−n ≤ 13, **N ≥ 35**. This includes all flat
  14-base families on 29 and 30 rays.

The second result extends [045b](045b-odd-cycles.md) in the flat
case. The new ingredient is a reduction to a choice of parity on
each path of candidate rays. This also yields the two inequalities
below for general n,T. The bounds on *extra pairs* improve most
when few have shared endpoints. The comparison in §6 quantifies
this limitation.

## 1. Quantities for the search

An extra pair lies in no listed base. At a shared ray x let aₓ ≤ bₓ
be the two numbers of other shared rays in its two bases. Put
zₓ = aₓ+bₓ. Write mₓ for the number of extra neighbours at any ray.

    E = number of extra pairs,
    M = Σ_shared mₓ,             B = number of extra shared-shared pairs,
    W = Σ_shared zₓ / 2,         L = Σ_shared (2−bₓ),
    P = Σ_private (mₓ−2)₊,       s = min(M,L),
    o = number of simple odd cycles of H.

As in [029b](../lower-extras/029b-unequal-bases.md), W counts pairs
of shared rays lying in a common base. The following identity counts
the contacts,

    N = E + W + M + B.                                           (1)

Indeed an extra pair contributes one, two or four contacts according
to how many endpoints are shared. Each of the W pairs supplies a
contact between the other two bases. These account for all contacts
and none can coincide by the uniqueness of a contact's perpendicular
pair.

The two necessary inequalities are

    10⁷ ≤ 311048(E+W) + 79420 s − 129284 P,                      (2)
    10⁷ ≤ 290900 E + 290210 W + 103213 M + 54006 s
          − 2540 P + 48530 o.                                   (3)

When just the totals are known, use P ≥ (2E−M−2p)₊ where p is the
number of private rays. The bound (2) records the winner estimate
with its degree savings, and (3) uses the new candidate count.

## 2. Winners

Use the rule of 029b, choosing every shared winner and then the
private winners in bases still unhit. At x take the event of winning
some base but losing to an extra neighbour, or at a shared ray
also to a shared mate. The probabilities sum to at least one.
In units of 10⁻⁷ put A = 155524 and C = 39710.

At a private ray use the bound of
[011](../twelve-bases/011-bowtie-bound.md),

    A mₓ − 129284 (mₓ−2)₊.

At a shared ray use the smaller of the estimate in 029b and a
union bound on individual blockers,

    A (mₓ+zₓ) + 2C min(mₓ, 2−bₓ).

Indeed a shared mate can cost at most A since it must beat a
winner of the opposite base. One extra neighbour costs at most
A+2C by [013](../flat/013-flat-pair-budget.md). Sum these estimates
and bound the sum of minima by s. This proves (2).

## 3. Paths and cycles of candidates

For a uniform direction u, retain the candidates |u·x| > 1/√3.
Ignore ties as in [045](045-two-averages.md). Form a graph K on
the candidate **rays**, placing an edge between the two candidates
of every base that has two. Mark each vertex which is the only
candidate of some base. It must be selected. A private vertex has
degree zero or one and is marked precisely at degree zero. A shared
vertex has degree zero, one or two and is marked precisely below
degree two.

At each candidate x let rₓ count the extra neighbours which are also
candidates. Use these charges in ordinary units.

| Vertex | Charge |
|---|---:|
| Private and marked | rₓ/2 |
| Private and unmarked | (rₓ−1)₊/2 |
| Shared | rₓ/2 plus 1/2 if marked and joined in K to a shared ray |

Other rays pay zero. We claim the sum is at least one unless K
has an odd cycle.

Indeed each path or even cycle must choose one of its two parity
classes. A marked endpoint fixes the choice. Two marked endpoints
which disagree already give the required unit of charge, since
each is shared and has a shared neighbour on the path. This includes
a path consisting of one edge. An isolated vertex is simply forced.

In the remaining case use the available parity classes as options
for each component. An extra pair forbids choosing the classes
containing both endpoints. Discard constraints with an unavailable
endpoint or requiring opposite classes of the same component. An
extra pair within one available class forbids just that class.

As in the Hall argument of 045 choose a smallest unsatisfiable
subcollection of components, keeping the prohibitions within it.
If e counts those prohibitions and b counts the components with
two available classes, then e ≥ b+1. The proof in 045 applies
unchanged to a prohibition on a single class, which can be assigned
only to its own component. Count two incidences for each prohibition,
even within one class.

* A two-choice component has at most two private endpoints. Thus
  the charges cover half its incidence count minus one.
* A forced component needs half its incidence count with no
  subtraction. This holds immediately except possibly for an
  unmarked private endpoint in the selected class. Its path runs
  from a marked shared vertex and has positive even length, since
  the private endpoint is also selected. The first step therefore
  reaches a shared vertex. The extra half at the marked end covers
  the possible subtraction at the private end.

Summing gives at least e−b ≥ 1. Every odd cycle in K gives an odd
cycle of H with all its edge rays candidates, since each step
uses a different base. By (1) of 045b the expected sum of the
charges is at least

    1 − o (3√2−4)/16.

## 4. Combining the averages

At a private ray the charge is exactly the candidate charge of 045
with one mark per **extra neighbour**, regardless of its number of
bases. Thus (3) of 045b bounds the mixture with weights 17/25 on
winners and 8/25 on candidates by

    145450 mₓ − 2540 (mₓ−2)₊

in units of 10⁻⁷. At a shared ray the expected candidate charge in
the same units is at most

    446582 mₓ + 122963 zₓ.

An orthogonal pair are both candidates with probability
h₀ = (2−√3)/3. For the additional half charge fix a shared mate
and require both rays to be candidates, with neither mate in the
other base of x a candidate. In the notation of 045 this has
probability at most h₀−2h(π/4), exactly the one-mark correction
from one occupied quarter.

Sum the mixture. The 2E−M private extra ends have coefficient
145450. At a shared end use (17A+8·446582)/25, at each of the
2W shared mates use (17A+8·122963)/25, and add 17·79420 s/25.
The odd cycle allowance is at most 48530 o. Rounding upwards gives
(3).

## 5. Contacts at small orders

By [041](../matching/041-shared-rays.md), M ≥ 1 when n ≤ 31.
For n ≤ 30 and H bipartite,
[041b](../matching/041b-one-exceptional-ray.md) gives M ≥ 2.
Indeed a minimal sublist still has a bipartite graph of bases,
and degree at least five at a shared ray requires an extra
neighbour in the original family.

Use s ≤ M in (3) and substitute (1). We have

    10⁷ ≤ 290900 N − 133681 M − 690 W − 290900 B
          − 2540 P + 48530 o.                                   (4)

When M ≥ 2 and o = 0 this gives N ≥ 36. When M ≥ 1 and o ≤ 5
it gives N ≥ 35.

Now take n ≤ 31 and w = 3T−n ≤ 13, and suppose N ≤ 34. Then
o ≥ 6. By (2) we have

    10⁷ ≤ 311048 N − 231628 M − 311048 B,

so M ≤ 2 and B = 0, since B ≥ 1 requires M ≥ 2.

**A component with many cycles.** The graph H has w edges, is
subcubic and has girth at least five. A connected component of
cycle-space dimension d ≥ 1 has at most 2^(d−1) odd cycles by
linearity of parity. At most two components contain cycles,
since three would use at least 15 edges. If there are two, each
has at most eight edges and dimension at most two by §5 of 045b.
Thus one component has dimension at least four.

Delete leaves in that component until minimum degree two. Write
v,e for the remaining vertex and edge counts. Then

    v+3 ≤ e ≤ 13,       v(v−1) ≥ Σ deg² ≥ 4v+30.

The last inequality uses at least six degree-three vertices.
Thus v = 9 or 10. For v = 9 remove a minimum-degree vertex.
When e = 12 that degree is two, and when e = 13 it is at most
three. Either way at least ten edges on eight vertices remain.
This is impossible by §5 of 045b. To see the reduction there,
a vertex of degree at most one would leave at least nine edges
on seven vertices, contradicting Σ deg² ≤ 42 by Cauchy–Schwarz.
With minimum degree two there is only one component, and §5
applies.

Hence v = 10 and e = 13. All other bases are loose. There are at
most four of them since 3T ≤ 31+13.

**A perfect matching.** The ten-vertex component has a perfect
matching. Otherwise the matching lemma of 041 gives a set S of
size s with at least s+2 odd components after deletion, by parity.
We must have 1 ≤ s ≤ 4.

* For s = 1 there are no singletons by minimum degree two. There
  must be three paths of order three. The two leaves of any path
  have a common neighbour in S, giving a square.
* For s = 2 at least two components are singletons and both must
  be adjacent to both members of S, again a square.
* For s = 3 at least four singletons each need two neighbours in
  S. A pair repeats, giving a square.
* For s = 4 there are six singletons and at least twelve edges
  into S. This fills the degree budget of S and leaves no place
  for the thirteenth edge.

Choose the five shared rays of a perfect matching. They are
independent since B = 0. At most two private rays in the loose
bases have to be avoided because M ≤ 2. To set both to zero,
prescribe their common perpendicular to be one. For just one use
any perpendicular, and with none use any ray. The prescribed ray
can be adjoined for the purpose of this colouring and then ignored
if outside the loose bases. By
[025b](../cap-cover/025b-seven-cannot-cover.md) this succeeds since
at most four loose bases remain. The combined selection is a
colouring, a contradiction.

## 6. What the bounds change in a search

Run `python3 -B flat.py` from this directory. The script checks
the new constants, using [odd.py](odd.py) and the winner inequalities
of 011, 013 and 029b as previous inputs to the proof. The counts
use the graph generator of [flat-data](../flat-data/check.py).
No census is needed for either theorem.

At a known value of M, how often does (3) alone require more
extra pairs than the M-independent integer bound of 029b?

| n | T | Flat patterns | M = 2 | M = 4 | M = 6 |
|---:|---:|---:|---:|---:|---:|
| 29 | 12 | 53 | 53 | 52 | 29 |
| 30 | 12 | 28 | 28 | 26 | 15 |
| 29 | 13 | 426 | 426 | 409 | 210 |
| 30 | 13 | 218 | 218 | 209 | 112 |
| 29 | 14 | 3480 | 3475 | 3135 | 1312 |
| 30 | 14 | 1913 | 1912 | 1800 | 769 |

These are comparisons of bounds. A listed value of M need not be
attainable. If M is left free, **the lower bound on E alone does
not increase** over 029b in these rows. There is a gain on N
without fixing M. Use M ≥ 1 or 2 as in §5 and B ≥ 0, minimize the
integer lower bound on E+W+M over M, and include the proved floors
35 and 36.

| n | T | Higher N than using (2) alone | Patterns at N ≥ 36 | Largest lower bound on N |
|---:|---:|---:|---:|---:|
| 29 | 12 | 20 | 51 | 42 |
| 30 | 12 | 17 | 27 | 41 |
| 29 | 13 | 345 | 356 | 39 |
| 30 | 13 | 185 | 187 | 39 |
| 29 | 14 | 3470 | 1565 | 38 |
| 30 | 14 | 1905 | 1134 | 38 |

These are potential filters for branches with restricted endpoint
or contact counts. They are not timing measurements. For the
direct search measurements see
[029c](../lower-extras/029c-forced-pairs.md).
