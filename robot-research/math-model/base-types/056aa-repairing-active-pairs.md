# At most two pairs with a choice of contact degree one

**Theorem, computer-assisted.** Suppose nine listed orthogonal triples
of distinct real rays in dimension three forbid a prescribed ray x
at one. Impose all perpendicular pairs. The nine triples are distinct
and miss x by [027c](../zero-arcs/027c-nine-required.md). Call the
rays in them nonorthogonal to x **active**. Deleting the inactive
rays leaves nine contexts, each either a pair or a triple.

A **contact** joins two perpendicular active choices that can be
taken from two disjoint original triples. Count a given pair of
choices only once. The contact degree of an active ray is its
number of distinct partners in these contacts. Then

* every active ray has contact degree at least one,
* **at most two pair contexts have an endpoint of contact degree
  one**, even when endpoints can also occur in full contexts.

Here are stronger numerical conditions. Let b count the pair
contexts, m the contacts. Given f pair contexts each with some
endpoint of contact degree one, m is at least the entry in the
column for f. The f = 3 column contradicts m ≤ 36. A dash means
there are too few pairs to ask.

| b | f = 1 | f = 2 | f = 3 |
|---:|---:|---:|---:|
| 1 | 20 | — | — |
| 2 | 19 | 30 | — |
| 3 | 17 | 29 | 40 |
| 4 | 15 | 27 | 39 |
| 5 | 13 | 26 | 38 |
| 6 | 12 | 27 | 44 |
| 7 | 15 | 33 | 50 |
| 8 | 21 | 38 | 56 |
| 9 | 27 | 44 | 61 |

The proof repairs any number of pair contexts simultaneously.
For each one, enlarge the arc of one endpoint to cover everything
missed by the other. The extra cost per contact at that endpoint
is approximately half the former miss bound of the pair.

## 1. Selection and contacts

Any two disjoint orthogonal triples have at most one perpendicular
pair across them. Two contacts using a common slot would identify
that slot with one of the opposite triple. Two contacts using
different slots at both ends would give a square. Thus m ≤ 36.

By [044](../winner-contact/044-simultaneous-winners.md), any set
of active choices meeting every context but containing no contact
would suffice. Indeed rank these choices above other active rays,
inactive rays last. Give each triple its strongest ray, breaking
ties globally, then process these winners from weakest to strongest,
selecting each unless already blocked. A missed triple would have
lost its winner to an earlier one on a disjoint triple.

Consequently each active choice u has positive contact degree.
Otherwise omit one triple containing u. Meet the other eight with
x selected, by 027c, and add u to the active choices of this
colouring. They meet all nine contexts with no contact.

## 2. Enlarging one arc of a pair

Use the azimuth arcs of [027b](../zero-arcs/027b-eight-contexts.md),
orienting each active ray towards x. Write c for squared overlap
with x. Each table row has probability p/P and assigns a ray of
height c an arc of half-width π w(c)/p centred at its azimuth.
A uniform point on the circle selects all rays whose arcs contain
it. A zero width always means unselected. The width is piecewise
linear on knots i/N, with N = 48. A row of activation index e > 0
has w(c) = 0 for c ≤ e/N. Always 2e < N.

For any pair context the heights sum to one and the azimuths
are opposite. Choose one endpoint of each of the f pairs and
mark it. These endpoints are distinct. A shared endpoint of two
pairs would determine the same inactive completion in both
triples, since it and x have a unique common perpendicular.
That would identify the two triples.

Modify the widths in each row.

1. For **every** ray with c ≥ 1−e/N and e > 0 set the width to p.
   This cannot introduce any new simultaneous selection on a
   perpendicular pair. Every neighbour has height at most e/N.
2. Keep width zero at c ≤ e/N. At each marked ray with
   e/N < c < 1−e/N use

       max(w(c), p−w(1−c)).

Now every marked pair is met, and no context loses coverage.
A marked ray in a full triple uses the same enlarged width there.
It remains to price the new simultaneous selections on contacts.
No independence between the repairs is assumed.

## 3. Pricing a contact

Let c,d be heights of a perpendicular pair and let their projected
angular separation be π Δ, where Δ is D(c,d) in 027b. For a row
of weight p and width sum s the weighted overlap is at most

    F(s) = max(0, (s−pΔ)/2, s−p).

As in 027b, sum the bounds and divide by P. Suppose one endpoint
is marked, taken first. Put

    s = w(c)+w(d),         t = p−w(1−c)+w(d).

With both endpoints marked use the maximum of the following three
values for t.

    p−w(1−c)+w(d),    w(c)+p−w(1−d),    2p−w(1−c)−w(1−d).

These are the sums obtained by replacing at least one width.
The new overlap bound is at most

    max(F(s),F(t)) ≤ F(s) + ½ max(0, t−s, 2(t−p)).                 (1)

This follows term by term from F. Use (1) only when c,d are
at least the activation threshold, with the original widths in
s,t. Outside this region the overlap remains zero. At a positive
threshold itself it is also zero.

The old sums of F have the upper bound Q(c,d) of 027b. Add the
increments on the right of (1). On each triangle of the grid of
constant c, d and c+d, Q is affine and each increment is convex,
as a maximum of affine functions. When checking the vertices,
include the increment at equality with the activation threshold.
This also bounds limits from either side. Hence only grid
vertices need to be tested.

Use L,B,C,P from 027b, respectively the lower hit weights for a
triple and pair, the upper ordinary contact cost and total row
weight. A contact with j marked endpoints costs at most C+jD,
where this D denotes an increment in weight. The last two columns
are the maxima of **twice** the upper bound from (1) with Q used
for the old sum.

| Table | C | D | j = 1 | j = 2 |
|---:|---:|---:|---:|---:|
| 3 | 485674784 | 5726800000 | 12424887122 | 23878424672 |
| 4 | 445812166 | 5605600000 | 12102803746 | 23313983160 |
| 5 | 314758474 | 5392300000 | 11412248999 | 22198625514 |

If the marked endpoints have total contact degree q, the necessary
union bound is

    (9−b)L + (b−f)B − (8−f)P ≤ mC + qD.                           (2)

Indeed the other 9−f contexts incur their usual miss bounds and
all contacts together cost at most the right hand side. For the
table at the start q = f. Run `python3 -B pair_repairs.py`
in this directory. The [checker](pair_repairs.py) first reruns
the three checks in 027b.

## 4. A geometric cost in a twelve-base system

Now suppose every ray is covered by one of **twelve geometric
bases** and the family is uncolourable. Require all pairs and
bases. Suppose x occurs three times and all other rays occur
once or twice. Take the nine bases missing x, which forbid it at
one. The upper bound b ≤ 4 holds through thirty rays by
[024d](../single-centre/024d-five-untouched.md).

Let w count the twofold rays and H count those among the mates of
x. Then w = 34−n, with n the number of rays. Let U count pairs of
the nine bases disjoint and without an active contact. Let M count
incidences at active twofold rays of extra pairs with both endpoints
active. Here **extra** means outside every geometric basis. Then

    m + U + M ≤ 36−(w−H).                                       (3)

Indeed w−H pairs of the nine intersect. An active extra pair
ab represents r(a)r(b) distinct pairs of disjoint bases, of
which M accounts for r(a)+r(b)−2 beyond one. A perpendicular
pair occurring in a basis can also represent a contact, for
example if both rays occur in other bases. Count these contacts
just once. There is no duplication between different contacts.

Consider any pair context with endpoint u of contact degree one.
Write F = (u,v,h) for the corresponding geometric basis, with h
perpendicular to x. Define a = 1 if x,h are mates, zero otherwise.
In the notation of [056y](056y-the-cost-of-a-common-mate.md),

    r(v) + k(v) ≤ 5+a.                                           (4)

In fact v and x have common perpendicular h, so 056y gives 6+a.
Equality would force two distinct contributions outside F at u,
each a private extra neighbour or a twofold mate. Each gives an
active contact at u. The contributing ray is active, since u has
no neighbour perpendicular to x except h. For a private extra
neighbour its basis is disjoint from F. For a twofold mate the
basis away from u must be disjoint from F. Otherwise that mate
and u would have another common perpendicular in F, impossible
since their common basis is different from F. Thus equality
contradicts the contact degree one.

Put d = 1 if the unique contact at u is an extra pair to a
twofold ray and zero otherwise. The number of other disjoint
bases receiving active contacts from F at u is at most 1+d.
Indeed a contact within a geometric basis can use only a basis
away from the common one on each end.

The number of bases disjoint from F among the nine is

    8 − (r(u)−1) − (r(v)−1) − (r(h)−1−a).

Among these at most k(v)−(r(u)−1)−(r(h)−1) receive a contact
from v. Subtract this and 1+d. Using (4), F alone accounts
for at least

    8 + a − r(v) − k(v) − d ≥ 3−d

missing contacts in U. For two different such F the counts can
overlap in just one pair of bases. Their two d terms sum to at
most M, since the low endpoints are distinct and even a mutual
contact contributes both incidences when both are twofold.
Consequently

    f ≥ 2    implies    U + M ≥ 5,       m ≤ 31−w+H.              (5)

For b = 2 this excludes f ≥ 2 on both 29 and 30 rays because
H ≤ b and the table requires m ≥ 30. For b = 3 and f ≥ 2 the
table requires m ≥ 29. Thus there must be at least three twofold
mates of x at order 29, and at least two at order 30.

In particular, when all neighbours of x are private through
these two orders, 056y §5 gives b = 2 or 3 under ray criticality.
**All but at most one** of these pair contexts have both endpoints
of contact degree at least two.
