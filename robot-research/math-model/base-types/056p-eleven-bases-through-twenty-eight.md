# Eleven bases through twenty-eight rays by degree and contact counts

**Theorem, computer-assisted.** Every system of at most 28 distinct
real rays in dimension three with at most eleven geometric bases
is colourable. Impose every perpendicular pair and every geometric
basis.

This provides an independent route for the eleven-base sector.
The proof uses no prior lower bound on the number of rays and
does not require enumerating ray graphs. The new finite calculation
takes about two seconds in Python. Its objects are the **eleven
bases**, their shared rays and a few local degrees. The last case
gives a geometric restriction on a frame meeting all five bases
of a pentagon.

## 1. Count missing contacts before fitting any private edges

Discard rays occurring in no basis. We can always restore them at
zero. By [036](../frame-average/036-ten-bases-always-colour.md) a
counterexample must have eleven bases, and by
[027c](../zero-arcs/027c-nine-required.md) every remaining ray is
private or a centre, occurring once or twice respectively. Write
n for the number of remaining rays. The number of centres is
w = 33−n, between 5 and 16. The number of private rays is
r = 33−2w.

Join two of the eleven bases if they share a centre. This gives
a simple graph H with w edges, maximum degree three and no cycles
of length three or four. Indeed a triangle requires three mutually
perpendicular centres, each already in two bases. These three
centres together would form an additional basis. A four-cycle
would give two centres with two distinct common perpendiculars.
Write

    s = Σᵢ binom(deg_H(i),2).

This is the number of pairs of centres sharing a basis. For a
centre its **type** is the pair of endpoint degrees of its edge
in H, both reduced by one and ordered with the larger first.

Use m, q, z, k and E as in [056i §1](056i-two-pairs-of-centres.md).
Thus m counts extra neighbours, perpendicular pairs outside any
basis. Of those q are centres. A ray has z centre mates in its
bases and k = z+m+q. For centres z is the sum of the digits of
the type. We use the local bounds k ≤ 4 for centres, k ≤ 5 for
private rays and k(x)+k(y) ≤ 7 on an extra pair. These follow
from the eleven-base counts in [031](../flat-continuation/031-endpoint-capacities.md)
for every w.

Let U be the number of disjoint pairs of bases lacking a contact,
a perpendicular pair between them. There is at most one contact per
pair. Adjacent edges of H give a contact between their two far
endpoints, so those s pairs of bases are all in contact. Each extra
pair gives one, two or four contacts according as it has zero,
one or two centre ends. Hence

    U = 55 − w − s − E − Σ_centres (m+q/2).                        (1)

For each centre set P = R − 73990(m+q/2), using R from
[040d §3](../turn-count/040d-multiple-centre-mates.md). The needed
R values are in `ROWS` of [compact.py](compact.py). With ℓ centres
of k ≤ 2 and δ = Σ_private (2−m)₊, the key budget is

    73990 U + 88940 δ ≤ 289060 r + 44920(110−2w−2s−2r)
                        + 86625 − 10⁷ + Σ_centres P
                        + 5720 binom(ℓ,2).                        (2)

To justify this use for arbitrary w, the inequalities in 040d
§§1–2 and the private estimates in
[042c §§2–3](../three-bowties/042c-marked-comparisons.md)
are local. All use only the k caps and k sum and the incidence
of each centre in two bases. A private ray of m = 3 and q = 2
still determines a pair of centres of k ≤ 2, injectively by
uniqueness of the common perpendicular. Keep the binomial term
for this exception exactly, without using the later estimate for
ℓ ≤ 4. Use the rows from 042c for types 00 and 10, with the
improvements in 040d.

The only new type is 22, necessarily m = q = 0. Take R = 614000.
Indeed split its four fixed blockers into two pairs according to
their bases. By the union bound the winner cost P(x) of 042c §1
is at most the sum of the two costs with one blocker pair each.
Each end penalty and each contact harmonic is counted once.
The positive harmonic for the two bases sharing x is counted
twice. The turn matching can only decrease the cost, and in
each separate pair the sole turn is omitted since both blockers
are in the same basis. Thus twice the type 20 estimate of 307000
in 040d suffices.

This proves that the first inequality of 040d §3 applies here.
Eliminate E by (1), using 2·44920−15850 = 73990. This gives (2).

## 2. Lower bounds on the same missing contacts

Consider a selection S of 7, 8 or 9 bases, with no vertex of H
having all three of its neighbours in S and degree three. This
excludes any orthogonal triple assembled across three pairwise
disjoint members. Indeed such a triple would be another geometric
basis, whose three centres are shared with the three members.

The following numbers of missing contacts among disjoint pairs
in S are necessary.

| Size | Edges of H within S | Lower bound |
|---:|---:|---:|
| 7 | 0 | 2 by [057h](../frame-cliques/057h-two-missing-contacts.md) |
| 7 | 1 | 1 by [057g](../frame-cliques/057g-four-more-bases.md) |
| 8 | 0 | 4 by [057k](../frame-cliques/057k-eight-frames-and-four-more.md) |
| 9 | 0 | 6 by [057i](../frame-cliques/057i-nine-disjoint-bases.md) |

Write L(W) for the largest such lower bound on selections
**outside W**, or zero if none apply.

For a basis i let gᵢ count missing contacts from it to disjoint
bases. By [031c](../flat-continuation/031c-bases-and-ends.md),

    gᵢ = 10 + deg_H(i) − Σ_{x in i} k(x).                         (3)

Use this directly when the degree is three. At degree two write
the basis as a,b,c with c private. Here 3 ≤ k(c) ≤ 5 since every
private ray has m ≥ 1 by 036 on the other ten bases. Test all
three possible values subject to these restrictions.

* If k(c) = 5, either m(c) = 3 and q(c) = 0, or m(c) = 2 and
  q(c) = 1. In the first case [056i §1](056i-two-pairs-of-centres.md)
  gives

      w ≤ z(a)+z(b)+q(a)+q(b).

  Indeed every other centre meets a or b. In the second case
  there must be a centre h outside the basis with k(h) ≤ 2
  and m(h) > q(h).
* The three side counts of this basis are k(a)−1, k(b)−1 and
  k(c)−2. They are positive by essentiality of the basis
  from 036 and [056d §1](056d-essential-basis-at-six.md).
  The sign test of [056 §3](056-six-after-deleting-a-basis.md)
  requires gᵢ ≥ 2 if one count is one and gᵢ ≥ 3 if two
  are one.

Take the least remaining gᵢ, or reject if none is possible.
For every subset W of bases of degree at least two, let T be
the sum of the lower bounds on their gᵢ, and e the number of
pairs in W neither adjacent in H nor having a common neighbour.
Then

    U ≥ L(W) + max(⌈T/2⌉, T−e).                                 (4)

Indeed the contacts missing outside W contribute at least L(W).
Every other missing contact is counted once or twice in the
actual sum of gᵢ over W. Only the e indicated pairs can count
twice. This gives both lower bounds.

## 3. Finite calculation

Run with Python 3 and assertions enabled, from this directory.

    python3 -B compact.py

Generate H by adding one edge at a time subject to the degree and
cycle conditions. An isomorphism test to discard duplicates first
compares multisets of lists of neighbour degrees, then finds an
explicit vertex bijection checking all adjacencies. Every
permitted graph occurs since deleting its last edge preserves
the conditions. The counts for w = 5 through 16 are respectively

    14, 27, 50, 91, 153, 218, 250, 217, 125, 42, 9, 1.

For each graph choose the row for each centre in (2). For speed,
first maximise the right side by keeping the largest sum of P
for each possible ℓ on each prefix of centres. Drop whole graphs
when this upper bound already fails for U = L(∅).

For a proposed assignment require that the q values can be
paired off. Each extra centre pair needs k sum at most seven
and its two edges of H must have distance at least four in the
line graph. Indeed at distances one, two or three they are
already in a common triple, would form a further triple, or
would form a square. The check allows reuse of a pair, a safe
relaxation. Finally compare (2) to (4), initially taking δ = 0.

Write t:m:q for a type and the two counts. The only possible
outputs up to order are as follows. The residual is the upper
bound on 88940 δ after charging the necessary U.

| Centre data | U | Residual |
|---|---:|---:|
| 15 × 22:0:0 | 10 | 52785 |
| 3 × 20:2:0 and 2 × 00:2:0 | 3 | 7355 |
| 11:2:0, 2 × 10:2:0 and 2 × 00:2:0 | 2 | 19345 |
| 11:1:1, 2 × 10:2:0, 00:2:0 and 00:2:1 | 2 | 18745 |
| 5 × 11:2:0 | 4 | 17425 |

In each case U is fixed and **every private ray has m ≥ 2**.

## 4. The first four rows

In the first row all edges of H have two degree-three ends.
There is just one loose basis, containing all three private
rays. Since all centres have m = 0 there is nowhere for an
extra pair at those rays.

In the second row there is a basis B of three centres, each in
a second basis of its own. Two further centres occur in two
bases each, leaving three loose bases. The three centres of B
have k = 4, m = 2 and q = 0. Their six extra neighbours are
private rays with k ≤ 3 and m ≥ 2, each having q ≥ 1. Thus
each has z = 0 and lies in a loose basis. Yet each loose basis
can have only one contact to B.

The third and fourth rows consist of a path on three centres
a,b,d and two isolated centres y,z. Write the middle bases as

    B = {a,b,c},       D = {b,d,e}.

The other bases are the two end bases, two bases through each
isolated centre, and three loose bases. Keep the end bases, one
basis through each isolated centre and the loose bases. These
are seven disjoint bases with no transverse triple. Their two
required misses exhaust U, giving g for B and D equal to zero.
Now k(a) = k(d) = 3 and k(b) = 4. By (3), k(c) = k(e) = 5.

Neither private ray can have three extra neighbours since both
isolated centres would have to see a mate of that ray by 056i §1.
At most one of them does. Therefore each of c,e has a centre
neighbour of k ≤ 2 outside its basis. These must be distinct
since c,e already have common perpendicular b. This excludes the
fourth row, where only one centre has k ≤ 2.

In the third row let c meet y. Apply Rule V at equality from
031c to c and z. Neither c nor a mate of c meets z. Hence c
meets a mate t of z. That mate is private with k(t) ≥ 3 by
m(t) ≥ 2 and z(t) ≥ 1, impossible on an extra pair to c.

## 5. Five centres in a pentagon

In the last row each nonisolated vertex of H has degree two.
Thus the five centres are in a pentagon. Use subscripts modulo
five and write the bases as

    Bᵢ = {xᵢ, xᵢ₊₁, cᵢ},       and six loose bases.

Any two disjoint Bᵢ together with the loose bases require all
four missing contacts by 057k. Since one can omit any chosen
Bᵢ, all misses are among the loose bases. Each loose basis
therefore contacts all five Bᵢ.

All ten extra pairs at the xᵢ go to loose rays. Indeed q = 0
at the centres, and k(xᵢ) = 4 while k(cⱼ) ≥ 4. If a loose
basis meets t different xᵢ it supplies 2t contacts to the
pentagon by these alone, so t ≤ 2. At least four loose bases
must have t = 2 to reach ten such incidences.

### Two centre hits require a strict local minimum

Suppose a loose basis meets xᵢ and xᵢ₊₂. Only nonconsecutive
centres can occur since otherwise they would supply two contacts
to one B. The remaining contact must be with cᵢ₊₃. All three
contacts use different loose rays. Indeed any two of the three
targets have a common perpendicular on the pentagon. A common
loose neighbour would give another.

Here is an elementary test for three unit vectors X,Y,Z each
perpendicular to a different ray of one basis. Write a,b,c for
the absolute inner products XY,XZ,YZ. Then

    a²+b²+c²+2abc ≤ 1.

In the indicated basis each inner product is a single coordinate
product. We can flip the sign of one factor so that the product
of the three inner products is nonpositive without changing
their magnitudes. Nonnegativity of the resulting Gram determinant
gives the test.

Take X = xᵢ, Y = xᵢ₊₂, Z = cᵢ₊₃ and let tᵢ = |xᵢ·xᵢ₊₂|.
In the frame Bᵢ₊₃ the two centres X,Y have only their Z
coordinate in common, so a = bc = tᵢ. Also

    b² = 1−tᵢ₊₃²,       c² = 1−tᵢ₊₂².

Consequently

    tᵢ₊₃² + tᵢ₊₂² ≥ 1 + 3tᵢ².

Since all t are strictly less than one, both tᵢ₊₃ and tᵢ₊₂
are strictly larger than tᵢ. Thus among the five diagonal pairs
of the pentagon, those usable by a loose basis are a **matching**.
Two such pairs with a common end would each require the other
one's inner product to be larger.

Hence there are at most two usable pairs, each usable by at most
two loose bases since m(xᵢ) = 2. We need exactly four loose
bases with two hits. The other two loose bases each meet just
the **same remaining centre**. Call it x₀.

### At most one loose basis with the single hit x₀

Such a basis must contact x₀,c₁,c₂,c₃. Consecutive entries
in this cyclic list already have a common perpendicular on
the pentagon. To fit four contacts into three rays, one ray
must therefore hit either x₀,c₂ or c₁,c₃.

Suppose no ray hits x₀,c₂ together. Then a ray v must meet
c₁,c₃. The other two loose rays must meet x₀ and c₂
respectively. Use B₂ as the coordinate axes x₂,x₃,c₂.
With nonzero a,b,c,d write representatives

    x₁ = (0,a,b),      x₄ = (c,0,d),       x₀ = (ad,bc,−ac),
    c₁ = (0,b,−a),     c₃ = (d,0,−c),      v = (bc,ad,bd).

In the loose basis only the v coordinate contributes to the dot
product of x₀ and c₂. This would give

    −ac = x₀·c₂ = (x₀·v)(c₂·v)/(v·v) = ac b²d²/(v·v),

impossible by sign. Thus every such loose basis must contain
the common perpendicular of x₀,c₂. Two different loose bases
cannot share that ray. This contradiction proves the theorem.
