# Nine starting rays on 29, ten on 30

**Theorem.** Suppose a ray-critical real KS system has n = 29 or
30 rays, T = 11, 12 or 13 bases, and every ray lies in at most two
bases. Count all orthogonalities. Some base B gives a coordinate
frame in which **at most n−20 further rays generate the entire set
by common perpendiculars**. These rays can all be taken interior,
with no zero coordinates. Up to rotation this leaves at most 18 or
20 real parameters respectively. To reconstruct the interior rays we
need only the bases and the neighbours of the three axes. Recovering a
discarded plane ray may also use one of its interior neighbours. No
step uses extra pairs between interior rays.

This covers the flat cases central to the
[search cost discussion](../../for-math-model/004-flat-structures.md).
There is no enumeration of the base structures in the proof. A
discrete search still has to discover the reconstruction instructions
or supply a covering family of them. The theorem does not assert an
overall ray lower bound or a speedup.

## The two counts

Use [033](033-frame-forest.md) throughout. Let m(x) count extra
neighbours and k(x) count bases at x. Put

    D(B) = Σ_{x in B} (m(x) + k(x) − 1).

The [peeling construction](033-frame-forest.md#saving-one-starting-ray-per-base)
uses n−2−T−D(B)+h starting rays besides the axes, where h bases
were ignored during peeling. Thus we want a B with

    D(B) − h ≥ 18 − T.

Make a graph G on the T bases. An edge represents a shared ray.
Write w = 3T−n for its edge count and W for the number of unordered
pairs of incident edges, summed over all vertices. G is simple,
subcubic and of girth at least five by the
[flat incidence argument](../flat-data/README.md#completeness).
Every ray occurs in some base by minimality.

The second count is an average over **all directions**. With
A = 155524 in units of 10⁻⁷ we have

    65 ≤ Σ_B D(B) + 2(W−w).                         (1)

To see this, choose a uniform unit direction p. Each base has a
winner of greatest absolute projection, almost surely unique. Take
all shared rays winning somewhere, then the private winners in
the bases still uncovered. Every base is met. A conflict outside
bases uses an extra pair. A conflict within a base uses two shared
rays. In either case charge the weaker selected endpoint.

By [011](../twelve-bases/011-bowtie-bound.md), the probability of
winning a given base but losing to a given perpendicular outside it
is at most A. Thus an extra neighbour costs at most k(x)A, by summing
over wins. A shared mate in a base costs a shared ray at most A,
since that ray must win the other base. Write z(x) for the number
of shared mates of a shared x. Its total charge is at most
(2m(x)+z(x))A. Summing z gives 2W. Also Σ D = Σ km + 2w.
The sum of charges has to reach 10⁷, since the system always has a
conflict. Now 64A = 9,953,536 < 10⁷. This proves (1).

We need three small refinements only at T = 11.

* A private ray with m ≥ 3 saves at least A−26240 from the linear
  estimate by the private increments of 011.
* A shared ray with m+z = 3 costs at most 562926, from the
  two-base bound U(3) in [013](../flat/013-flat-pair-budget.md#winners).
* If m+z ≥ 4, U(m+z) ≤ (m+z)A by that same bound. The saving is
  at least mA.

These simultaneously bound the probability of a charge at each ray.
The check of constants is in
[check.py](check.py).

## What can prevent peeling

Peeling is done for a fixed B. If it gets stuck, all rays still
occurring belong to two remaining bases. Thus each connected
component of the remaining incidence problem gives a subgraph K
of G. Its vertices are the remaining bases and its edges are the
remaining interior rays. All degrees are two or three. Each K is
disjoint from B and its neighbours in G, since bases through an
axis were removed initially.

K cannot be a cycle, since then every base in it is a side base,
giving a cycle of side edges on the interior rays, contrary to
[033](033-frame-forest.md#the-flip-and-its-descent). Hence K
has an even, positive number of trivalent vertices. It has at
least seven vertices and eight edges. Indeed with p vertices and
a trivalent vertices it has p+a/2 edges and p+2a two-edge paths.
Their endpoint pairs are all distinct and disjoint from the edges
by the girth condition. Thus

    p(p−1)/2 ≥ 2p + 5a/2,

which excludes p ≤ 6 for a ≥ 2. Thus peeling never gets stuck
when T ≤ 12, since w ≤ 7.

## Eleven and twelve bases

For a forest with c nontrivial components and a trivalent vertices,

    W−w = a−c,     w ≥ 2a+c.

This follows from the degree sum. A component with a single cycle
can be built by adding trees to a cycle of length at least five.
The cycle itself has W−w = 0. Each new leaf increases W−w by at
most one. An isolated edge starts with W−w = −1.

With twelve bases w ≤ 7. A component with more than one cycle
would leave a K as above after removing leaves, requiring at least
eight edges. Therefore W−w ≤ 2. By (1), 5·12 + 4 < 65 rules out
D(B) ≤ 5 for every B. This gives the required six.

With eleven bases w is three or four. The forest formulas give
W−w ≤ 0. If W−w < 0, (1) gives a frame with D ≥ 7. In equality
there is one nontrivial component, a three-edge star with possibly
one edge subdivided.

Suppose all D ≤ 6. The total allowance is at most 66A, only
264584 above 10⁷. Each missing unit of D costs A of this slack.
In the central base the three shared rays have z = 2,2,2 or
z = 2,2,3. Any of them with m ≥ 2 saves at least 2A, impossible.
So each has m ≤ 1.

Consider a direct arm, with shared ray of z = 2. If its m = 0,
the central base has D ≤ 5. The leaf base on this arm either also
has D ≤ 5 or its two private rays need at least five extra contacts
between them, so one has m ≥ 3. Either way the saving is at least
A + (A−26240) > 264584. Thus each direct arm has m = 1 and saves
at least 4A−562926.

With a subdivided arm, its central ray has z = 3. If m = 0 then
the central base has D ≤ 5. If m = 1 the ray itself saves A.
With no subdivision, all three shared rays have m = 1, so Σ D =
Σ km + 2w is odd. Indeed Σ m is even and the shared rays contribute
three extra to Σ km. Thus Σ D ≤ 65. In either case there is a
saving of at least

    A + 2(4A−562926) = 273864 > 264584.

This proves the claim at eleven bases.

## Thirteen bases

We have w ≤ 10 and want D(B)−h ≥ 5. If G has only tree and
single-cycle components, then W−w ≤ 5. Indeed with any cycle
present at least five edges are used by cycles, and otherwise
the forest formulas suffice. Peeling always finishes and (1)
gives the claim.

Otherwise remove all leaves and isolated vertices from G repeatedly.
The remaining core K has minimum degree two. It has only one
component, since a component with two cycles already needs eight
edges, leaving too few for any further cycle.

K has exactly two trivalent vertices. To see this, suppose it has at
least four. Then p ≤ 8 by the edge count, and p ≥ 8 by the path
count above. So K has four trivalent vertices, four bivalent ones,
and ten edges. Two trivalent vertices must be adjacent, since
otherwise twelve incidences would have to fit in the eight slots
of the bivalent vertices. Their four other neighbours are distinct
and mutually nonadjacent by girth. Each of the two vertices left
can touch at most one neighbour on each side, again by girth.
To reach ten edges the last two must be adjacent and must use all
four contacts, giving each of the four neighbours one contact
(otherwise a triangle occurs). This is the two stars joined by
a perfect matching, excluded geometrically by the hand argument
for [obstruction A in 022](../loose/022-flat-realizations.md#the-four-obstructions-by-hand).

Every obstruction to peeling is now this same K. Indeed it is
contained in the core and needs both trivalent vertices with all
their edges. Each bivalent vertex reached forces its other edge
too. By connectedness the entire K is present. One ignored base
of K therefore suffices to finish peeling.

Call B bad if peeling gets stuck. A bad B cannot be in or adjacent
to K. Write e for the edge count of K and d for the number of
edges from K to the rest of G. Here e ≥ 8 and 0 ≤ d ≤ w−e ≤ 2.
In K itself W−w = 3. Each attachment edge adds one to this
difference, since it creates a leaf at a previously bivalent vertex
of K. At most one further edge can remain after an attachment.
It either creates an isolated edge or extends a leaf, adding at
most zero. With no attachment the remaining at most two edges
form a forest and add at most zero as well. Hence

    2(W−w) ≤ 6 + 2d.

Suppose no frame achieves the target. Then D ≤ 4 on good frames
and D ≤ 5 on bad ones. Choose a bivalent vertex of K with no
attachment. There are at least five bivalent vertices and at
most two attachments. Its base A contains two shared rays
represented by the two edges of K and a private ray y.
As A is good, D(A) ≤ 4. Each other term in D(A) is at least one,
so m(y) ≤ 2.

For every bad frame B, y must be in a coordinate plane of B.
Indeed both shared rays of A are still present at the obstruction,
so if y had been interior it could never have been peeled while
retaining A. It would still be a private ray there, impossible.
The perpendicularity of y to a frame ray must be an extra pair,
since y is private and A and B have no common ray.

Thus at most two neighbours of y must between them belong to
every bad frame. They cover at most two bases plus one per
neighbour shared between two bad bases. Each such sharing is an
edge entirely outside K, so there are at most w−e−d of them.
The number of bad bases is at most 2+w−e−d. We get

    Σ D + 2(W−w) ≤ 4·13 + 2+w−e−d + 6+2d
                  = 60 + (w−e) + d ≤ 64,

contradicting (1). This finishes the proof.
