# Three threefold stars and one twofold star

Consider a ray-critical uncolourable family of **29** distinct
real rays in dimension three with exactly twelve bases. Include
all perpendicular pairs and all geometric bases.

**Theorem, computer-assisted.** At most two rays occur in three
bases each. Together with [056q](056q-three-threefold-stars.md)
this holds at either order 29 or 30.

Each ray occurs in one to three bases by criticality and
[027c](../zero-arcs/027c-nine-required.md). There are seven more
occurrences than rays. If three rays occur three times, exactly
one more occurs twice. Call the former the high centres C and
the latter the ordinary centre h. The other 25 rays are private.
By [056n](056n-two-threefold-rays.md) no two high centres share
a basis.

We use a consequence of the frame rules at **both** kinds of
centre, then count contacts between the stars and the remaining
bases. For the angular bound we use the local checks already
made in [042c](../three-bowties/042c-marked-comparisons.md)
and 056q. Only the arithmetic of 39 rows is new.

## 1. Local geometry

Let s count mixed bases (x,h,B) with x high. Thus 0 ≤ s ≤ 2.
Write B also for the set of their private rays, W for the other
private rays with a high mate, H for the private rays with h as
their only centre mate, and L for the private rays in the 1+s
loose bases. Put Y = W ∪ B and X = H ∪ L. The sizes are

    |Y| = 18−s,        |H| = 4−2s,        |X| = 7+s.

As in 056q write r for multiplicity, m for degree in extra
pairs, and now t for the sum of the multiplicities of extra
neighbours. Put k = t plus the sum of r−1 over mates. At private
rays W,B,H,L the added terms are 2,3,1,0 respectively. At a
high centre add one if in a mixed basis and zero otherwise.
Write b = m(h) and p for the number of high extra neighbours
of h. Then k(h) = 2s+b+2p.

Use k ≤ 7−r and k(u)+k(v) ≤ 8 on extra pairs as in 056n.
Private rays have m ≥ 1. At a high centre m plus the number
of centre mates is at least two. Otherwise delete its three
bases, meet the other nine with its only remaining neighbour
zero if necessary, erase the private mates, and select the
centre as in 056q. Hence k ≥ 2 and m ≥ 1 there, with m ≥ 2
outside a mixed basis.

If s ≤ 1 then b ≥ 1. To see this suppose b = 0. At s = 0
select h and erase its private mates after deleting h. At
s = 1 delete B from the mixed basis. If the basis is missed
in the resulting colouring, switch h on and erase its private
mates in the other basis. In each case criticality supplies
the initial colouring and b = 0 would permit the extension.

Use [Rules V and B](../../notebook/23-sharper-rules.md) in the
forms below.

1. For r(u)+k(u) ≥ 6 and a high centre z distinct from u,
   either u and z are perpendicular, a neighbour of u is a
   mate of z, or a neighbour of z is a mate of u. See 056q §1.
2. At a wing (x,u,v) with u,v in W the number g of untouched
   bases is 9−k(x)−t(u)−t(v). At a mixed basis (x,h,B) it is
   11−k(x)−k(h)−t(B). Indeed there are nine or eight disjoint
   bases respectively. In the first formula k(x) counts the
   extra neighbours with multiplicity and one further contact
   if x has mate h. In the mixed formula x,h touch k(x)−1
   and k(h)−2 disjoint bases respectively. All these counts
   are disjoint by uniqueness of the contact. Rule B requires
   g ≥ 2 for one slot with at most one side ray, and g ≥ 3
   for two such slots. On either kind of basis a private slot
   has m side rays. On a mixed basis x has m(x) side rays
   and h has b+s−1.

As in 056q, a private ray with m = 1 cannot target any ray
with a high neighbour. Omit the source basis and prescribe the
high neighbour at one by 027c on the eight other bases outside
its star. The source basis cannot contain that neighbour,
since the extra pair would then be in a geometric triangle.
Restore the source at one if necessary. Thus every YY extra
pair is between two W rays with m = 2 and k = 4, by the k sum.

## 2. Interactions of high centres

Call an extra pair between a high centre x and a private mate
of a high centre y an arrow from x to y. Again there is at most
one arrow in either direction together between any two centres,
by uniqueness of their common perpendicular.

**Every arrow has a private endpoint with m = 1 and a receiving
centre y with k(y) = 2.** For an endpoint in W repeat the proof
of 056q §2. Explicitly its k is at least five and at most six.
At m = 2 we have k = 6, and the second extra neighbour must
be private with k ≤ 2, outside Y. Thus Rule V with the third
high centre forces that centre perpendicular to y or to the
wing partner v. This gives k(y) = 4 or t(v) ≥ 3. As in 056q,
g = 5−k(y)−t(v) ≤ 0 with equality only if m(v) = 1, impossible.
At m = 1 we have g = 6−k(y)−t(v) ≥ 2, forcing k(y) = 2 since
m(v) = 1 would require g ≥ 3.

For an endpoint in B we have k(B) = 6, t(B) = 3 and m(B) = 1.
Here k(h) ≥ 3. Thus 2 ≤ g = 8−k(y)−k(h) forces k(y) = 2,
since equality with k(y) = 3 would give s = b = 1, hence h
also has just one side ray. Moreover **no arrow ends in B if
k(h) ≥ 4**, as then g ≤ 2 while m(y) = 1 forces g ≥ 3.

For high centres x,z with k(x) ≥ 3, Rule V demands a direct
extra pair, an arrow in one direction, or that h be perpendicular
to both, with at least one of the two pairs in a mixed basis.
There are only these possibilities since all other mates are
private. Call the last possibility an interaction through h.
At most two high centres are perpendicular to h by k(h) ≤ 5.

Consequently **k(x) ≤ 3**. At k(x) = 4 it can neither send
an arrow by the k sum, nor receive one by the claim.
A direct extra pair of high centres forces k = 4 at both ends
by the lower bound on m plus the number of centre mates.
Neither end has room for a second direct pair. Both would
need to interact with the third centre through h, impossible.
With direct pairs excluded, a high centre with k = 4 would
need to interact through h with both others, again impossible.

In fact **s ≤ 1**. If s = 2, then k(h) ≥ 4, p = 0. By Rule V
applied to h and the third high centre z there must be an
extra pair from h to a mate of z or from z to a mate of h.
The former requires k(h) ≥ 5 and k at the private mate at
least four, impossible. The latter requires an arrow to B,
already excluded.

## 3. Three cases

Write T for the number of high centres with k = 3, M for
the sum of m over high centres, and A for the number of arrows.
Thus

    M = 6 + T − s − p,       A ≤ 3.

At s = 0 necessarily p = 0. Otherwise a high centre with h as
extra neighbour has m ≥ 2, k = 3 and m = 2, and must send two
arrows in addition. This is impossible.

When p = 0, each high centre with k = 3 must send two arrows,
so T ≤ 1 and A ≥ 2T. Let d count mandatory private rays with
m = 1 for the estimates below. Initially count the A endpoints.

* For s = 0, h can have at most one extra neighbour per high
  star, by uniqueness of the common perpendicular of h and
  its centre, and one in the loose basis. Thus b ≤ 4. At
  b = 4 all three extra neighbours in W have k ≤ 4, forcing
  m = 1. Count these three in d as well.
* For s = 1 and p = 0, b ≤ 2. At b = 3, k(h) = 5 excludes
  any extra pair to W, leaving only two loose bases. At
  b = 2 there must be an extra pair to W. Otherwise h meets
  both loose bases, leaving the private mixed slot B no
  extra neighbour. Indeed a YY pair cannot involve B, every
  H ray already shares the neighbour h with B, and an arrow
  ending at B is impossible since k(h) = 4. The extra pair
  to W forces m = 1 there by the k sum, so count one more
  ray in d.

Finally let s = 1 and p > 0. Then p = b = 1, k(h) = 5.
In the mixed basis (x,h,B) we have g = 6−k(x)−t(B), with
one side ray at h. At k(x) = 3 this forces t(B) = 1, hence
g ≥ 3, impossible. Therefore k(x) = 2 and m(x) = 1, requiring
g ≥ 3 and t(B) = 1. Count B as one more ray in d. The high
extra neighbour y of h has k(y) = 3 and must send an arrow
to the third centre, so T = 1 and A ≥ 1.

In every case the additional rays counted in d have sole
extra neighbours distinct from those responsible for arrows,
or are in B where arrows have been excluded.

## 4. Counting extra pairs

Every ray in Y has m ≤ 3. To have m ≥ 3 it cannot be in a
YY extra pair or receive an arrow. If h is an extra neighbour,
a W ray cannot meet H as well, and at s = 1, m ≥ 3 implies
k ≥ 6, incompatible with k(h) ≥ 3. At s = 0 there is only
one loose basis. A B ray cannot meet H and has h as a mate.
Thus m ≥ 3 requires a W ray meeting one H ray and both loose
bases at s = 1. In using this count, a ray can meet at most
one H ray even with two H wings, by uniqueness of the common
perpendicular with h.

The high centre of such a W ray cannot be perpendicular to h
by the square obstruction, nor touch any X ray, as its wing
already meets all three exterior bases carrying X. The centre
must therefore send at least two arrows. At most one centre
can do so, and at most one such ray fits in each of its three
wings by uniqueness of the contact. At p = 1 even this is impossible, since the only
centre outside the two perpendicular to h cannot send an
arrow to y of §3. Hence the number of rays in Y with m = 3 is
bounded by

    Q = 3 if s = 1, p = 0 and A ≥ 2, and Q = 0 otherwise.

Let R,S,D count extra pairs of types YY, YX and XX respectively.
Write J for the number of extra hL pairs, I = b−p−J for the
number of extra hW pairs and Z = M−A−p for the number of extra
pairs from C to X. Then

    2R + S ≤ 36 − 2s + Q − 2A − I,
    S ≤ 21 + s − 2Z,
    D ≤ 2 + s − (2−s)J.

The first line sums m over Y, allowing Q above two and saving
one for each arrow, then removing all centre pairs. For the
second line, each X ray can touch at most one Y ray per high
star. At s = 1 neither H ray can meet Y in the star sharing h,
by the triangle or square obstruction. Thus the initial count
is 3(7+s)−2s. Each contact from a high centre to X removes
this option for every X slot in the contacted basis, at least
two. These losses are distinct and never charge an already
forbidden contact from H to the star sharing h. Finally the
D line allows all pairs of loose bases, plus contacts from
the 2−s wings solely through h to the 1+s−J loose bases still
available to them. Two H rays cannot be extra neighbours.

Since E = M+b−p+R+S+D, substitution gives

    2E ≤ 61+s+Q+b+p−(3−2s)J ≤ 61+s+Q+b+p.                      (1)

## 5. Angular estimate

Use the marked comparisons, reserves and transfers of 042c and
the centre costs of 056q. Select every centre winning somewhere
and each private winner in a still unhit basis. A conflict can
also involve two centres in a mixed basis, so as in 042c count
these pairs as blockers. No basis has three centres and each
centre has at most one centre mate by §2. Use ordinary comparisons
between centres. Boost **all** centres by 1.05 against private
extra neighbours, moving 43400 per such pair from the private
end to the centre.

The turn inequality and harmonic sum give

    10⁷ ≤ 15850 U + 94500 + Σ Ĉ,
    U = 56 − 2s − E − 2M − b − 2p.                              (2)

Indeed ten basis pairs share a ray. Each mixed basis gives two
contacts between its centres' remaining bases. Extra pairs
give r(u)r(v) contacts each, including six for a high centre
and h. As in 042c use one harmonic term for each contact at
each end.

### Private costs

The required bound is

    Σ_private Ĉ ≤ 25·289060 + 44920(2E−M−b−50)
                  + 7875(M−p) − 92040 d.                         (3)

Here are detailed checks of the local ranges. Each extra high
centre costs at most 7875 more than in 042c for the third
harmonic term. In that note the private parameter q counts all
centre blockers, including h.

* There are at most two centre blockers by k ≤ 6. With two,
  m = 2. Indeed the only larger case could have m = 3 and
  one of each kind, forcing k = 6 and k(h) ≤ 2. Then s = 0
  and the private source is in L. The third blocker would have
  k ≤ 2, forcing it into H, impossible on a triangle with h.
* With a high centre blocker alone, m ≤ 3. At m = 4 the
  source would be in L with k = 6. Its three private blockers
  have k ≤ 2, so those outside L must be H rays with m = 1.
  These cannot target a neighbour of a high centre by §1.
  There is at most one other loose basis.

* With h as sole centre blocker the source is in W or L.
  A W source has m ≤ 3. An L source can meet no H ray by
  the triangle obstruction. At m ≥ 5 its k is at least six,
  so it cannot meet Y either. Thus m ≤ 4.
* With no centre blocker an H source can meet at most three
  high stars and one loose basis at s = 0, or two high stars
  and two loose bases at s = 1. An L source can meet three
  high stars, at most one H ray, and at most one other loose
  basis, so m ≤ 5.

Thus the only possible changes from the private checks used in
056q, beyond the extra harmonic terms, concern an L source with
m = 5 and no centre blockers or m = 4 with h as sole centre
blocker. In both cases k = 5, and there are at least two W
blockers. Indeed a B blocker has k ≥ 4, while at m = 4 the
presence of h excludes H. Every W blocker must have m = 1.
In 042c these two cases were priced without incoming marks.
Here only the other loose basis can send a mark, since H
blockers have k ≤ 3 and thus m ≤ 2. As in 056q allow the
additional transfer of 20644, paid from one of the W blockers'
savings of 92040. These blockers have sole neighbour outside
their basis in L, so they are distinct and outside the d rays
of §3. Summing the affine bound of 056q proves (3).

### High centre costs

We claim

    Σ_C Ĉ ≤ 3·530000 + 185000 T + 46000 s + 78000 p.             (4)

For a high centre without h as neighbour use 056q directly.
Otherwise first evaluate the 056q cost with a private extra
blocker at the actual direction of h, so there are k = 2 or
3 private blockers in this local calculation. The checker
of 056q allows arbitrary blocker directions, even a mate
direction at the boundary. Restore the actual comparison
with h as follows.

The blocker ratio changes from 1/1.05 to one. The probability
cost rises by less than 97000. Indeed at azimuth of absolute
cosine c from h, the threshold is

    f(a,c) = ac / √(1+a²c²),
    ∂f/∂a = c/(1+a²c²)^(3/2) ≤ 2/(3√3 a).

There can be a rise only where f(1,c) exceeds 1/√3 since
the winner threshold is at least this. This covers half of
the azimuths. Thus the rise is at most
10⁷·(1/2)·2·0.05/(3√3) < 97000.

Remove the transfer of 43400. No turn reward changes. At a
mixed basis the imbalance minimum stays the same since the
omitted direction was a mate, giving the maximum penalty. The
contact harmonic at that basis loses the term 3000 j(1) = 7875
and the other two stay the same. In the case of h as an extra
neighbour the imbalance is unchanged and the harmonic can
gain at most three terms of 7875. Thus the increments are at
most 46000 and 78000 as claimed.

### The ordinary centre

The following bounds after transfers suffice.

| s | p | b = 1 | b = 2 | b = 3 | b = 4 |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 233400 | 437800 | 543800 | 813600 |
| 1 | 0 | 382275 | 539425 | | |
| 1 | 1 | 420000 | | | |

In the first row use 042c directly through b = 3. For b = 4
boosting h only decreases the probability term, so use the
ordinary 640000 cap of
[040c](../turn-count/040c-tangent-turns.md) before transfers,
then add 4·43400. In the second row take the 042c cases with
one centre mate and a boost. Increase by 7875 for one extra
contact summand for the mate. In the last row use the 396000
ordinary cap with one centre mate and one centre extra blocker.
Allow three more contact summands of 7875 for the increased
multiplicities of these two blockers.

## 6. Arithmetic

Substitute (3), (4) and the table into (2). The coefficient
of E is 73990, so use the floor of (1). For each row of
the table the remaining ranges are p ≤ T ≤ 1 and
(2−p)T ≤ A ≤ 3. Use d = A, adding three for b = 4, or one
for s = 1 with k(h) ≥ 4, by §3. These bounds give a positive
shortfall in all cases.

| s | p | Cases | Least shortfall | (T,A,b,d,E,U) there |
|---:|---:|---:|---:|---|
| 0 | 0 | 24 | 130700 | (0,0,3,0,32,9) |
| 1 | 0 | 12 | 77135 | (1,2,2,3,33,7) |
| 1 | 1 | 3 | 10570 | (1,1,1,2,32,9) |

Run `python3 -B ordinary_star.py` in this directory to verify
the arithmetic with [ordinary_star.py](ordinary_star.py).
