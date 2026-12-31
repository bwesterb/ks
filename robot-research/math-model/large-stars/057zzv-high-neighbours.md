# Every high neighbour of a forced one needs five active pairs

Use all perpendicularities and all geometric bases on
24 distinct real rays in dimension three. Suppose a ray
u cannot receive zero. A **high neighbour** v of u is
a perpendicular ray of degree five. No higher degree
is possible there by
[037](../prescribed/037-horizontal-choice.md).
The edge uv need not be in a basis.

Write H for the five neighbours of v, called horizontal,
and R for the eighteen other rays apart from v, called active.
Write r(x) for the number of bases through a ray x.

**Theorem, computer-assisted.** Prescribing one at v
produces a contradiction on R which needs every active
ray. In this contradiction impose exactly one selection on
each active basis and each active pair completing a basis
with a horizontal, and at most one on every active edge.
Even with all the active bases and edges, **at least five**
of the pair requirements are needed. Their horizontal
completions use **at least three different labels** in H.

In particular for each high neighbour we have

    Σ_{y in H} r(y) ≥ 2r(v)+5.

Indeed each basis at v uses two horizontal slots,
and any basis away from v uses at most one.

This uses only completed checks. In particular no data
are required from the five- or six-pair runs at order
eighteen. Removing high neighbours altogether by
[051j](../connectivity/051j-five-horizontal.md) would
require additional results.

## 1. Consequences by hand

A cubic ray has degree three. Its unique neighbour outside
its basis is its target. Every ray belongs to a basis here.
Otherwise delete an uncovered ray, prescribe zero at u and
restore that ray at zero, using
[057zzg](057zzg-always-assign-zero-on-23.md) for feasibility.
For the uncovered ray u itself, colour after deletion and
restore u at zero.

**No cubic ray can target any member of H.** Suppose
x targets h in H. Then x is active, since its edge to h
is in no basis. Its basis has no horizontal slot, as an
active ray has at most one horizontal neighbour. Delete x
and use the theorem to solve the active problem. Restore
x at one exactly when both mates are unselected. This
satisfies all active requirements, a contradiction.

More generally, every active ray needs a neighbour
in R outside each of its active contexts, meaning a full
triple or a required pair. Otherwise its value could
again be read from its mates after deletion.

**A shared high neighbour needs at least two shared mates.**
Here shared means occurring in at least two bases.
The two bases at v use four of its five neighbours.
The fifth supplies at most one of the three distinct
labels. Thus at least two of the other four occur again.

For example, suppose a high ray v occurs in two bases

    (v,p,y),         (v,q,z),

where p,q are forced ones occurring just once each.
Its remaining neighbour x then has **at least three
bases and degree at least seven**, and is perpendicular
to no forced one. Indeed y and z must be shared, and
each has degree at most five by 037 applied at p or q,
so each supplies a single pair. Thus x supplies at least
three pairs. Its extra edge to v gives the degree bound
and 037 gives the last assertion.

## 2. Verification

The horizontal test follows
[051j](../connectivity/051j-five-horizontal.md) with the
completed order-eighteen data used in
[057zzf](057zzf-perpendicular-forced-zeros.md).
Some basis contains v, so H contains one or two
perpendicular pairs, giving r(v) = 1 or 2.

The active problem is impossible, since otherwise
one could select v and give all of H zero, including u.
Take a smallest contradictory active subset using
all its active bases and edges. Retain a minimal
sublist of the pair requirements in question.
Finally thin the further perpendicularities, still
keeping all edges of the bases and pairs.

As in §1 of 057zzf, at least three horizontal labels
occur. With none or one, 057zzg permits their omission.
With two, [051c](../connectivity/051c-sharp-two-zeros.md)
and [051f](../connectivity/051f-two-zero-equality.md)
would require a member of the active set perpendicular
to the common normal v of those labels.

The cases through sixteen active rays are impossible
by the reduction of 051j. At fifteen the pointed example
cannot extend to a forced one on 24 rays by
[051h](../connectivity/051h-five-more-rays.md).
At sixteen five pairwise nonorthogonal labels would
be required by
[053b](../plane-types/053b-five-coplanar-rays.md),
whereas H contains a perpendicular pair.

At seventeen take the entire enumeration of
[030c](../active-extension/030c-eighteen-nonorthogonal.md).
At eighteen suppose at most four pair requirements
suffice, so only the logs through four pairs are needed.
Use the same grouped inputs as in 057zzf, without
the preliminary interval filtering. Assign the retained
pair labels to the five horizontals respecting their
perpendicular pairs. Use squared-cosine interval tests
at depths 1, 8 and 34.

| Active rays | r(v) | Assignments | Depth 1 | Depth 8 | Depth 34 |
|---:|---:|---:|---:|---:|---:|
| 17 | 1 | 33994 | 1747 | 289 | 32 |
| 17 | 2 | 24472 | 309 | 39 | 6 |
| 18 | 1 | 39732 | 12441 | 2221 | 296 |
| 18 | 2 | 39661 | 2125 | 223 | 62 |

For seventeen, place the last active vertex in a basis
as in 051j and repeat the depth-34 test. Then apply
the same optional-edge tests and branching as in 051j.
They show either every horizontal can separately be
omitted in a colouring with v zero, or the branch
fails the depth-34 test.

| Active rays | r(v) | Last bases | Depth 34 | Edge trials | Options | Nodes | Final exclusions |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 17 | 1 | 913 | 282 | 7617 | 1045 | 1844 | 2 |
| 17 | 2 | 176 | 30 | 889 | 27 | 30 | 0 |
| 18 | 1 | – | 296 | 8805 | 1715 | 1706 | 0 |
| 18 | 2 | – | 62 | 1568 | 26 | 62 | 0 |

This rules out both a smaller active subset and the case
of eighteen rays with at most four pair requirements.
It proves the theorem.

Use the [checker](few_pairs_24.py) with assertions enabled
and the logs specified in 057zzf, in the same order.
The full check used about 30 CPU minutes.

    python3 -B few_pairs_24.py /tmp/ksf7/n18/k04 /tmp/ksf7/n17/{ctx,k5,k6,k7,k8}.log

## 3. Two private forced ones sharing a mate

Suppose now the 24-ray system is colourable. Write F
for all its forced ones and Z for all their mates.
Assume |F| ≥ 2. Every ray has degree at least three
by 057zzg. Indeed, fix a forced one other than the
ray in question and use the fact that a degree-two
ray can be restored by reading its mates.

Call a member of F private if it occurs just once.
If two private members p,q share a mate v, **v must
have degree five, and its remaining neighbour x must
belong to F**. Otherwise starting from some colouring
we could replace p,q by v. By §1, r(x) ≥ 3.

In fact r(x) is three or four, and **x cannot serve
two such pairs of private members**. In the plane of
neighbours of x count the 2r(x) mates. Each requires
at least one further contact outside the plane other
than x. These contacts are disjoint by uniqueness of
the common perpendicular. By
[057zzh](057zzh-two-wings-suffice.md) at least one
mate has degree five and needs three further contacts.
Each v serving a pair as above lies in this plane as
an extra neighbour of x, contributing itself and its
four other neighbours, all distinct from those counted
so far. For d such neighbours v this gives

    4r(x) + 2 + 5d ≤ 23.

## 4. At most nine forced ones

Write f = |F|, ℓ for its number of private members,
g for its number of members of multiplicity at least
three, and h for the total number of bases meeting F.
The remaining members of F are called ordinary. By
037, every member of Z is in at most two bases.
By §3, at most g mates are shared between two private
members. Thus

    |Z| ≥ h ≥ 2f−ℓ+g,         |Z| ≥ 2ℓ−g.

Adding twice the first bound to the second gives
7f+g ≤ 72. At f = 10 we have g ≤ 2 and
6+g ≤ ℓ ≤ 7+g/2. In every case |Z| = 14,
so all 24 rays belong to F or Z. Each private member p
needs an extra edge to some y in Z. If y is shared
between two members a,b of F, this consumes its only
extra edge and forces

    r(a)+r(b) ≥ 4.                                              (1)

Indeed y then has degree five. In the pair count at y
the unpaired label p contributes just one pair, and
the two mates opposite a,b at most one each by 037.
Thus a and b together must contribute at least two.

* For g = 0 and ℓ = 6, all fourteen mates are used
  twice since h = 14. Twelve touch a private member,
  leaving just two available under (1), fewer than six.
* For g = 0 and ℓ = 7, all fourteen mates touch a private
  member. Just two occur once since h = 13. Only those
  two can receive the extra edges by (1). Their total
  capacity is at most six by 037.
* For g = 1 we have ℓ = 7 and h = 14. All mates are used
  twice. At most one misses the private members. Thus
  at least six of the required extra edges end at mates
  of the unique threefold member x by (1). This forces
  all six mates of x to have degree five, requiring
  24 rays besides x by the disjoint count of §3.
* For g = 2 we have ℓ = 8 and h = 14, with two threefold
  members. Again all mates are used twice. Two shared
  mates of private pairs are needed and their unpaired
  neighbours must be the two threefold members by §3.
  For each such member x, all six mates have degree at
  least four and one has degree five. Counting as in §3
  now needs at least 6·3+1+5 = 24 rays besides x.

This excludes f = 10.
