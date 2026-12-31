# Nine bases forbidding a ray at one need 22 covered rays

Let R be the union of nine geometric bases of distinct real
rays in dimension three. Require all perpendicular pairs
and all geometric bases on R, so there are no other geometric
bases there. Let v be any ray, possibly external. When
adjoining v require all its perpendicularities but only
the original nine bases.

**Theorem, computer-assisted.** If selecting v is impossible
then **|R| ≥ 22**. In particular with nine geometric bases on
at most 21 rays, all rays lying in any given plane can be
assigned zero simultaneously.

## 1. The number of active rays

Suppose no selection with v exists. Then v is absent from R.
Otherwise selecting it would cover a basis, leaving at most
eight bases, possible by
[027c](../zero-arcs/027c-nine-required.md). Write H for R ∩ v⊥.
Trying v at one means giving H zero. With at most two rays
in H this is possible for |R| ≤ 21 by
[056bj](056bj-nine-base-cost.md).

The remaining rays are active. With H zero each of the
nine bases gives a pair or triple of active choices. Each
pair comes from a distinct basis and pairs have disjoint
endpoints by uniqueness of the common perpendicular with v.
Every context is necessary by 027c, even retaining all
perpendicularities. Each active ray is also necessary since
dropping it drops at least one context.

As in [028b](../active-audit/028b-context-search-and-rigidity.md),
keep the active triangles, the required pairs and a minimal
set of further active perpendicularities still preventing
a transversal. All active triangles already occur among the
nine bases by hypothesis. This is precisely an input to the
context enumeration. The choices through sixteen active rays
are exhausted by the pointed fifteen of 028b and the sixteen
of [030](../active-extension/030-seventeen-nonorthogonal.md).
These require seven triangles and respectively four and five
pair contexts, hence more than nine contexts.

At seventeen active rays take the 57 representatives of
[030c](../active-extension/030c-eighteen-nonorthogonal.md)
after the depth-34 tests. Count the retained pairs and all
active triangles. Their totals are as follows.

| Total contexts | 10 | 11 | 12 | 13 |
|---:|---:|---:|---:|---:|
| Representatives | 1 | 16 | 31 | 9 |

Thus at least eighteen active rays are needed, regardless
of the number of rays in H.

## 2. Three horizontal rays

For |R| ≤ 21 we must now have exactly eighteen active rays
and three rays in H. Write k for the number of pair contexts.
Every horizontal ray belongs to a basis, so k ≥ 3. By
[056am](056am-two-full-triples.md) at least three bases
are entirely active, giving k ≤ 6.
[056bi §3](056bi-two-zero-cost.md) excludes k = 3,4.

Use the search of 056bj with eighteen active vertices and
three groups of pairs instead of two. At most two pairs can
have an endpoint with just one directed blocker by
[056ae](056ae-blockers-on-both-sides.md). Hence the degree
sum argument of 056bj again limits each group to three pairs.
The angular estimates here are directly at v with all
eighteen variables active.

Keep all bare graphs at the required number of contexts.
Before growing extra pairs assign their pair contexts to
three nonempty groups, opening groups in order of their
first occurrence. Within each group require all endpoint
neighbourhoods disjoint and their total size at most
eighteen, allowing a minimum degree of two per endpoint.
Subtract the shared horizontal intersections of bases in
each group in computing the contact budget. Use all other
tests of 056bj unchanged. At the final interval step the
graph has eighteen variables, three horizontal rays and v.
The counts use the conventions of 056bj §4.

| k | Bare graphs | Search nodes | Covers | After minimality | Interval tests |
|---:|---:|---:|---:|---:|---:|
| 5 | 78 | 271,578,553 | 2,445,016 | 2,358,090 | 444,247 |
| 6 | 18 | 73,011,294 | 354,142 | 351,058 | 38,953 |

No graph survives. Run the [checker](three_cost.py) with
the order-17 log of 030c or its parts in order for §1,
then without arguments for §2.

    python3 -B three_cost.py /tmp/ks-ctx17
    python3 -B three_cost.py

## 3. Consequences

* **Ten bases forcing one.** Suppose ten geometric bases on
  n rays force u at one. Then every neighbour of u belongs
  to at most one basis by 027c. In particular for any basis
  (u,a,b), the other nine forbid a at one even if the basis
  is omitted. This follows since selecting a would meet the
  omitted basis. They therefore cover at least 22 rays
  besides a,b. Thus n ≥ 24 as in [056bk](056bk-costs.md),
  and **at equality u occurs at least twice**.
* **Arrows into the same basis.** In [056bl §3](056bl-forced-zero.md)
  the nine bases remaining after deleting A,B,C force z
  to zero. They now cover at least 22 rays. Thus at T = 12
  and n ≤ 30, **two loose bases cannot point to distinct
  private slots of a common basis**. At n = 29 the same
  exclusion holds if one source basis is loose and the
  other has just one shared slot.
* **Large multiplicity.** In a ray-critical KS family of order
  n ≤ 30 with T geometric bases, suppose v has multiplicity
  r = T−9. Write h for the number of its 2r mates occurring
  again elsewhere. The nine bases missing v cover exactly
  n−1−2r+h rays, and forbid selecting v. By
  [024d](../single-centre/024d-five-untouched.md) at least
  five of the nine avoid every neighbour of v. The h
  shared mates require different bases among the other four.
  Consequently

      23 + 2r − n ≤ h ≤ 4.

  In particular at T = 13 a fourfold ray needs at least two
  shared mates on 29 rays and at least one on 30. At T = 14
  a fivefold ray needs at least four and three, respectively.
  For T ≥ 15 no ray can have multiplicity T−9.
