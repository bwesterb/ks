# A single ray of multiplicity at least three

Use distinct real rays in dimension three, with a list of required
orthogonal triples called bases. Require one selected ray per listed
base and no perpendicular pair selected. Keep just the covered rays.
A mate lies in a common listed base. A shared ray occurs at least
twice. An extra neighbour is perpendicular without being a mate.

**Theorem.** Suppose a family on at most **31 rays** contains a ray
x in r ≥ 3 bases. Suppose every other shared ray occurs twice and
has no extra neighbour. If the total number of extra neighbours
and shared mates of x is at most two, the family is colourable.

This gives a version of the exceptional-ray argument of
[041g](041g-one-exceptional-edge.md) for a high multiplicity.
It uses the small computer-assisted boundary lemma of
[041f §1](041f-two-exceptional-edges.md). All conclusions allow
additional geometric triples outside the list.

Equivalently, if x is the only shared ray of degree above four in
an uncolourable family of this size, and it has multiplicity at
least three, **at least three bases missing x must meet x's
perpendicular plane in a ray of the family**. Each shared mate
has one base left, and each extra neighbour must be private under
the hypotheses. Their remaining bases are distinct, since any
two perpendicular neighbours of x complete to x.

## 1. Removing the star of x

Try selecting x. Omit its r bases. The remaining list has at most

    31 − 1 − 2r + z ≤ 26

rays, where z ≤ 2 counts its shared mates. At most two remaining
rays are perpendicular to x and hence forbidden. Each is private
in the remaining list. Every ray shared in the remainder occurs
exactly twice and has only its four mates as neighbours, including
in the original family.

Form the graph with a vertex for each remaining base and an edge
for every ray shared in the remainder. Take the decomposition into
a set S and odd factor-critical components of its complement from
[041 §§1–2](041-shared-rays.md). In each such component we need
one **boundary** ray, occurring just once in that component.
Choose these rays pairwise nonorthogonal, avoiding the forbidden
rays. This suffices by the matching construction there. It may
replace boundary choices by shared rays in matching S and fill
the other bases using internal edge rays. No forbidden ray can be
added in either step. Ray sets of distinct components are disjoint.

Use the size table and exterior hit bound of
[041g §1](041g-one-exceptional-edge.md). For a nonsingleton
component of order d with q boundary rays, the ray cost is
(3d+q)/2 and an exterior ray hits at most (d−1)/2 boundary rays
by perpendicularity. A singleton costs three rays.

| d | Minimum q | Minimum cost |
|---:|---:|---:|
| 5 | 5 | 10 |
| 7 | 5 | 13 |
| 9 | 5 | 16 |
| 11 | 3 | 18 |
| ≥ 13 | 1 | 20 |

## 2. A component with just one boundary ray

In this case change the preliminary choice. Select the sole
boundary ray v of that component, even if x must be zero.
Delete the vertex containing v and take a perfect matching of
the remaining vertices of the component. Its selected internal
rays have no neighbours outside the component's bases.

All bases of the original list outside this component together
use at most 31−20+1 = 12 rays, since only v can reappear.
These rays contain at most seven bases. Indeed, writing b for
the base count and padding to twelve vertices, the degrees in
the perpendicularity graph satisfy

    6b ≤ Σ dᵢ,        Σ dᵢ(dᵢ−1) ≤ 12·11,

by uniqueness of the common perpendicular. Thus Σ dᵢ < 48 by
Cauchy–Schwarz. Now
[027c](../zero-arcs/027c-nine-required.md) lets us meet the
outside bases with v selected. This also covers the original
star of x.

## 3. At most one nonsingleton component

Return to the choice x = 1. If all components are singletons,
there are at most eight, and 027c with x selected suffices.

Suppose there is one nonsingleton component. We may assume q ≥ 3.
Let s be the number of singleton components and f the number of
these losing a slot to x. A singleton cannot lose two slots.
The nonsingleton retains at least q−(2−f) boundary choices.

If f = 0 choose one of those boundary rays and prescribe it on
the s ≤ 5 singleton bases by 027c. None of their slots conflicts
with x. Otherwise apply the following rows of the boundary lemma
of 041f. The digits are slot counts on singletons. F denotes free
choices of distinct exterior rays, A requires two with their common
perpendicular outside the singletons, and P refers to the boundary
of a pentagon as specified there.

| Component | s at most | f = 1 | f = 2 |
|---|---:|---|---|
| d = 5 | 5 | 23333 with P3 | 22333 with P5 |
| d = 7 | 4 | 2333 with F4 | 2233 with A5 |
| d = 9 | 3 | 233 with F2 | 223 with F3 |
| d ≥ 11 | 2 | 233 with F2 | 223 with F3 |

Unused singletons can be padded by generic bases. For d = 5,
at least four available positions include an adjacent pair and
the position opposite it. For d = 7 there are at least five
degree-two vertices. Two of them must be adjacent since the other
vertices have at most six edge ends between them. The internal
edge ray is the common perpendicular of these two boundary rays,
so it is outside the singleton bases as required.

## 4. Two nonsingleton components

The cost bound allows only orders (5,5), (5,7), (5,9), (7,7),
with at most one singleton, and none in the last two cases.
Both boundaries have at least five rays. Without a singleton,
each retains at least three. Two sets of at least two rays
cannot have all cross pairs perpendicular.

If there is a singleton, it retains at least two options.
A boundary of size a loses at most one option *per ray* in this
singleton, so the sum of hits on the available boundary across
the available singleton options is at most a, taking a to count
only unblocked boundary rays.

* For two pentagons, an exterior ray hits at most two on either.
  If both boundaries have at least four available, any available
  singleton option works. If one has three, the other has five.
  Take a singleton option hitting at most one on the smaller.
* For orders (5,7), let a,b be their available counts. When a ≥ 4,
  the pentagon keeps at least two. If b ≥ 4 a singleton option
  hits at most ⌊b/2⌋ on the other boundary. If b = 3, both blocked
  rays are there so all three singleton options remain, and one
  hits at most one. Finally if a = 3 then b ≥ 5. Take an option
  hitting at most one on the pentagon. It hits at most three on
  the other component.

Thus both boundaries still have at least two choices, completing
the proof.
