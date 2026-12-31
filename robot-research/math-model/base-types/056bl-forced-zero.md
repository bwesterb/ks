# All real forced zeros through twenty-one rays

Consider distinct real rays in dimension three, imposing all
perpendicularities and a list of bases. Suppose one ray v
cannot be selected. Assume there are at most 21 rays, including v.

**Theorem, computer-assisted.** One needs at least **eleven
listed bases missing v**. The ray v has degree three, four
or five and occurs in at most one geometric basis. There
are exactly three ray-minimal marked systems up to an
orthogonal transformation and relabelling. Here minimality
means that no ray except v can be deleted while preserving
the obstruction. The count of bases refers to the geometric
family.

| Rays | Degree of v | Bases | System |
|---:|---:|---:|---|
| 20 | 4 | 11 | [028b](../active-audit/028b-context-search-and-rigidity.md), the pointed fifteen |
| 21 | 3 | 11 | [053](../plane-types/053-coplanar-clauses.md) case A with the pole adjoined |
| 21 | 3 | 11 | 053 case B with the pole adjoined |

In particular the integer example of
[051e](../connectivity/051e-integer-forced-zero.md) is the
unique 21-ray rational system forcing a zero. All three
examples have eleven indispensable bases.

## 1. Classification

First impose all geometric bases. This preserves the
obstruction. Delete v and let H be its neighbours. Assigning
all of H zero is impossible, since otherwise v could be
restored at one. By [056bi §4](056bi-two-zero-cost.md)
there are at least three neighbours.

Apply the proof of 053 §§1–3 to the at most twenty remaining
rays, marking the whole of H. In particular retain the case
where a smaller subset, even a pair, already forbids all zeros.
The proof gives just two possibilities.

* The marked configuration contains the pointed fifteen
  and their four normals. Restoring v gives the twenty
  rays of 051e, with at most one arbitrary extra ray.
* The configuration is exactly case A or B in 053, with
  three normals and seventeen other rays. Restoring v gives
  the two 21-ray rows above.

In A and B the three normals are pairwise nonorthogonal.
Both examples forbid 000 on them by 053. Neither contains
the twenty-ray example, since its squared-cosine field
contains √2 whereas A has only rational squared cosines
and B has field ℚ(√5). This also separates the examples
and proves minimality using 051e. Each example does admit
a colouring, by the nonzero types in 053 and v at zero.

## 2. Arbitrary lists of bases

In each of the three minimal configurations deleting any
single basis requirement permits v at one, even with every
perpendicularity retained. In the twenty-ray example with
one more ray there is only one possible exception to the
argument by restriction. An extra ray completing no new
basis away from v can receive zero. By 053 §2 the only
possible new basis away from v completes (3,17) of 028b.
Its new ray has neighbours 3,6,17 by
[051b](../connectivity/051b-twenty-three-on-one-side.md).
Even with that basis and those contacts, deletion of
any original basis still permits v at one. In all extensions
there are at most twelve geometric bases and at most one
through v.

Run `python3 -B zero_cost.py` in this directory for the
[direct check](zero_cost.py). Starting with v selected it
branches on each available choice for a missed basis.
It checks each basis deletion as above and also the extra
pairs of rays not perpendicular to v. In the three minimal
examples all such extra pairs are essential except the
geometrically forced (2,14) in B.

## 3. Loose bases at twelve bases on 29 rays

Apply [056bh](056bh-cubic-arrows.md). In a ray-critical KS
family with twelve geometric bases a private cubic ray
points to its only extra neighbour. A loose basis has
only private rays.

Suppose two different bases A,C have sources aimed at
distinct private slots x,y of the same basis B. The three
bases are distinct, and A and C are each disjoint from B.
The ten bases remaining after deleting A,C forbid x,y
both zero. Indeed erase selections outside the ten bases
and fill either missed basis with its designated source.
The two sources are compatible since their sole extra
neighbours are in B. Thus the third ray z of B is forced
zero in the ten. By [027c](../zero-arcs/027c-nine-required.md)
it belongs to no other basis. In particular **B is loose**.

We may now delete B as well, retaining z as an external
ray. The nine bases still forbid selecting z, since that
would meet B with x,y both zero. The theorem requires at
least 21 rays covered by the nine bases in addition to z.
In particular, at n = 29 the two source bases cannot both
be loose, since only twenty rays would remain covered.

Combining this with [056bk](056bk-costs.md), at n = 29
**all arrows from loose bases to private targets hit distinct
bases**. Indeed two pointing to the same target would give
the two loose predecessors excluded in 056bk. One loose
basis cannot send two arrows to one other basis by
uniqueness of the contact between disjoint bases.

In the directed graph restricted to loose bases, each
indegree is therefore at most one. A path through three
distinct bases is impossible, since the first two would
be predecessors at the last target by 056bh §1. Consequently
each component is a star directed outwards, a mutual pair,
or an isolated vertex.
