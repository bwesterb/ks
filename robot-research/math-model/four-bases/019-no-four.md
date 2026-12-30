# Eleven bases covering at least 29 rays have no fourfold ray in a KS set

**Theorem.** Suppose a family of eleven orthogonal triples in real
three-space covers at least 29 distinct rays and is uncolourable with
the pair prohibitions on its union. No ray lies in four or more of
these triples. It is enough to count the required triples, even if
there are additional orthogonalities.

This excludes the two structures on 29 rays with a fourfold ray left
open by [round 33](../../notebook/33-the-pattern-rule.md), and the
corresponding case on 30 rays. No lower bound on the number of rays is
assumed. This is a hand proof using [011](../twelve-bases/011-bowtie-bound.md)
and [directed arithmetic](check.py). It does not exclude triples of
bases through a ray.

## Winner selection with two shared rays

The multiplicities minus one sum to at most 33−29 = 4. Thus a ray v in
at least four bases has multiplicity k = 4 or 5. There can be just one
other shared ray x, of multiplicity two, and then k = 4. Call the other
rays private. A pair is extra if it is orthogonal and does not belong
to a required triple.

As in 011, call a ray a winner if it has the strongest absolute projection
in some incident base for a random unit direction. Select the shared
winners. If two lie in one base, charge the weaker one for being a
winner beaten by the other. Otherwise choose the private winner of
each still unmet base. Each base now has exactly one selected ray,
since every private ray lies in just one base. So some extra pair is
selected, and we charge the weaker endpoint. Ignore ties of measure zero.

A shared ray of multiplicity k with m possible beaters has charge at most

    F(k,m) = ((2k+m)G(2k/(2k+m)) − 2kG(1))/2,

by the simple circle bound in 011. Indeed the union of winning arcs has
length at most 2k(1−u) and the union of beating arcs at most mu.
This allows beaters in a base of the shared ray too. The list consists
of all its extra neighbours, plus the other shared ray if they share a
base. For n private rays with total extra degree at most d the total
charge is bounded by

    P(n,d) = .0155524 min(2n,d) + .002624 max(0,d−2n)

by 011. The total must be at least one.

## Counting the extra degrees

Two disjoint bases admit at most one orthogonal pair between them.
Indeed in a 3 by 3 orthogonal matrix two zeros force a unit entry,
hence a common line. Bases meeting at one ray have no further cross
edge between their unshared rays, since the orthogonal mate in their
common plane is unique.

Call the k bases of v the star. Its 2k other rays are leaves. An
outside ray has at most one orthogonal leaf, since two leaves span
the plane perpendicular to v. These observations charge extra edges
more sparingly at the leaves than a global pair count would.

**Only v shared.** Put l = 11−k. If v has m extra neighbours, they
are in m distinct outside bases. These bases have no further edges
into the star. The leaf degree total is thus at most s = 3(l−m).
The outside degree total is at most l(l−1)+s+m. The bound is

    F(k,m) + P(2k,s) + P(3l,l(l−1)+s+m).

**Two disjoint stars.** Let m,t be the extra degrees of v,x respectively.
Among the seven bases outside v's star at most 20 pairs of bases are
disjoint. At least m of the seven contain an extra neighbour of v.
Hence s = 3(7−m) bounds the leaf total, and 40+s+m bounds the degree
sum outside the star, including t at x. There are 19 private rays
outside. The bound is

    F(4,m) + F(2,t) + P(8,s) + P(19,40+s+m−t).

Here m ≤ 7 and t ≤ 9 by the number of bases outside each star.

**Joined stars.** Write the common base as v,x,y. There are seven
private leaves at v, two additional private leaves at x and six loose
bases. No extra edge joins leaves in this union of stars. In particular
a private leaf of x outside the common base cannot be perpendicular to
a different leaf of v, since it is already perpendicular to x and would
equal v. Thus all m+t extra neighbours of the centres come from distinct
loose bases, by the one-pair bound applied to the common base.

The seven private leaves of v have degree sum at most s = 3(6−m)−t.
The m loose bases touching v give nothing, and in each loose base
touching x the ray perpendicular to x is already perpendicular to a
leaf of v, so it cannot meet a private leaf of v too. Among the seven
outside bases there are 21 pairs of bases. Of these, t are already
used by the extra edges from x into loose bases. Thus the 20 private
rays outside the star have at most 21−t edges internally, and at most
s+m+t to the star. Their degree sum is at most 42+s+m−t. The bound is

    F(4,m+1) + F(2,t+1) + P(7,s) + P(20,42+s+m−t).

## Arithmetic

The following upper bounds use the full ranges of integer m,t just
given. The checker uses only the elementary formula in 011, with
no three-neighbour improvement or assumption about untouched bases.

| configuration | maximum upper bound | m | t |
|---|---:|---:|---:|
| four and seven loose | 0.99387862 | 1 | — |
| five and six loose | 0.87131760 | 0 | — |
| four and two disjoint | 0.99021930 | 1 | 6 |
| four and two joined | 0.99089034 | 1 | 1 |

All four cases contradict the required total. The upper bounds are
rounded outwards, including the private degree increments.
