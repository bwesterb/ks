# The path of four centres cannot occur at eleven bases

**Theorem.** Suppose 29 distinct real rays in
dimension three are covered by precisely eleven orthogonal triples.
Require every geometric triple and every perpendicular pair.
If the system is uncolourable then the graph joining centres in a
common basis cannot be a path of length three. This excludes
[line 3](../flat-data/flat11.txt#L3).

Omitting the **two bases adjoining the middle basis** of the
path leaves nine pairwise disjoint bases. The private ray in
each omitted basis can have at most two extra neighbours. With
[057i](../frame-cliques/057i-nine-disjoint-bases.md) the contact
count in §1 proves the result immediately. For an independent
check using the weaker 057f instead, §§2–5 reduce the question
to 31 labelled patterns.

## 1. Contacts outside the two wings

Use the notation of [056i §1](056i-two-pairs-of-centres.md).
Name the path p₁, a₁, a₂, p₂ in that order. Write

    B  = {a₁, a₂, a₃},
    Dᵢ = {aᵢ, pᵢ, qᵢ}        for i = 1,2.

The rays a₃, q₁, q₂ are private. The other basis through pᵢ
is denoted Sᵢ. There are also six loose bases, with every ray
private. No two centres form an extra pair, since adding a
chord gives either a triangle containing an extra pair or a
four-cycle.

For each i, the far endpoint pⱼ of the path is perpendicular
to neither mate of qᵢ. Hence m(qᵢ) ≤ 2 by 056i §1.
Put Q = m(q₁)+m(q₂) ≤ 4.

Consider the **nine disjoint bases** obtained by omitting D₁,D₂.
No orthogonal triple can use three rays from three different
bases of the nine, since the only omitted triples each contain
a private ray. By [057f §4](../frame-cliques/057f-almost-all-contacts.md)
the nine give at most 32 contacts, and any eight give at most 25.
With E extra pairs in the full system the nine give exactly

    E − Q + 2

contacts. Indeed q₁ and q₂ are not perpendicular by the four-cycle
rule, so exactly Q extra pairs are lost. Each omitted Dᵢ contributes
the contact aᵢ,pᵢ between B and Sᵢ. No disjoint pair of bases
supplies two contacts.

**Short proof.** By 057i the nine disjoint bases give at most
**30** contacts. Hence E ≤ 28+Q ≤ 32. This contradicts the
bound E ≥ 33 of [040d](../turn-count/040d-multiple-centre-mates.md)
and proves the theorem.

**Alternative using 057f.** Keep the weaker bound of 32 contacts.
Delete B as well. Use its three axes as coordinates. As in
[056f](056f-thirty-rays-eleven-bases.md), write g for the number
of remaining triples consisting entirely of interiors, rays with
all three coordinates nonzero. The other 8−g are side bases,
one plane normal h and two interiors, and each was in contact
with B. Thus

    E − Q + 2 ≤ 32,       E − Q + 2 − (8−g) ≤ 25,
    E ≤ 34,               E ≤ 35−g.                               (1)

The angular lower bound [040d](../turn-count/040d-multiple-centre-mates.md)
gives E ≥ 33. In particular g ≤ 2.

## 2. A few consequences of the angular count

Write d = Σ_private (2−m)₊, and ℓ for the number of centres with
k ≤ 2. Use 040d §3 on line 3, keeping the term 5720 binom(ℓ,2).
Write R for its centre cost before covering that term. All centres
have q = 0 here. The following upper bounds use the 040d table,
with the m ≤ 1 endpoint rows from
[040c §3](../turn-count/040c-tangent-turns.md) as in
[042c §2](../three-bowties/042c-marked-comparisons.md), subtracting
60770 m.

| Centre | m = 0 | m = 1 | m = 2 | m = 3 | Baseline |
|---|---:|---:|---:|---:|---:|
| aᵢ | 307000 | 457130 | 468360 | impossible | 468360 |
| pᵢ | 197149 | 313630 | 409810 | 413690 | 413690 |

Let L be the sum of the four losses from baseline in this table.
By 040d

    L + 88940 d − 5720 binom(ℓ,2) ≤ 33695 + 73990(E−33).          (2)

Indeed the four baselines total 1764100 and F at E = 33 is
8269595. Thus the right side is at most 107685. Even giving
each low-k centre 8580 to cover the binomial term, a centre
with m = 0 is impossible. A remaining low-k centre must be an
endpoint with m = 1. Its loss even with this credit is 91480.
Two such centres are impossible, so the binomial term is zero.

* If E = 33 then d = 0, and m(pᵢ) ≥ 2. In particular each qᵢ has
  two extra neighbours. If E = 34 then (1) likewise forces
  Q = 4. Thus **each qᵢ has exactly two extra neighbours**.
* If m(pᵢ) = 1 then both internal centres have m = 2. Otherwise
  the combined loss is at least 100060+11230 > 107685.

## 3. Five distributions of side bases

Let sᵢ count the side bases with normal in Hᵢ, the coordinate
plane perpendicular to aᵢ. The bases S₁ and S₂ are sides with
normals p₁ and p₂ respectively. Mark those two sides. Then

    s₁ = m(a₁)+1,    s₂ = m(a₂)+1,    s₃ = m(a₃),
    s₁ + s₂ + s₃ = 8−g.

All three sᵢ are at most three by the k bounds. The first
two are at least two by §2. For g = 2 we have E = 33, so d = 0
also gives s₃ ≥ 2. For g = 0 or 1 at least three octants occur
in every interior triple. By the sign test of
[056 §3](056-six-after-deleting-a-basis.md) every one of those
octants must be missed by some side of each label, so both sign
classes occur at each label and s₃ ≥ 2 again.

This leaves the following five distributions, interchanging 1
and 2 if necessary. The forms count distinct word patterns with
the two marks after applying the sign test and the tetrahedral
symmetries preserving label 3.

| s₁ | s₂ | s₃ | g | Interiors | Forms |
|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 2 | 0 | 16 | 3 |
| 2 | 3 | 3 | 0 | 16 | 4 |
| 2 | 3 | 2 | 1 | 17 | 8 |
| 2 | 2 | 3 | 1 | 17 | 6 |
| 2 | 2 | 2 | 2 | 18 | 10 |

## 4. Tests on the interiors

Use the relations Rᵢ of
[056e](056e-seven-through-thirty.md). These express that two
interiors have present normals in Hᵢ which are equal or
perpendicular. The latter case corresponds to opposite signs of
the product of the other two coordinates. In each plane the
unmarked side normals are unpaired, since any mate in that
plane would give another basis through the axis. In planes
1,2 the only possible paired group is that of pᵢ,qᵢ. Plane 3
has no such group.

Each unpaired normal h in Hᵢ must have an interior neighbour
outside its own side basis. Prescribe aⱼ at one with j in {1,2}
different from i. This hits B and Dⱼ. Omit the side of h and
meet the eight other bases by
[027c](../zero-arcs/027c-nine-required.md). If this side remains
unhit and h has no further interior neighbour, select h since
aᵢ is zero, a contradiction.

For axis i there are uᵢ = 8−sᵢ untouched bases. As in 056f §3,
[051l](../connectivity/051l-quadrant-switches.md) bounds the
number of further interiors at an unpaired normal by uᵢ−4.
Each such interior occurs exactly once in an untouched basis.
The checker requires an extra contact and enforces this upper
bound. In particular a subgroup of neighbours outside the
endpoints of sides of label i has at most two members if
it belongs to an unpaired normal.

For i = 1,2 use the endpoints of Sᵢ to identify the paired
group. Count its **other** interiors by sign. At most three
have the same sign as the endpoints, since pᵢ has m ≤ 3, and
at most two have opposite sign by §2 at qᵢ. The same two bounds
hold on subsets whose normal has yet to be identified, since
the unpaired allowance is at most two. Apply also the 056f
quadrant bounds to the other interiors. Whenever an opposite-sign
relation is chosen both its ends must belong to this paired
group. Reject a mixed group in plane 3.

An extra contact to pᵢ charges a pair of residual bases and
also a pair between Dᵢ and the other residual basis. An extra
contact to qᵢ charges just the latter pair. All these pairs
are disjoint bases and cannot be charged twice. Use 056f §3
for the remaining contact and triangle tests.

Before testing the blocking rows, choose two extra neighbours
of each qᵢ, and two of each pᵢ except in the first distribution
where one per pᵢ suffices. This uses §2. These neighbours
are necessarily interiors, since a plane ray can be perpendicular
only to its axis, its mate in the same plane if present, and
interiors. A neighbour of pᵢ or qᵢ outside the marked side
cannot be an endpoint of any other side of label i. Choose
the first available such contacts in index order, excluding
earlier alternatives in each branch. This leaves a branch
for every actual system.

## 5. Reproduction

Run in this directory with Python 3 and a C++20 compiler using
libstdc++.

    python3 -B path.py

[path.py](path.py) constructs the table of §3 by trying the two
sign classes for each marked side, multisets of words on the
other sides and a multiset of g interior words. It uses the build
of 056f with the two headers [path.hpp](path.hpp) and
[path_search.hpp](path_search.hpp) implementing §4.

| (s₁,s₂,s₃) | Forms | Search nodes | Surviving leaves |
|:---|---:|---:|---:|
| 3,3,2 | 3 | 89,272 | 0 |
| 2,3,3 | 4 | 31,977 | 0 |
| 2,3,2 | 8 | 220,039 | 0 |
| 2,2,3 | 6 | 432,601 | 0 |
| 2,2,2 | 10 | 2,612,738 | 0 |

All 31 forms close, after 3,386,627 nodes in total. The check took
about two minutes on one CPU.
