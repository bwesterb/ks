# Eight bases admit a uniform positive margin from the equator

**Theorem, computer-assisted.** Given a real unit vector v in dimension
three and at most eight required orthogonal triples, there is an
independent set meeting them all whose every member x satisfies

    c(x) = |v·x|² > δ = 1/3200.

Use unit representatives. Independent means no two chosen rays are
perpendicular. The result also allows orthogonal pairs as contexts
if each pair's normal h satisfies c(h) ≤ δ. Complete each such pair
by h, which the theorem prevents us from choosing.

**Consequences.**

* In an uncolourable family of T required triples every closed cap of
  radius 1° meets at most T−9 triples. Otherwise select all rays in
  that cap and apply the theorem at its centre v to the remaining
  at most eight triples. A ray perpendicular to one in the cap has
  squared height at most sin²(1°) < δ. The selections therefore combine
  to a colouring.
* Any two rays missed together by at most eight required triples in
  such a family make an angle **greater than 2°**, by taking the cap
  centred at their midpoint. This adds an eighth row to the separation
  bounds of [025c](../cap-cover/025c-angular-separation.md). The present
  argument concerns independent selections and leaves the associated
  question about covering by gaps open.
* Suppose nine triples missing v force v to zero. Call their rays
  perpendicular to v horizontal. For **each** nonhorizontal ray x of
  those triples, some horizontal ray h has |h·x|² > δ. Otherwise select
  x, remove all triples containing it and use the theorem with pole x
  on the other at most eight. Every selected ray avoids horizontals
  and is compatible with x and v, a contradiction. In particular
  c(x) < 1−δ. If exactly two triples have horizontal rays h₁ and h₂,
  the squared sine of the angle between h₁ and h₂ exceeds 2δ. Indeed
  apply the bound with h₂ to both nonhorizontal rays of the first
  triple and add.

The theorem strengthens [027c](027c-nine-required.md). Its proof
reuses the arc and sign checkers. Run `python3 -B margin.py` with
assertions enabled in this directory.

## Subtracting the small heights

For k triples, 1 ≤ k ≤ 8, prove the result with threshold
δₖ = 2^(8−k) δ by induction. Remove all rays with c ≤ δₖ from
consideration, calling the others active. Each triple has at least one
active ray. If a triple has only one active ray x, take it. Then
1−c(x) ≤ 2δₖ. Solve the other k−1 triples by induction. Every ray the
induction supplies has height greater than 2δₖ, thus cannot be
perpendicular to x. The empty family is immediate. The induction
also handles duplicated triples, so assume distinct originals.

We are left with b active pairs and k−b full triples. The two
heights of each pair sum to at least 1−δₖ. Use the angular selection,
winner argument and piecewise affine functions U and Q of
[027b](027b-eight-contexts.md). Rank inactive rays last and select
only active rays. The full triple score L and the upper bound C for
an active contact are unchanged. A contact uses disjoint original
triples with two perpendicular active rays between them. There is at
most one such pair. Write m for the number of **distinct pairs of
contact ends**.

Put A(c,d) = U(c)+U(d)−Q(c,d). If A ≥ B′ for c+d ≥ 1−δₖ then a
necessary condition for failure is

    (k−b)L + b B′ − m C ≤ (k−1)P.                              (1)

Here 0 ≤ c,d and c+d ≤ 1. Recall that B is the minimum of A at
c+d = 1, N is the grid size and the grid subscripts are in units
of 1/N. For k ≤ 7 use B′ = B−Hδₖ where H bounds the slope of A in
the second argument from above. It suffices to take

    H = max(0, max N(Aᵢ,ⱼ₊₁ − Aᵢ,ⱼ))     over i+j < N.

Each small triangle has one grid edge parallel to the second axis.
The table [arcs3](arcs3.txt) gives H = 115547677440. The checker
verifies k min(L,B′) − (k choose 2) C > (k−1) P throughout this
range. This finishes the induction below eight.

For k = 8 use B′ = B−Gδ with

    G = max(0, max N(B − Aᵢ,ⱼ))          over i+j = N−1.

Indeed A ≥ B−G(1−c−d) at all vertices of the last strip
c+d ≥ 1−1/N and hence throughout it by affine interpolation.
All tables have N < 3200.

## Angular exclusions

The [checker](margin.py) verifies the arc tables by the integer
procedure of 027b and checks the strict reverse of (1) in these cases.

| Table | N | G | b | m excluded |
|---|---:|---:|---:|---:|
| [margin2](margin2.txt) | 48 | 88294760592 | 0,1,2 | ≤28 |
| [arcs3](arcs3.txt) | 48 | 110939292096 | 3 | ≤26 |
| [margin4](margin4.txt) | 64 | 121750933248 | 4 | ≤25 |
| [arcs5](arcs5.txt) | 48 | 98211933888 | 5 | ≤25 |
| [arcs5](arcs5.txt) | 48 | 98211933888 | 6,7,8 | ≤28 |

There are at most 28 contacts even before merging repeats. Thus
only b = 3, 4, 5 remain, with at most 1, 2, 2 missing contacts
respectively. Count missing contacts on the original eight triples
before merging any repeats. In particular every two original triples
sharing a ray give a missing contact.

## Sign exclusions with tilted pair planes

For any subfamily with pairwise disjoint active contexts we still
have conditions 1, 2 and 4 of [027c](027c-nine-required.md) and its
four-cycle test. For condition 1, orient each active x toward v.
Expand x·v in another original frame. Any deleted term contributes
at most √δ while x·v > √δ. Thus some active term is positive.
Conditions 2 and 4 only use expansion through full triples.
We **drop** condition 3 entirely, since the pair planes may tilt.
Two original frames sharing only a deleted ray have their active
pairs in the same plane. Cross orthogonality would force an active
coincidence, so their sign matrix has no zero entries.

The checker runs the same classification as 027c with all 2 by 2
sign matrices satisfying condition 1 and the prescribed number of
zeroes. This gives 8 matrices with one zero and 7 with none.
All other matrix counts are unchanged. The following configurations
are impossible. P counts pairs, F counts full triples, and every
omission listed is between pairs. Number the pairs starting at 0.
The final columns count surviving assignments after the pair signs
and each additional full triple.

| Row | P | F | Omissions | Pairs alone | +1 | +2 | +3 | +4 | +5 |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|
| A | 3 | 4 | None | 40 | 322 | 528 | 176 | 0 | |
| B | 3 | 5 | 01 | 56 | 1572 | 10312 | 6490 | 112 | 0 |
| C | 4 | 3 | 01 | 5152 | 6552 | 958 | 0 | | |
| D | 4 | 4 | 01, 23 | 11760 | 83888 | 75500 | 120 | 0 | |
| E | 4 | 2 | None | 2176 | 96 | 0 | | | |

For b = 4 or 5, if one context meets all omissions, discard it.
The rest contain A or E with complete contacts and therefore
disjoint active contexts. Thus there are exactly two disjoint
omissions. For b = 3 complete contacts are impossible by A, so
there is exactly one omission.

No two remaining contexts can share an active ray x. They would be
an omitted pair, with both in contact with every third context.
If x has a perpendicular active ray y in such a third context, the
two contacts using x,y merge. This contradicts the lower bound on
m, since the omissions already exhaust the allowance. Otherwise
select x and solve the other six by induction.

We can now use all five sign exclusions.

* For b = 3 an omitted contact between pairs gives B. Otherwise
  discard a full endpoint of the omission to get A.
* For b = 4 two omissions between pairs give D. With just one
  between pairs, discard a full endpoint of the other to get C.
  With none, discard one full endpoint of each to get E.
* For b = 5 two omissions between pairs give C after discarding
  a pair endpoint of one. With just one between pairs, discard
  a pair endpoint of it and a full endpoint of the other to get E.
  With none, at least one omission joins a pair to a full triple,
  since there are only three full triples. Discard its pair endpoint
  and a full endpoint of the other omission to get E.

This completes the proof, pending independent checking and
formalisation.
