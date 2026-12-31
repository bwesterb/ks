# Boundary types after deleting a basis

Take a set X of distinct real rays in dimension three. Require one
selection per listed basis and at most one per perpendicular pair.
Fix a listed basis B = {a,b,c}. Remove **all three rays** and every
condition involving one of them to give Y. Write t for the remaining
number of listed bases, at least six for a KS system by
[056](056-six-after-deleting-a-basis.md). We study the type, meaning
the possible restrictions of colourings of Y to the boundary.

## 1. Four states per removed ray suffice

For each i in B let Nᵢ be its neighbours in Y. Each other listed
basis through i contributes a disjoint pair of rays in Nᵢ. Write
kᵢ for the number of these pairs. Call i private if kᵢ = 0 and
shared otherwise. The three neighbourhoods are disjoint, and there
are no edges between different neighbourhoods. In frame coordinates
these are non-axis rays in different coordinate planes. Within each
plane there can also be perpendicular pairs from unlisted triples.

For a colouring of Y record the following states. Each row of three
states keeps exactly the information needed to decide extension
across the boundary.

| State | Condition at i | Values individually possible at i |
|:---:|:---|:---|
| F | Nᵢ has no selection and kᵢ = 0 | both |
| O | Nᵢ has no selection and kᵢ > 0 | 1 |
| Z | Nᵢ has a selection and every listed pair at i is hit | 0 |
| D | Nᵢ has a selection but some listed pair at i is missed | neither |

For example, a selected contact forbids i at one, and an unhit
listed pair forbids it at zero. These tests are exhaustive since a
listed basis meeting B in two rays must equal B. The remaining
condition on the three individual values is exactly one selection.

**Extension criterion.** The system is KS exactly when every
realized row satisfies at least one of the conditions

* some entry is D,
* at least two entries are O,
* the row is ZZZ.

Indeed without a D, a single O can be used, or if there is no O
one can use any F. Thus the type can be compressed to a mask on
at most 27 rows for known private/shared status. This even handles
a colourless Y by its empty mask.

In a KS system, **the requirement to hit B is essential precisely
when ZZZ occurs**. Here the three pairwise exclusions on B are
retained. A colouring when the requirement is dropped must give
all axes zero. An F entry in that row would immediately restore
a colouring of X. A ZZZ row suffices conversely.

## 2. Consequences of private rays

Assume X is ray-critical, meaning it is KS and deleting any ray
gives a colouring. If there are private rays in B, delete any
nonempty subset P of them. Every colouring after deletion has

* all surviving axes of B zero, and
* a selected contact in Nᵢ for every i in P.

Otherwise a selected surviving axis allows restoration of the
private ones at zero, or one of the missing private axes can be
selected and the rest given zero. The surviving system is
colourable, so every such basis has a ZZZ row and is essential.

In particular deleting one private ray leaves **two perpendicular
rays forced to zero simultaneously**. If the private ray had just
one neighbour outside B, that neighbour is forced to one in the
same system. These prescriptions refer to the same set of
colourings and can be tested jointly.

A shared axis is called clean here if kᵢ = 1 and Nᵢ consists of
that pair alone. A clean axis only has states O and Z. When every
shared axis is clean, the allowed rows in a KS system simplify
further. Choose the shared axes first in the order a,b,c.

| Shared axes | All allowed rows |
|---:|:---|
| 0 | ZZZ |
| 1 | ZZZ |
| 2 | ZZZ, OOF, OOZ |
| 3 | ZZZ, OOO, OOZ, OZO, ZOO |

For two clean shared axes the two pair-hit indicators must
therefore agree **on every colouring of Y**. Whenever both are
hit, the private plane must also be hit. For three clean shared
axes either all three pairs are hit or at most one is hit.
If the requirement on B is redundant, no two of the three
pairs can ever be hit together.

## 3. Counts for an always-hit plane

For a loose basis, or one clean shared axis and two private axes,
Y must enforce three separate positive requirements, one on
each Nᵢ. More generally the shared axis a in **any** one-shared
basis has its Nₐ always hit, since O would extend with both
private axes zero.

An always-hit plane needs **at least nine residual bases**. Adjoin
its missing normal i at one, leaving the positive list of Y
unchanged. This would give zero to the entire plane, contradicting
the requirement. Apply [027c](../zero-arcs/027c-nine-required.md).
If there is just one possible contact, it is forced one. It
belongs to a residual basis since otherwise it could be switched
off. Each of its two mates is forced zero and occurs in at least
one basis. The bases through that mate can be dropped when trying
to assign it one. Hence **t ≥ 10** in this case, and for t = 10
every neighbour of the forced one belongs to at most one residual
basis.

Here is a further counting test. Let U be the union of the listed
bases of Y. Each always-hit plane must be hit in U alone, because
rays outside U may all be put at zero. Choose any inclusion-minimal
subset Cᵢ of the contacts still required to be hit. Every x in Cᵢ
occurs in some residual basis. Such a basis contains at most one
member of the three neighbourhoods combined, by the coordinate
argument of 056 §2. Hence for any number of always-hit planes

    Σᵢ |Cᵢ| ≤ Σᵢ Σ_{x in Cᵢ} r_Y(x) ≤ t.                    (1)

These simultaneous requirements use disjoint lists of incident
bases even if their proofs share other bases.

When all geometric bases are imposed on U, available lower bounds
for |U| in terms of h = |Cᵢ| are

| h | 1 | 2 | 3 | 4 | 5 | 6 | 7 | ≥8 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum size of U | 23 | 20 | 20 | 19 | 21 | 23 | 24 | h+18 |

Use [037b](../prescribed/037b-forced-one.md),
[051c](../connectivity/051c-sharp-two-zeros.md) and
[053](../plane-types/053-coplanar-clauses.md),
[053b](../plane-types/053b-five-coplanar-rays.md),
[053c](../plane-types/053c-seven-coplanar-rays.md).
For a shorter positive list the same table can be used after
adding all geometric bases on U and then minimizing Cᵢ again,
provided the strengthened system is colourable. Its irredundant
marking may be smaller. The incident-base inequality (1) continues
to hold for subsets of the original Cᵢ with the original counts.

## 4. Costs of implications between two planes

These statements can also be used for testing a proposed boundary
type in isolation, before the rest of X is known.

Let a and b be perpendicular normals absent from Y, and A and C
sets of non-axis rays in their respective planes. Suppose selecting
a member of C always entails selecting a member of A.

* If C contains a perpendicular pair y,z, then **t ≥ 8**.
  Prescribe a at one and add b with the single positive
  requirement (b,y,z). The prescription forces b zero, hence
  forces a hit on C while A is all zero. This forbids a prescribed
  one on t+1 bases. Apply 027c.
* For every x in C the simultaneous prescription of x and a at one
  is impossible on Y. The bases through x then need no checking.
  If |x·a| ≥ 1/√2 in unit representatives, this gives
  **t−r_Y(x) ≥ 6** by [027g](../zero-arcs/027g-five-contexts.md).
  In a perpendicular pair in C at least one endpoint has that
  overlap, since a lies in their span. The sharper angle-dependent
  tests of [027f](../zero-arcs/027f-two-terminals.md) and
  [027h](../zero-arcs/027h-nine-context-cuts.md) also apply.

In particular, suppose the hit indicators agree on two
perpendicular pairs, one on each plane. At t = 8 all four
endpoints occur in residual bases. Otherwise prescribe an unused
endpoint at one by 027c. Its pair is hit and therefore so is the
other pair. Turning that unused endpoint off contradicts equality.
Here and in this argument the pairs are disjoint and exclude
the axes. The four incident residual bases are different since
two rays of a pair would need its absent normal, and contacts
across the planes are nonorthogonal.

For two clean shared axes and one private axis, selecting any
endpoint of either clean pair forces hits on both other planes.
The two other axes span that endpoint's plane, so at least one
of the two corresponding overlaps is ≥ 1/√2. The six-base test
therefore applies to **each** of the four endpoints. In a whole KS
system the single-ray count of 027c can be stronger. The advantage
of the implication test is that it uses only the type on Y.

## 5. Exact profiles on the two examples

Run the following command here to print all ordered masks up to
permutations preserving the displayed incidence data.

    python3 -B profiles.py

The [checker](profiles.py) uses the exact coordinates from the
[local minimality examples](../../experiments/local-minimality/).
It enumerates independent selections covering all residual bases,
then also tries all subsets of the remaining compatible boundary
rays. This second step matters for contacts left in no residual
basis. For each deleted basis it independently tests whether
dropping the positive requirement alone gives a colouring.

| System | kᵢ up to order | Copies | Residual bases | States realized | Essential |
|---|---|---:|---:|---:|:---:|
| Conway–Kochen 31 | 2,3,3 | 1 | 8 | 24 | yes |
| | 2,2,2 | 1 | 10 | 24 | yes |
| | 1,1,3 | 2 | 11 | 20 | yes |
| | 0,0,3 | 4 | 13 | 5 | yes |
| | 0,1,2 | 4 | 13 | 9 | yes |
| | 0,0,2 | 1 | 14 | 3 | yes |
| | 0,1,1 | 4 | 14 | 7 | yes |
| Peres 33 | 3,3,3 | 1 | 6 | 24 | yes |
| | 1,1,3 | 3 | 10 | 8 | no |
| | 0,0,3 | 6 | 12 | 5 | yes |
| | 0,0,1 | 6 | 14 | 1 | yes |

All 24 blocked rows on the alphabet D,O,Z occur at the central
basis of each example. At the opposite extreme, each of the six
Peres bases with two private axes and one clean shared axis gives
exactly ZZZ. The three individually redundant Peres requirements
can also be removed **simultaneously**. This last assertion needs
a joint test and is checked in the script. It leaves thirteen
listed bases, including the central one, and that basis retains
all 24 rows on deletion.
