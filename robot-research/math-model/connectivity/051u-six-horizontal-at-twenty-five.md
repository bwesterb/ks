# Neighbours of a forced one through 25 rays

**Theorem, computer-assisted.** Suppose a family of at most 25
distinct real rays in dimension three does not allow u to receive
zero. Then **every perpendicular neighbour of u has degree at
most five**. Count all geometric perpendicularities and bases.

In particular, take a KS family on at most 30 rays with a twice-used
ray x whose four mates all occur just once. Suppose x has exactly
one further neighbour u. Then **every neighbour of u other than x
has degree at most six**. Indeed remove x and its four mates. The
remaining family forces u to one since otherwise we can select x
and restore its mates at zero. No mate of x is perpendicular to u,
as that would complete the pair x,u to a basis. Each remaining
neighbour of u loses at most one neighbour by the removal, since
it has at most one common perpendicular with x.

## 1. Reduction

[037](../prescribed/037-horizontal-choice.md) bounds each such
degree by N−19. We only need to exclude degree six at order 25.
Call the proposed neighbour v. Write H for its six perpendicular
neighbours including u and A for the other eighteen rays, called
active. There are p perpendicular pairs within H, with 0 ≤ p ≤ 3.

Every ray in A or H other than u belongs to a basis and has
degree at least three. Otherwise delete it. The resulting 24 rays
still force u to one, since an uncovered ray can be restored at
zero and a ray with just its two mates as neighbours can always
be restored. This contradicts
[051t](051t-four-and-five-horizontal.md), as v retains at least
five neighbours. Also u belongs to a basis. By
[030e](../active-extension/030e-nineteen-companions.md), a family
with just eighteen active rays has some colouring, in which an
uncovered u could be given zero. We allow v itself to be uncovered.

Choosing v would set H to zero, hence is impossible. Take a smallest
subset of A on which no independent selection hits all active
triples and all active perpendicular pairs with a common normal
in H. As in 051t, retain all active triples on that subset and
minimise the pair requirements and then the extra edges. At
least fifteen vertices are needed by
[028](../active-rays/028-fifteen-active-rays.md).

* Size fifteen gives the pointed twenty-ray example of
  [051e](051e-integer-forced-zero.md). Adding
  five rays to it still allows u zero by [051h](051h-five-more-rays.md).
* At size sixteen use the 185 initial extensions by two active
  rays of [030d](../active-extension/030d-eighteen-active-reduction.md).
  Its enumeration applies since both added rays are covered and
  have degree at least three. The completion records all active
  triples. Filter at depth one, leaving 104 cases. The original
  five horizontal normals are distinct and pairwise nonorthogonal
  by [053b](../plane-types/053b-five-coplanar-rays.md), so p ≤ 1.
* At size seventeen use the 57 representatives of
  [030c](../active-extension/030c-eighteen-nonorthogonal.md).
  The remaining active ray has a basis. Enumerate one such basis
  after labelling, as in [051j](051j-five-horizontal.md).
* At size eighteen use the 565 representatives of 030e and
  the ten-context exception dealt with below.

In all cases at least three horizontal labels are required by the
two-terminal argument of [051g](051g-low-degree-mates.md). In
particular, two labels would forbid 00 on at most twenty rays,
so [051h](051h-five-more-rays.md) applies directly.

### The ten-context exception

The four original normals of [091](../cubic-zero/091-ten-bases-forcing-zero.md)
occur in H. Every original colouring extends by 091 §4.
An original horizontal can be given zero or one, so a new mate
of one can also receive zero. Give an unpaired new ray zero.

It remains possible that the **two new horizontals form a pair**.
To give one of them zero, select its mate. That mate is
perpendicular to at most one active ray, by the repetition list of
091 §4. If there is such an active ray, prescribe zero there in
the original 23 rays by
[057zzg](../large-stars/057zzg-always-assign-zero-on-23.md).
The desired assignment now extends. Thus no horizontal is forced.

## 2. Checking the labels

Use [six_horizontal.py](six_horizontal.py), following 051j.
Assign the retained pairs to the six labels up to symmetries
of the horizontal matching. Distinct pairs at the same label
must have disjoint active neighbourhoods. Pairs at perpendicular
labels cannot have an edge between their endpoints, since their
projections are perpendicular while their components along v are
nonzero. Filter the assignments at interval depth one. At initial
size seventeen insert the last basis as above and filter again.

Test optional edges individually at depth one. At each node add
all remaining options together. Discard if that graph leaves a
member of A or H uncovered. Also discard if for every horizontal
there exists a colouring assigning both it and v zero. Such a
colouring survives removal of any optional edges. Otherwise branch
on whether an optional edge occurs, dropping incompatible edges as
in 051j. At a terminal failure apply the interval test at depth 34.

| Initial size | p | Assignments | After filter | After adding last basis and filtering | Edges tried | Options | Nodes | Terminal failures |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 0 | 457 | 99 | — | 2425 | 579 | 3049 | 0 |
| 16 | 1 | 3896 | 246 | — | 6145 | 1827 | 4922 | 0 |
| 17 | 0 | 274 | 86 | 998 | 29340 | 7395 | 8542 | 0 |
| 17 | 1 | 2088 | 372 | 2584 | 74161 | 9907 | 16974 | 26 |
| 17 | 2 | 3381 | 165 | 698 | 22363 | 1991 | 4870 | 30 |
| 17 | 3 | 555 | 7 | 13 | 460 | 12 | 13 | 1 |
| 18 | 0 | 4281 | 1049 | — | 33551 | 9469 | 10127 | 0 |
| 18 | 1 | 31607 | 3894 | — | 120787 | 21136 | 25118 | 54 |
| 18 | 2 | 48295 | 1917 | — | 58979 | 3861 | 5651 | 34 |
| 18 | 3 | 7022 | 25 | — | 764 | 16 | 25 | 0 |

All 145 terminal failures are excluded by the interval test.
For size seventeen the four counts of proposed last bases before
filtering, ordered by p, are 2574, 10185, 4224 and 152.

Use the size-seventeen logs of 030c and the six size-eighteen
logs of 030e in their original order. For example, in Bash,

~~~bash
python3 -B six_horizontal.py --seventeen /tmp/ks-ctx17 \
    --eighteen /tmp/ks-ctx18/part{0,1,2,3,4,5}
~~~
