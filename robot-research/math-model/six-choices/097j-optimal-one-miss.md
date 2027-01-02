# Smallest selection meeting twelve of thirteen bases

Use a covered flat uncolourable family of 29 distinct real rays
in dimension three with all perpendicularities and all thirteen
geometric bases. Flat means every ray occurs once or twice.
A twice-used ray is ordinary and corresponds to an edge in the
graph of bases. Write ν for its maximum matching size.

**Theorem, computer-assisted.** The minimum size of an independent
selection meeting twelve bases is **12−ν**. More explicitly,

* if ν = 5, some maximum matching extends by two private rays,
* if ν = 4, some maximum matching extends by four private rays.

These are the only cases. The statement guarantees one suitable maximum
matching. The proof leaves the question for a specified
matching open.

Indeed an independent selection with p ordinary choices and q
private choices hits 2p+q bases. The ordinary choices form a
matching, so 2p+q ≤ p+q+ν. This proves the lower bound. By
[094h](../loose-thirteen/094h-all-ordinary-pairs.md) every
matching actually does give independent ordinary choices. The
same note gives 45 possible incidence patterns at ν = 5 and
15 at ν = 4. In the 15 patterns with no full basis use
[097i](097i-seven-independent-choices.md), which gives the
bound with equality at ν = 5.

## 1. Testing the 45 patterns with a full basis

Each maximum matching M leaves exactly 13−2ν unhit bases,
pairwise disjoint. Each has a private ray. In fact every
full basis, meaning one with three ordinary rays, is covered
by every maximum matching because it has a pendant neighbour
by [094e](../loose-thirteen/094e-two-pendant-neighbours.md).
An unmatched ordinary ray at a vacancy is already blocked by
its other basis, which is hit.

Suppose equality cannot be attained. For every M, skip one
unhit basis F and take one private ray at every other unhit
basis. Then M and the added choices must include a perpendicular
pair. Require the disjunction of those possible pairs. With
no extra ordinary pair the disjunction contains only ordinary
to private and private to private pairs. For example, when
ν = 4 the five vacancies give five choices of F. Each contributes
the product of the numbers of private choices at the other
four vacancies, before removing unavailable pairs.

Use the whole-pattern solver and tests of
[097i §2](097i-seven-independent-choices.md) with no obstruction
library. The hypotheses imply ray criticality as there. Use
[094h](../loose-thirteen/094h-all-ordinary-pairs.md) in place
of 094g to forbid all extra ordinary pairs with a full basis.
The additional clauses for ν = 4 are mode 16 of
[choices.inc](../flat-cost/choices.inc). Mode 14 at ν = 5
is unchanged. There are no candidates and no unresolved cases.

| ν | Full bases | Patterns | Matchings | Added clauses | Conflicts |
|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 3 | 76 | 6,066 | 845,590 |
| 4 | 2 | 8 | 199 | 15,376 | 1,447,735 |
| 4 | 3 | 4 | 70 | 5,760 | 619,601 |
| 5 | 1 | 20 | 165 | 1,924 | 13,976,890 |
| 5 | 2 | 10 | 70 | 824 | 1,223,437 |
| Total | | 45 | 580 | 29,950 | 18,113,253 |

For replay use [maximum.py](maximum.py) from this directory.
The first command checks the combinatorial counts. For the
second, pass the nauty and CaDiCaL installation prefix used in
[032g](../flat-cost/032g-which-pairs-to-try.md).

    python3 -B maximum.py
    python3 -B maximum.py "$prefix"

The second command fails on any candidate or search reaching
the cap of twelve million conflicts. The largest completed
search used 7,365,569 conflicts, on pattern 361.

## 2. Size of a set of generators

Take a minimum selection as above with missed basis F. By
[107i](../two-hole-repair/107i-two-generating-classes.md),
adjoining common perpendiculars recovers the family from these
seven or eight rays unless F consists of three private rays of
degree three. In that case the same closure recovers exactly
the family outside F. When the family is recovered, the squared
cosines within the selection generate the entire squared-cosine
field by [107r](../two-hole-repair/107r-the-field-of-any-generating-choice.md).

In the seven-choice case there are at least two interior
choices in the F frame by
[107m](../two-hole-repair/107m-two-interiors-at-thirteen.md).
This includes patterns with a full basis. The size calculation
alone gives no uniqueness of a selection or of its geometry.
