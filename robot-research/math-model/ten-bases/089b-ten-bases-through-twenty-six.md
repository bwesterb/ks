# Ten geometric bases allow a prescribed zero through 26 rays

**Theorem, computer-assisted.** On at most 26 distinct real rays
in dimension three with at most ten geometric bases, any
specified ray can be assigned zero. Impose all perpendicularities
and require one chosen ray in each basis.

For at most nine bases use
[057c](../type-costs/057c-one-and-two-terminal-table.md).
For ten, only order 26 remains by
[089](089-no-forced-one-on-25.md). As there, count just the
rays covered by bases. Uncovered rays can always be restored
at zero.

## 1. Computation

Use [089 §§1–3](089-no-forced-one-on-25.md) unchanged, including
the one-wing case. If the proposed one u cannot be zero,
it occurs in W = 1 or 2 bases. Every neighbour of u is private.
With one wing both of its mates must each have at least two
distinct neighbours among the nine remaining bases and at most
six occurrences of such neighbours. The proof of 089 §1
gives these bounds independent of order. In both cases the
excess of occurrences in the rows is 31−W−26, hence at most
four as required in the generator. No later order bound is used.

Run [wings.py](wings.py) with assertions enabled.

~~~bash
python3 -B wings.py 1 26
python3 -B wings.py 2 26
~~~

| W | Words | Forms | Nodes | Retained clauses | Leaves |
|---:|---:|---:|---:|---:|---:|
| 1 | 1,127 | 4,066,239 | 2,941,789,274 | 4,594,011,341 | 0 |
| 2 | 423 | 176,367 | 270,315,124 | 264,681,895 | 0 |

The long one-wing run used the development version of the
same solver. The public generator reproduced its input byte
for byte. The solver changes remove unused bookkeeping and
stop on the first unresolved record instead of after ten
leaves. Neither affects a zero-leaf search. As a cross-check,
the public search on the first 50,000 forms and last 300
reproduced the progress counts on the initial segment.
The two-wing run was also repeated with the public code.

## 2. A boundary condition for any independent selection

Take an uncolourable family with T geometric bases. Let S
be an independent selection and V the union of the bases
it misses. Suppose it misses at most ten bases. If **at
most one ray of V is perpendicular to any member of S**,
then

    |V| ≥ 27.

In fact the geometric bases on V are exactly the missed
bases, since S is disjoint from V. Otherwise colour V
giving the possible single neighbour zero. Use S on the
complement and set every other ray to zero. This colours
the family. In particular at order 31 and T = 12 a twice-used
ray with four private mates needs at least two extra neighbours,
extending the first application in 089.

## 3. Predecessors through order thirty

Take a ray-critical family of order N. A private ray occurs
in just one basis. If it has degree three, point an arrow
from it to its unique extra neighbour. Mark predecessor
bases of y as in [056bh §1](../base-types/056bh-cubic-arrows.md).
First mark the bases of sources pointing to y. Then keep
marking new bases pointing to private slots of marked bases.
Never use y as a source.

The chosen sources are independent by 056bh. Their only
possible neighbour on surviving bases is y. Consequently
if T−10 bases are marked, they lose in total **at most
N−27 rays** from the union of bases, including one designated
source each. There can be no more than T−10 marks by 056bh.
Thus

* at order 29 and T = 13 there are at most two marks,
* at order 30 and T = 14 there are at most three marks,
* at order 30 and T = 13, three marks require exactly
  one private slot each, with both other slots surviving,
* at order 30 and T = 12, two marks lose at most three
  rays between them.

In the third case all three arrows point **directly** to y.
A later arrow into an earlier marked basis would target its
only private slot, itself an earlier source. That source
already has its sole extra neighbour at y or in a still
earlier marked basis. This is impossible. The six remaining
slots of the three marked bases are distinct, since two
different sources already share the common perpendicular y.
On the 27 surviving rays these six slots therefore give a
matching of three perpendicular pairs outside the ten bases.
