# Counting right angles that leave only four or five interior bases

Take 29 real rays in dimension three covered by exactly twelve
geometric bases. Impose all right angles and bases. In an
uncolourable system on [flat12 line 33](../flat-data/flat12.txt#L33)
there are **at least six** perpendicular pairs outside the bases
with the following property. Use the pair as the first two axes of a
frame. Just **four or five** bases have every member off all three
coordinate planes. On line 41 there are **at least two** such pairs.
These are the two slow patterns in
[032c](../flat-cost/032c-inside-the-slow-patterns.md).

The new step is a counting inequality proved by hand below. It
works for any number of bases, including colourable systems. The
applications use earlier computer-assisted bounds. For 17 of the
31 surviving twelve-base patterns it gives a choice of one or more
such frames. This can help choose a small starting configuration.
It does not prove that the frames are impossible.

## 1. The inequality

Let T be the number of bases. Assume every ray is private or
ordinary, occurring once or twice respectively. There are O
ordinary rays. Let ℓ count loose bases, those with three private
rays. Call rays in a common basis mates. Let E count extra
perpendicular pairs, those having no common basis. At a ray x write

    z = number of ordinary mates,
    m = number of extra neighbours,
    q = number of ordinary extra neighbours,
    k = z + m + q.

In particular k counts bases missing x that contain a neighbour of
x. Two members perpendicular to x would force the third member to
be x. For an extra pair xy the sets of bases counted by k(x) and
k(y) are disjoint. A basis missing both axes cannot contain a
common perpendicular to them since that ray is absent. Nor can
it contain separate non-axis members perpendicular to different
axes, since those two members would have a single common nonzero
coordinate. Thus exactly T−k(x)−k(y) bases avoid all neighbours
of both ends. This also excludes bases through either end.

Use two correction terms, both counted on ordinary rays only,

    δ = Σ (z−2)₊,       C = #{x with m = q = 1}.

**Theorem.** Give each extra pair xy the weight

    min(4, (k(x)+k(y)−6)₊).

Then the sum W of the weights satisfies

    W ≥ 4E − 15T + 12O − 3ℓ − δ − C.                         (1)

Here is a slightly stronger version. Give x a charge on xy using
the table. The first type is x itself, the second is y. P means
private and O ordinary.

| k(x) | P to P | O to O | O to P | P to O |
|---:|---:|---:|---:|---:|
| 1 | −1 | — | 0 | — |
| 2 | −1 | −1 | 1 | −2 |
| 3 | 0 | 0 | 2 | −2 |
| 4 | 1 | 1 | 2 | −1 |
| 5 | 1 | 2 | 2 | 0 |
| 6 | 2 | 2 | 2 | 1 |
| ≥ 7 | 2 | 2 | 2 | 2 |

The dashes are impossible since an ordinary neighbour costs two
in k. The sum of both charges is at most the weight. Indeed for
k sums at most six, seven, eight, nine and at least ten, the
respective upper bounds are 0,1,2,3,4 by adding table entries.

Write L(x) for twice m minus the charges given to x. At an
ordinary x also subtract one from L if m = q = 1. We claim

    private x    L(x) ≤ 6,4,3    for z = 0,1,2 respectively,
    ordinary x   L(x) ≤ (2−z)₊.

For a direct verification the table gives the largest L or zero
if larger. In column k use q from zero to floor((k−z)/2) and
m = k−z−q. There are m−q private neighbours and q ordinary ones
among the extras. At k ≥ 7 all charges equal two.

| Type and z | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| P,0 | 3 | 6 | 6 | 6 | 5 | 3 |
| P,1 | 0 | 3 | 4 | 4 | 4 | 2 |
| P,2 | 0 | 0 | 2 | 3 | 3 | 2 |
| O,0 | 2 | 2 | 2 | 2 | 0 | 0 |
| O,1 | 0 | 1 | 1 | 1 | 0 | 0 |
| O,2 or more | 0 | 0 | 0 | 0 | 0 | 0 |

Let bᵢ count bases with i ordinary rays. The sum of private
bounds is 18ℓ+8b₁+3b₂. The sum of ordinary bounds is
2O−2b₂−6b₃+δ, since each basis contributes i(i−1) to the sum
of z over ordinary rays. Using Σ bᵢ = T and Σ i bᵢ = 2O, the
total upper bound is 15T−12O+3ℓ+δ. Since Σ m = 2E, the sum of
all charges is 4E−C−Σ L. This proves (1), even with W replaced
by the signed sum of the charges.

## 2. Turning the inequality into a small frame

For an extra pair xy the frame through x,y has absent third
axis. Each of its interior bases, those with no zero entries,
omits one of the four projective octants. For uncolourability
**all four omissions are necessary**, by the closed octant
selection in [056aw §1](../base-types/056aw-six-alternating-paths.md).
Each interior basis avoids all neighbours of both ends. Thus
k(x)+k(y) ≤ T−4. At T = 12 a positive weight is either one
or two. At weight two exactly four bases are interior, and the
six paths in 056aw are compulsory. At weight one there are
four or five interior bases. If there are four, there is one
side in the plane perpendicular to the absent axis.

At 29 covered rays, twelve geometric bases force flatness
and ray criticality by [066f](../flat-cycles/066f-three-interior-edges.md).
Here O = 7. By [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
k ≤ 4 at ordinary rays and k ≤ 5 at private ones.
By [066i](../flat-cycles/066i-ordinary-extra-matching.md) every
extra pair of ordinary rays has k = 3 at each end. In particular
C is at most the number c of ordinary rays with z = 1.
The only possibilities for positive **total charge** are

| Types in order | One unit, ordered k values | Two units |
|:---:|:---|:---|
| P,P up to swapping | (3,4), (3,5) | (4,4) |
| O,P | (2,5), (3,4), (4,4) | (3,5) |

It suffices to search rooted at one of these seven types
whenever the lower bound is positive. For example (4,3)
in O,P order has zero charge and is unnecessary. Negative
charges only increase the number of positive ones required.

## 3. Counts by pattern

Use E ≥ 26 from 066f, with improvements from
[056r](../base-types/056r-blocked-candidates.md),
[066e](../flat-cycles/066e-ordinary-comparison.md),
[066g](../flat-cycles/066g-high-ordinary-pair.md) and
[066h](../flat-cycles/066h-seven-patterns.md).
Let B = 4E−96−3ℓ−δ−c using these lower bounds. The table
includes every surviving line with B positive. At least
ceil(B/2) **different extra pairs** have one of the seven
types. If no pair earns two units the bound doubles before
rounding, to B.

| Line | ℓ | δ | c | E at least | B | Pairs at least |
|---:|---:|---:|---:|---:|---:|---:|
| 31 | 2 | 0 | 4 | 27 | 2 | 1 |
| 32 | 2 | 0 | 2 | 27 | 4 | 2 |
| 33 | 1 | 0 | 2 | 28 | 11 | **6** |
| 39 | 2 | 0 | 2 | 27 | 4 | 2 |
| 40 | 2 | 0 | 4 | 27 | 2 | 1 |
| 41 | 2 | 0 | 6 | 28 | 4 | **2** |
| 43 | 2 | 1 | 1 | 27 | 4 | 2 |
| 44 | 1 | 0 | 4 | 28 | 9 | 5 |
| 45 | 0 | 0 | 2 | 29 | 18 | 9 |
| 46 | 2 | 0 | 0 | 27 | 6 | 3 |
| 47 | 2 | 1 | 3 | 27 | 2 | 1 |
| 48 | 2 | 0 | 4 | 27 | 2 | 1 |
| 49 | 1 | 0 | 6 | 28 | 7 | 4 |
| 50 | 1 | 1 | 1 | 27 | 7 | 4 |
| 51 | 1 | 0 | 2 | 28 | 11 | 6 |
| 52 | 0 | 0 | 0 | 29 | 20 | 10 |
| 53 | 0 | 0 | 4 | 29 | 16 | 8 |

Every additional extra pair raises B by four. If no extra pair joins two
ordinary rays, add c back to B. This would give at least
seven pairs on 33 and five on 41, and a positive bound also
on lines 26 and 30.

Run **python3 -B pairs.py** in this directory for the two local
tables and the specialisations. The [script](pairs.py) imports the
earlier 056r degree bounds. The general inequality uses only
the two small tables and incidence counting.
