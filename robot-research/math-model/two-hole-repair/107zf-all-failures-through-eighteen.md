# All nine-basis failures through eighteen available rays

Use nine distinct bases of real rays in dimension three,
including all geometric bases on their union. Mark rays,
counting one mark per occurrence. Each list consists of the
unmarked rays in its basis. A repair is an independent choice
of available rays meeting at least eight of the nine bases.

**Theorem, computer-assisted.** With at most five marks and
at most eighteen available rays, a failure requires exactly
five marks. Up to isometry there are exactly **five weighted
supports**, with weight the number of lists containing a ray.
All have list lengths 1,2,2,2,3,3,3,3,3.

| Support size | Repeated weights | Squared-cosine field | Source |
|---:|:---|:---|:---|
| 16 | 2,2,2,2,2,2 | ℚ(√5) | Two stars, 090f |
| 16 | 2,2,2,2,2,2 | ℚ | First pentagon, 090f |
| 16 | 2,2,2,2,2,2 | ℚ(√5) | Second pentagon, 090f |
| 18 | 2,2,2,2 | ℚ(√6) | Yu–Oh and a pentagon, 107za |
| 18 | 2,2,3 | ℚ(√2) | §2 below |

**Corollary.** In an uncolourable real family of **any
order**, choose two independent rays x,y meeting all but
nine geometric bases. Mark the slots in those nine bases
perpendicular to at least one choice. With at most five
marks and at most eighteen available rays, **x,y extend
to hit all but one basis**. There is no restriction on
multiplicities.

The only new case for the corollary has a threefold ray.
The same projection argument as in
[107zd](107zd-projecting-a-choice.md) works in all of its
placements. In fact the new obstruction has a squared cosine
equal to 1/√2, so like the larger obstruction of
[090h](../matching-cuts/090h-three-repeats-fail-on-thirty.md)
it has no placement over any totally real number field.

## 1. Reduction and enumeration

At most three marks allow repair by
[090f §2](../matching-cuts/090f-smallest-nine-basis-failures.md),
which also covers an empty list. First use five marks. Through
sixteen available rays apply the classification in 090f.
With seventeen or eighteen rays and all weights at most two,
there are five or four doubled rays, respectively. Use
[107x](107x-five-duplicated-rays.md) and
[107zc](107zc-petersen-completion-at-eighteen.md).
These give precisely the first four rows of the table.

This leaves a support of size 17 or 18 with some weight
at least three. As in
[090d §2](../matching-cuts/090d-five-blocked-slots.md),
record each repeated ray by the set of lists containing it.
The sum of the set sizes minus one per set is 5 or 4.
Use [vacancies.py](../matching-cuts/vacancies.py) on the
three possible strings of list lengths. Keep the tests for
a shared pair of rays, an unlisted triangle and a square,
and identify equivalent partial collections as there.

Use the positive clauses, geometry checks and cuts of
[090g §§3–4](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md).
These apply unchanged at higher multiplicities. In particular
choosing a ray of weight w first leaves 5+q−2w marks, with
q the sum of weights on its available neighbours. Thus a
failure requires q ≥ 2w+1 by 090d. Save every graph surviving
both real tests and forbid the conjunction of its positive
extra contacts. Every possible failure contains a saved graph
on the same labels up to symmetry.

| Size | List lengths | Systems | Selection clauses | Signs | Intervals | Saved |
|---:|:---|---:|---:|---:|---:|---:|
| 17 | 112333333 | 856 | 200,299 | 3,140 | 801 | 0 |
| 17 | 122233333 | 1,663 | 495,722 | 478 | 26 | 0 |
| 17 | 222223333 | 724 | 289,113 | 5 | 0 | 0 |
| 18 | 112333333 | 206 | 91,000 | 7,040 | 2,148 | 0 |
| 18 | 122233333 | 348 | 197,503 | 1,094 | 236 | 15 |
| 18 | 222223333 | 162 | 125,974 | 13 | 14 | 0 |

All 3,959 systems returned status 20. The fifteen labelled
survivors on four systems give **two** graphs on forgetting
the lists. Seven are graph A below and eight are graph B.
We determine the consequences of the positive contacts alone,
so the statements also cover any supersets removed in the
calculation.

## 2. Two graphs and their exact geometry

Number the rays 0 through 17. Here are both graphs. In each
line `j x y` requires the two pairs j,x and j,y. Starting
with 16,17,u,9, construct ray j as the common normal N(x,y).
The first three pairs are 16 with 17, u with 16 and 9 with
17. The last three pairs are listed separately.

~~~text
    A, u = 5             B, u = 7
    11  5  9             11  7  9
    15 16 17             15 16 17
     6  5 11              5 11 15
     8 11 15              8  7 11
    10  9 11             10  9 11
     7  8 11              6  5 11
     1  6 17              2  6 17
    12  6 15              3  6 16
     0  1  8             13  3  9
    13  7 12             14  2  7
    14 10 12              0  2 10
     4  0 16              4  3  8
     3  4  6             12 13 15
     2  8 14              1  4  5

    2 3, 4 13, 13 14     0 1, 12 14, 13 14
~~~

Take 16,17,15 as coordinate axes. Rescale them to put
u = (0,1,1) and 9 = (1,0,1). All indicated entries are
nonzero by distinctness. Write the metric as diag(a,b,1)
with a,b positive. The common normal is the cross product
of the metric images. Factors common to its entries can
be divided out since the cross product is nonzero at any
distinct placement.

In A, the pairs (4,13) and (2,3) respectively require

    a−1 = 0,          2ab+a−b² = 0.

For instance the final dot products, up to nonzero scaling,
are b²(a−1)(ab+a+b) and −ab(ab+a+b)²(2ab+a−b²).
Thus a = 1 and b = 1+√2. Substitution gives distinct rays
with exactly graph A. All squared cosines lie in ℚ(√2).
Between 5 and 17 the squared cosine b/(b+1) is 1/√2. Its
conjugate is negative, impossible if there were representatives
in a totally real field since applying a real embedding still
gives nonnegative squared cosines.

In B, (0,1) and (12,14) give

    a−b = 0,          ab−a−b = 0,

with factors b(a+b)(ab+a+b)² and b(ab+a+b), respectively.
Thus a = b = 2. The placement forces one additional pair
(5,12), since 5 and 12 are (−1,1,0) and (1,1,0).
Together with 15 they give a sixth orthogonal triple.
There are only five lists of length three. Hence B cannot
occur.

## 3. The last weighted support

In A the five triples are

    5 6 11       7 8 11       9 10 11       12 13 14       15 16 17.

To check the possible list labels afresh use
[nine_small.py](../matching-cuts/nine_small.py) on A as
in 090f. Try every choice of three pairs outside the triples
and one singleton. Require coverage and no independent weight
eight. There are eight choices, all with weight three on 11,
weight two on 6 and 8, and weight one elsewhere. All admit
independent weight seven. One example has

    0       1 6       2 8       3 4

as its remaining lists.

For the corollary fix x,y causing the marks. In each choice
of lists, x must block two of the three pair normals, say i,j
after interchanging x,y if needed. If s is the singleton
and k the third normal, the forced positions are those of
107zd §3.

    x = N(i,j),   p = N(s,x),   q = N(s,p),   y = N(q,k).

The checker verifies x is nonorthogonal to k and q differs
from k. Of the 24 possibilities two force forbidden
coincidences. The other 22 attain the required lists with
actual choices and distinct rays. Starting with x, there
are in total 192 independent selections covering the nine
bases, at least one per placement. Starting with y, there
are 770. In each case every selection passes the projection
test of 107zd §2. Thus all bases through the other choice
can also be met, contradicting uncolourability. For the other
four weighted supports use 107zd directly.

## 4. With only four marks

In fact **at most four marks allow repair through nineteen
available rays**, with arbitrary sources of the marks. By
[107w §1](107w-two-stars.md) only support sizes 18 and 19
remain. With four marks we have 23 available slots, so in
either case some ray occurs once. Mark any such ray too.
If the original lists failed, each padding would still fail.
There is no failure on seventeen rays, leaving only size
nineteen before padding.

Both failures on eighteen rays have lengths 1,2,2,2,3,3,3,3,3.
Consequently all rays of weight one had to lie in lists
of the same original size. The length-one case would give
an empty list. The length-two case is impossible since only
eight slots can lie in pairs and there are at least fifteen
weight-one rays. The length-three case means that the two
original lists of length two used only repeated rays. But
in both exceptions every pair contains a weight-one ray.
For A, the only repeated rays 6,8,11 cannot supply such a
pair since 6 and 8 share the normal 11, and each occurs
in a triple with 11. For the other exception this is explicit
in [107za](107za-yu-oh-and-a-pentagon.md).

## 5. Replay

Use [high_repeats.py](high_repeats.py) and
[high_support.py](high_support.py) from this directory.
The first uses the graph canonisation from
[check.py](../flat-data/check.py). The second computes with
integer pairs for r+s√2. It also checks the projections with
[project_pair.py](project_pair.py). Use P as in 090g. The
first run stopped at the first positive graph in each system
and reran the four such systems to exhaustion. This replay
exhausts them directly. Geometry cut counts can vary with
solver order.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/high-repeated.XXXXXXXX")
python3 -B high_repeats.py --solver "$w/check.cpp"
c++ -O3 -march=native -std=c++20 -I.. -I"$P/include" \
    "$w/check.cpp" "$P/lib/libcadical.a" -o "$w/check"
python3 -B high_repeats.py | "$w/check" > "$w/log" 2> "$w/left"
python3 -B high_repeats.py --check "$w/log" "$w/left"
python3 -B high_support.py
~~~
