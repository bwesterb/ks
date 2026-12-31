# Classification through 33 rays in the thirteen planes

Let \(\Sigma\) be the union of the planes perpendicular to
the thirteen Yu–Oh poles Y. Equivalently a ray belongs
to \(\Sigma\) just when its absolute coordinates sorted as
\(a\le b\le c\) obey

\[
      a=0,\qquad a=b,\qquad b=c,\qquad\text{or}\qquad a+b=c .
\]

**Theorem, computer-assisted.** Among all subsets of \(\Sigma\)
on at most 33 real rays, there are exactly four congruence
classes of ray-critical Kochen–Specker families. Their counts
in the fixed coordinate frame and their full geometric data are

| Family | Rays | Bases | Perpendicular pairs | Signed coordinate images |
|:---|---:|---:|---:|---:|
| [Conway–Kochen](../../experiments/local-minimality/ck31.txt) | 31 | 17 | 71 | 6 |
| A | 33 | 17 | 78 | 24 |
| B | 33 | 20 | 76 | 3 |
| [Peres](../../experiments/local-minimality/peres33.txt) | 33 | 16 | 72 | 1 |

Every uncolourable family in this range either contains the
31-ray set in one of those six positions or equals one of
the 28 sets of order 33 above. No coordinate-field restriction
is assumed inside the planes.

A and B contain Y. Their other twenty positions are the integer
lists A and B in [yu_classify.py](yu_classify.py). A is the
17-basis example used for the [frame figures](../../writeup/figures/rules.py).
B is the Schütte configuration, containing all twelve completions
of perpendicular pairs of Y as well as the eight signed
permutations of (0,1,2) having the zero in the first or third
coordinate. See also the [literature notes on the 25-ray part](../../writeup/literature.md).
The classifications here use the explicit coordinates.

## 1. Reductions

Write \(P=X\cap Y\), call the positions outside Y the outsiders,
and take all geometric constraints. Use [049v](049v-thirteen-planes.md)
and [049w](049w-thirty-two-in-the-planes.md) for smaller sets.
In particular we can remove any outsider lying in no basis.
For a family of order 33 including a redundant outsider the
smaller result gives the first row of the table as a subset.

Use [049t](049t-invariant-quadrants.md) first. As in 049v,
include all actual outside bases in a known set K of outsiders,
and consider the remaining whole pairs. The budget allows at
most

\[
       m=\left\lfloor\frac{33-|P|-|K|}{2}\right\rfloor
\]

such pairs. By the table of 049t this is at most twelve after
the quadrant test. Equality at the start requires eight or
nine poles and no outside basis. If there are actually twelve
pairs, [049x](049x-twelve-pairs-force-peres.md) leaves just
Peres. Therefore continue with the bound capped at eleven.

## 2. At most eleven whole pairs

Use the projection search and proof of 049v with the following
changes.

1. Include the case \(P=Y\), as in 049w. Stop whenever the known
   positions contain a signed coordinate image of Conway–Kochen.
2. With the new budget the full pole set can have ten whole
   pairs. For this case use a cover of P by at most four
   extendible choices, requiring the active poles of each
   to avoid all 103 masks of [049u](049u-seven-matched-pairs.md).
   This leaves at most \(10-\lceil10/4\rceil=7\) active pairs
   for one of the choices, enough by 049u. With eleven pairs
   use a cover of size at most three with the same restriction.
   In all other cases use the original bounds of 049v.
3. If no admissible colouring of the known set exists, require
   that the budget be exhausted. Record all its positions and
   check colourability without the restriction to selecting a
   body diagonal. The recorded sets are all uncolourable.

The last step is sound even though a counterexample need not
have all its rays generated at the start. At each preceding
step, any uncolourable completion compatible with the choice of
outside bases is preserved by at least one failure option.
A terminal set exhausting the budget is necessarily the entire
completion. The resulting integer sets are checked directly
for uncolourability and for colourability after every single
ray deletion. Peres is critical by 049w because it lacks the
four bodies, and its uncolourability is verified in 049x.

## 3. Verification

In this directory run with assertions enabled

```sh
work=$(mktemp -d)
python3 -B yu_seven.py > "$work/seven"
python3 -B yu_classify.py "$work/seven"
```

The [driver](yu_classify.py) runs the twelve-pair check of
049x, builds and runs the order-33 C++ search, and verifies all
terminal records. Use `--source` to inspect the generated C++.
Its inputs are the same three streams as in 049v.

| Poles | Representatives | Initial sets | Nodes | After checking CK and outside bases |
|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 | 0 |
| 1 | 3 | 0 | 0 | 0 |
| 2 | 9 | 0 | 0 | 0 |
| 3 | 25 | 0 | 0 | 0 |
| 4 | 51 | 235 | 8,551 | 8,551 |
| 5 | 81 | 1,603 | 41,749 | 41,749 |
| 6 | 106 | 13,448 | 142,319 | 142,319 |
| 7 | 106 | 43,990 | 496,662 | 496,662 |
| 8 | 81 | 88,971 | 970,971 | 970,914 |
| 9 | 51 | 117,953 | 1,792,907 | 1,791,772 |
| 10 | 25 | 74,970 | 2,573,453 | 2,571,435 |
| 11 | 9 | 29,718 | 1,551,804 | 1,550,972 |
| 12 | 3 | 9,906 | 1,249,314 | 1,248,974 |
| 13 | 1 | 2,510 | 1,918,634 | 1,917,023 |
| Total | 552 | 383,304 | 10,746,364 | 10,740,371 |

The C++ pass took about eight CPU minutes. The search stops
at a known Conway–Kochen subset 1,495 times and reports
1,078 terminal records with no colouring.
They give 27 distinct position sets, all with thirteen poles
and twenty rational outsiders. Removing repeated records leaves
exactly the 24 signed images of A and the three of B. Together
with the separately verified Peres and Conway–Kochen cases this
proves the theorem.
