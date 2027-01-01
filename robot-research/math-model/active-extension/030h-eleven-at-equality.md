# At nineteen active rays, twelve bases must miss the pole through order thirty

**Theorem, computer-assisted.** Fix any direction X and a finite
uncolourable set of at most thirty distinct real rays in dimension
three. Count all geometric bases. If at most eleven bases miss X,
at least **twenty rays** are outside both X and its perpendicular
plane. For a member X this gives

    d(X) ≤ N−21,       N ≥ 21+2r(X),

where d counts all perpendicular neighbours and r counts bases
at X. In particular **five bases at one ray would require at
least seventeen bases in all** through order thirty. There is no
minimality assumption.

## 1. What happens without the order bound

Call the rays outside X and X⊥ active. At exactly nineteen active
rays, keep all t active triples and choose a minimal set of k
orthogonal active pairs spanning X such that no independent
selection meets all these requirements. Then at any order

    4 ≤ k ≤ 7,       t+k ≥ 11,       t+k = 11 implies k = 6.    (1)

Here minimality concerns just the pairs. It suffices to start
with the pairs from bases in the family, since meeting the
requirements would let us select X and set all horizontals
(the rays perpendicular to X) to zero. One may also start with
all spanning pairs. If X was absent, first adjoin it. This
changes neither the active rays nor the bases missing X.

For the theorem, at least nineteen rays are active by
[030e](030e-nineteen-companions.md). At equality take the pairs
from the actual bases. We have t ≥ 6 by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
applied **before** any adjunction. If at most eleven bases
miss X, (1) would require t = 5, a contradiction. Each basis
at a member X uses two separate perpendicular neighbours.

## 2. Checking (1)

By [030g](030g-ten-at-equality.md) at least eleven requirements
are needed. With no pairs the active set itself is colourable.
With one pair include its horizontal normal and give this normal
zero by [057zzg](../large-stars/057zzg-always-assign-zero-on-23.md).
In both cases we have the required selection. There are at most
nine pairs by the matching property.

Apply [030f](030f-all-nineteen-are-essential.md), so deleting
any active vertex makes the problem soluble. Minimise further
the extra perpendicularities preserving failure. Use the cover
search of [091g §§2–4](../cubic-zero/091g-ten-contexts-through-eighteen.md).
Keep all active triangles throughout. A pair is compulsory,
as is a triple with a vertex in no other requirement. No blocker
estimate specific to nine requirements is used. The two bounds
on neighbour costs in 091g §2 use the actual number t+k.

At exactly eleven, use the eleven-context version of the active
support filter. Its mask tables have 2048 entries. For twelve
or more, continue growing bare diagrams even after all vertices
are covered. Submit every covered diagram with at least twelve
requirements, using ordinary squared-cosine intervals at depth
six in place of the support filter. Both runs apply path signs
and then the same depth-34 filter. There is room for 19 active
rays, nine formal normals and X. Keep all 171 bits of the active
adjacency comparison. The first run for k ≤ 5 used 28 places,
which already suffice there.

Apply the extension test of [030g §3](030g-ten-at-equality.md)
directly to the grouped survivors, allowing all further pairs,
including on vertices in none of the original pairs. Every
extension search closes by its ordinary simultaneous conflict
test. Thus no placement can both supply the diagram at X one
and prevent a colouring at X zero.

| t+k | k | Bare diagrams | Cover nodes | Passing deletions | Surviving | Grouped | Extension nodes |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 2 | 117,745 | 7,933,074 | 338,602 | 0 | 0 | 0 |
| 11 | 3 | 199,659 | 269,965,077 | 15,752,555 | 31 | 31 | 116 |
| 11 | 4 | 104,613 | 2,460,802,899 | 131,682,640 | 99 | 99 | 643 |
| 11 | 5 | 24,034 | 6,586,609,030 | 262,438,153 | 322 | 320 | 6,829 |
| 11 | 7 | 462 | 1,530,667,450 | 19,881,849 | 10 | 10 | 191 |
| 11 | 8 | 52 | 137,335,832 | 586,863 | 0 | 0 | 0 |
| 11 | 9 | 4 | 3,143,991 | 546 | 0 | 0 | 0 |
| ≥12 | 2 | 178,561 | 1,418,197 | 114,824 | 0 | 0 | 0 |
| ≥12 | 3 | 1,423,447 | 66,258,656 | 5,509,223 | 15 | 15 | 20 |
| ≥12 | 8 | 1,026,875 | 301,520,266 | 962,992 | 32 | 32 | 382 |
| ≥12 | 9 | 63,992 | 6,665,763 | 1,182 | 0 | 0 | 0 |

## 3. Replay

Use [above_ten.py](above_ten.py), Python 3 with assertions
enabled, and a C++20 compiler. The first argument 12 includes
all larger totals. Each pair count may be run separately.

~~~bash
export TMPDIR="$HOME/tmp"
python3 -B above_ten.py 11 2 3 4 5 7 8 9
python3 -B above_ten.py 12 2 3 8 9
~~~

The option `--logs` takes one complete classifier log per pair
count in the given order and repeats the grouping and extension
tests. The case of six pairs at eleven requirements and the
cases of four through seven pairs at higher totals are outside
the claim checked here.
