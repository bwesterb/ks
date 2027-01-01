# At equality the active contradiction needs eleven requirements

Take an uncolourable family of distinct real rays in dimension
three with all perpendicularities and all geometric bases.
Fix any direction X, present or absent. Call rays outside
X and X⊥ active. Require an independent selection on them
meeting all active orthogonal triples and a specified subset
of the orthogonal pairs spanning X.

**Theorem, computer-assisted.** If there are just nineteen
active rays, then **every such problem with at most ten
requirements is soluble**. Consequently at least eleven
geometric bases miss X. In particular with at most ten
bases missing a member X of an N-ray KS family,

    d(X) ≤ N−21,       N ≥ 21+2r(X),

where d counts all perpendicular neighbours and r counts bases
at X. These bounds hold at **any order**, removing the
restriction on neighbours in the ten bases in
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md).

The new assertion also applies when the full family has many
more bases. For example, with nineteen active rays and six
active triangles, **any four** pair requirements can be met
alongside all six triangles. Thus the cubic obstructions in
[091u](../cubic-zero/091u-two-cubic-obstructions.md) cannot appear
as the contradiction at this pole. The KS hypothesis matters.

## 1. Reduce to ten contexts

Adjoin X if absent. This preserves the active rays and the
bases missing X. There are at least nineteen active rays by
[030e](030e-nineteen-companions.md). Suppose there are exactly
nineteen and a specified problem fails. All nineteen are needed
by [030f](030f-all-nineteen-are-essential.md), even if we allow
all pairs spanning X. Keep all active triangles. Minimize
first the pair requirements and then the extra active
perpendicularities subject to failure. Deleting any one active
vertex still makes the resulting problem soluble.

By [091w](../cubic-zero/091w-twenty-active-at-nine-bases.md)
we need ten requirements. By
[091i](../cubic-zero/091i-three-pairs-on-nineteen.md)
at least four must be pairs, and by
[056ai](../base-types/056ai-ten-binary-pairs.md)
there are at least two full triples. The pairs are a matching
since the plane through X and one endpoint fixes its mate.
Thus the pair count k is 4 through 8. Two different pairs
can have the same normal.

## 2. Enumerate the active diagrams

For four required pairs take the nine surviving diagrams
of 091m §3. Though that calculation also included nine
requirements, these nine survivors all have ten. For the
other counts apply
[091g §§2–4](../cubic-zero/091g-ten-contexts-through-eighteen.md)
at nineteen active vertices and ten contexts. The array and
grouping changes are as in 091w §1, with room for nineteen
active rays, eight formal normals and the pole. Each full
active adjacency matrix fits in 171 bits. The program checks
minimality under vertex deletion and pair omission before
the final geometry filters.

| k | Bare diagrams | Nodes | Minimal covers | Passing deletion tests | First survivors | Grouped | Depth 64 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 861 | 6,149,735,625 | 239,110,056 | 213,692,226 | 197 | 189 | 11 |
| 6 | 168 | 3,476,504,632 | 90,277,057 | 81,379,310 | 19 | 18 | 3 |
| 7 | 33 | 653,981,283 | 8,634,912 | 8,143,271 | 0 | 0 | 0 |
| 8 | 6 | 34,556,732 | 205,566 | 203,867 | 0 | 0 | 0 |

## 3. Give X zero

For every surviving diagram use the extension search of
[057zzd](../large-stars/057zzd-nineteen-active-rays.md)
on **all nineteen vertices**, with no restrictions supplied
from smaller diagrams. Even at four required pairs, permit
additional pairs on the unmatched vertices. This is necessary
because the ten requirements need not exhaust the bases missing
X in the full problem.

Here is the test. Choose an independent set S for the retained
active perpendicularities that hits all active triangles.
For a fixed placement, temporarily add every horizontal ray
needed as a normal of an orthogonal active pair spanning X.
An active choice forces its horizontal neighbour to zero if
present. An active pair spanning X missed by S forces its
normal to one. Horizontal perpendicularities form a matching.
Thus the possible reasons for failure are

* two members of S perpendicular,
* a member of S perpendicular to a forced one,
* perpendicular forced ones, or
* perpendicular forced zeros.

The second case includes a normal forced both ways. In the
absence of all four conflicts, complete each horizontal pair
complementarily and set other free horizontal rays to zero.
Every geometric basis uses X, consists of active rays, or
contains one horizontal ray and one of the tested pairs.
Dropping any temporary additions gives a colouring.

The search assumes failure for every S and branches on
simultaneous conflicts. A new pair spanning X must use two
unmatched active rays outside a common active triple. Retain
all known active triangles and forbid new ones. Test the
associated incidences, including formal horizontal normals,
by squared-cosine intervals. As in 057zzd a common perpendicular
which is active cannot coincide with a horizontal normal.
No branch survives for any of the 9 + 11 + 3 diagrams.

Finally, if at most ten geometric bases miss X, take exactly
the active triples and pairs supplied by them. Two horizontals
cannot be in such a basis. A solution extends with X selected
and the horizontals zero, impossible. Thus at least twenty
rays are active, giving the two stated bounds.

## 4. Replay

Use Python 3 with assertions enabled and a C++20 compiler.
Run [ten_at_equality.py](ten_at_equality.py) here.

~~~bash
TMPDIR="$HOME/tmp" python3 -B ten_at_equality.py
~~~

The option `--logs` takes the five complete classifier outputs
in increasing k order, starting with the 091m log for k = 4.
The larger runs used the same generated C++ sources as
`nine_nineteen.build(work,10)`. The verification from the
logs includes grouping, the deeper intervals and the
horizontal extension test.
