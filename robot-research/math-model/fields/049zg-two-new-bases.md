# Two more bases in the common-perpendicular closure

Let X be a family of at most 31 distinct real rays in dimension
three, containing the thirteen Yu–Oh rays Y. Let C be the twelve
terminal completions from [049zd](049zd-fourteen-rays.md).
Put \(P=X\cap(Y\cup C)\), and suppose at most fourteen members
of X lie outside P. This includes the case of at least four
terminal completions.

Starting with P, repeatedly adjoin any member of X which is the
common perpendicular to two rays already obtained. Call the
result Q. Every member of Q has rational coordinates relative
to Y, since the steps are cross products.

**Theorem, computer-assisted.** If X is uncolourable, Q has
**at least two bases** not already in P. In particular at least
three new rays have been generated.

The conclusion applies to each of the 17-ray graphs of
[073](../three-colours/073-seventeen-to-need-four.md).
No hypothesis about how many other rays of X touch the
original graph is needed.

## 1. The one-basis case

By [049ze](049ze-closing-at-four-terminals.md) there is at least
one new basis. Suppose there is only one, called B. It has
either two or three members outside P. Call these the active
rays, their number a, and the remaining rays of
\(Q\setminus P\) the additional rays. Write \(Z=Y\cup C\).

Each active ray has a set of supports, its neighbours in P.
Enumerate these sets up to signed coordinate permutations and
permutation of the active rays. Retain the C positions required
by the supports. When a position of an active ray is fixed,
exclude from the palette of C positions every one perpendicular
to it but absent from its prescribed support set.

There are only 72 possibilities for a ray outside Z with
at least two supports. Call their set D. It is the set of
all cross products of distinct members of Z, as rays,
with Z removed.

## 2. A mixed basis

Suppose \(B=(p,d,e)\) with p in P. If d has at least two
supports, use \(d\in D\) and \(e=d\times p\).
Try each such p and d, excluding e in Z. There are eight
possibilities up to signed permutations and exchange of d
and e. To enumerate the supports, include p, the neighbours
in Y and any subset of the other possible C neighbours.
Require that at least one of d and e has a support besides p.

The following table gives representatives. A string of three
coordinates with commas represents the indicated ray.

| p | d | e | Support cases |
|:---|:---|:---|---:|
| (0,0,1) | (1,−2,0) | (2,1,0) | 4 |
| (0,1,−1) | (2,−3,−3) | (3,1,1) | 2 |
| (1,−2,−1) | (0,1,−2) | (5,2,1) | 2 |
| (1,−2,−1) | (1,−1,3) | (7,4,−1) | 2 |
| (1,−2,−1) | (1,2,−3) | (4,1,2) | 1 |
| (1,−2,−1) | (1,3,−5) | (13,4,5) | 1 |
| (1,−2,−1) | (3,−1,5) | (11,8,−5) | 1 |
| (1,−1,−1) | (1,−4,5) | (3,2,1) | 1 |

The first row omits the case of all four possible C neighbours.
Together with Y and d,e these give precisely the nineteen rays
of [049q](049q-nineteen-fixed-vertices.md) after negating the
second coordinate. By that theorem X must be Conway–Kochen with
the specified positions. In those coordinates X has eight C
positions and the ten rays in the five remaining bases through
the axes. Every one of these ten has a neighbour among the eight
C positions as well as an axis neighbour. Thus Q has five new
bases in that case.

It remains possible that neither d nor e has a second support.
Here p has four possible types, axis, plane diagonal, body
diagonal or member of C. Allow unknown positions for d and e
with exactly their prescribed contacts to P. This case requires
at least one additional ray. Otherwise neither of d and e could
be the first position added to P in forming Q.

## 3. A basis outside P

Suppose \(B=(d,e,f)\) with all three outside P. Their support
sets are pairwise disjoint and their union is independent.
Indeed any two supports of the same slot cannot be perpendicular,
since this would give another new basis. Two different slots
cannot have a common support, since their common perpendicular
is the third slot. Perpendicular supports at two different slots
would form a four-cycle.

Use the following three possibilities.

* One slot d has at least two supports and a second has some
  support p. Then \(d\in D\), \(e=d\times p\), \(f=d\times e\).
  The condition \(p\not\perp d\) follows since otherwise p
  would equal f. Try every d,p and exclude slots in Z.
  For each resulting triangle choose which of the C neighbours
  are present, as in §2. There are 67 support patterns.
* A slot d has at least two supports, and the other slots have
  none. Use d in D and enumerate its possible supports, leaving
  the other two positions unknown.
* No slot has two supports. Try any independent subset of Z
  of size at most three as the distinct singleton supports,
  with the remaining slots unsupported. If all three slots have
  supports, use the 506-entry list from 049zd §3.

There are 126 support patterns in total, after taking one
per orbit. In the first two possibilities the C exclusions
are determined by the support pattern. Indeed two supports
determine their slot, and a further support at a second slot
fixes the whole triangle. This allows removal of equal support
patterns even before searching the rest of the system.

## 4. Extending the colourings

Take the 24 old choices on Z from 049zd. Include in the palette
the a active rays, which together with P form the new old set.
For each choice and each active ray try selecting that ray,
except that when \(a=2\) and p is selected, neither active ray
is selected. Disallow contacts with the chosen members of P.
This test is exact knowing only the support sets. Every surviving
choice colours the new old set. Different active slots may
give duplicate choices, which are harmless.

Use the search of 049zd with this new old set if there are no
additional rays. Otherwise use the search of 049ze, starting
with all additional rays unselected and trying them singly in
the final class test. This is valid since no basis of Q meets an
additional ray. As there, minimise only the rays outside Q.

Let h be the order of the remaining graph H outside Q. Use
\(h\le14-a\), subtracting one more when there are additional
rays. For every support pattern the checker verifies that each
label can be selected and any two can be avoided together.
By [049zf](049zf-eight-outsiders.md) this would suffice with
\(h\le8\) when there are no additional rays. The computation
includes those orders as well.

The following details specify the changes to the earlier tests.

* Count all C positions required by the support pattern or
  used as labels, the a active slots, the positions of H and
  the additional ray for each class in 049ze §2. This total
  is at most 18. The class test has at most
  \(14-a-h\) additional rays available.
* For each of the fourteen mixed support patterns in §2,
  regenerate the supported triangles with both active slots
  included among the known positions. The prescribed supports
  of these triangles can be chosen from the palette with the
  excluded C positions removed. Require exact single supports
  among Y, the required C positions, d,e and all labels of
  the current triangle or pair of triangles. Keep all slots
  outside \(Z\cup\{d,e\}\). In these patterns with no
  additional rays also use the test on linked pairs of
  triangles with the set U of 049zd §3.
* In the other patterns, apply only the 506-entry test to
  outside triangles whose labels all lie in Z.
* For the class test, the possible support sets of an
  additional ray among the new old set are handled exactly
  as in 049ze §2 when the positions from §2 are known. With
  unknown positions use the same test for supports in P
  and allow also one active slot as a support if it is
  nonperpendicular to every other support. Two active slots
  are impossible since they already lie on B. In every case
  retain only inclusion-minimal sets covering the choices
  compatible with selecting that class.
* The interval graph includes all edges in the new old set
  known from the specified supports, including B itself.
  Positions of Z not required in the branch may be left out.

## 5. Reproduction

Use the graph files and the common label stream of 049zd §5.
Run the [new driver](yu_one_basis.py) and
[checker](yu_one_basis.cpp) with assertions enabled in this
directory.

```sh
g++ -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
    -fno-sanitize-recover=all -I.. yu_one_basis.cpp -o "$work/one"
for kind in mixed triangle
do
  python3 -B yu_one_basis.py "$kind" > "$work/$kind"
  for mode in exact more
  do
    cat "$work/labels" "$work/g11" "$work/g12" |
      "$work/one" "$kind" "$mode" "$work/$kind"
  done
done
```

Here `exact` means that no additional rays are present,
and `more` allows one or more. The graph count is after the
minimum degree test and the initial upper bound on h. The last
three columns count assignment nodes, full assignments and
interval tests respectively. In the last two rows the number
of interval tests depends on the number of ways to partition
the blank roles into classes and to cover the required choices
as in 049ze §2.

| Basis | Mode | Patterns | Graphs | Nodes | Full | Tests |
|:---|:---|---:|---:|---:|---:|---:|
| mixed | exact | 14 | 26,720 | 219,860,054 | 1,119,271 | 1,119,271 |
| triangle | exact | 126 | 3,871 | 54,841,808 | 34,411 | 34,411 |
| mixed | more | 18 | 3,871 | 7,571,950 | 18,437 | 57,226 |
| triangle | more | 126 | 709 | 2,944,594 | 8,324 | 3,900 |

The interval depth is one. No assignment survives.
