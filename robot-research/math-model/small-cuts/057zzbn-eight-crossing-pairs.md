# Eight crossing pairs when neither part exceeds fifteen rays

**Theorem, partly computer-assisted.** Split a real KS family
in dimension three into two disjoint parts of at most fifteen
rays each. There are **at least eight crossing perpendicular
pairs**, counting pairs in bases too. This applies to every
14–15 split at order 29 and every 15–15 split at order 30.

**At a split with one part of size sixteen**, through order
31 there is also a restriction. Seven crossing pairs can
occur only when every crossing basis has its singleton on
the smaller side. The singleton rays must be distinct.

This sharpens [084d](../spherical-mixtures/084d-seven-across-every-balanced-cut.md)
in this size range. The proof uses the **ray separator** bound
of [057zzbj](057zzbj-five-shared-rays.md), then handles
a matching of three crossing edges explicitly.

## 1. Copying a vertex cover

Take a ray-critical KS subfamily if necessary. Use all geometric
bases and perpendicular pairs. If there are at most seven
crossing pairs, 084d leaves only the following cases. Each
crossing basis has a singleton member on one side and two
mates on the other. Call the singleton its centre. It accounts
for two crossing pairs. All other crossing pairs are extras.

| Crossing bases | Crossing extras |
|---:|---:|
| 3 | 1 |
| 2 | 3 |

Take all the centres and one endpoint of each extra. Copy
these rays onto the other side. Agreement on the copies
suffices to glue two colourings because each crossing pair
and each crossing basis is now imposed on a side.

For parts of size at most fifteen, up to three copies fit
on each side. In the first row at most four rays suffice.
Choose the endpoint of the extra so at most three copies
are added to either side. This is impossible by 057zzbj.

In the second row there must be two distinct centres. With
just one, use the same argument with three extra endpoints,
distributed between the sides. Similarly none of the extras
can touch a centre, nor can two extras share an endpoint.
Otherwise use the two centres, any common endpoint needed,
and at most two further choices so there are at most four in
total. The last free choice can prevent four on the same side.
Thus the extras form a matching disjoint from the centres.

If one part has sixteen rays, we may take three rays in
this part and two in the smaller part. Thus in the first
row only three distinct centres in the smaller part escape
the argument. In the second row, two distinct centres in
the smaller part will be left open. In every other case
the matching reduction still works. For one centre take
three extra endpoints distributed within the limits.
With two centres at most one is in the smaller part. If
there is one more prescribed endpoint, it fits either way,
leaving at least one free choice to finish the cover.

If we passed to a critical subfamily, every original crossing
edge has survived by the lower bound seven. Hence the crossing
bases are unchanged too.

For all cases of the matching reduction,
**dropping any one of the three extras restores
colourability**. Copy the two centres and endpoints of the
other two extras, taking one from each side.
The omitted extra still runs between the exclusive parts
and 057zzbj applies.

## 2. Two centre bits and three matching bits

Copy each centre to the side of its two mates. On a side
impose all original internal constraints and the crossing
bases whose centres were copied to this side, including their
pair constraints. A copy has exactly two neighbours in this
list. If the two centres are perpendicular, their edge need
only be imposed where it is internal to the original part or
required by the copied basis. This convention covers even
the case that one centre is a mate of the other.

Each side now has five marks, the two centres and its three
matching endpoints. Call words compatible if they agree
on the two centre bits and never select both ends of a
matching edge. For each computed side type T let D contain
every opposite word incompatible with **all** of T. Thus
D contains the opposite type.

Use the following necessary conditions on a side.

* In D each mark must be selectable, and each two must admit
  joint zeros, by 051e and 051c. Also an odd number of words
  of D must sum to 11111 over the binary field by
  [057zzbg](../even-bases/057zzbg-odd-cover.md).
  The side prescriptions still hold when an edge is omitted.
* For each matching edge some word of T agrees with some
  word of D on both centres, with exactly that edge selected
  at both ends. This follows by dropping the edge as in §1.
* Delete any ray other than the two centres. Some resulting
  word must be compatible with some word of D, by ray
  criticality. For a deleted matching endpoint use bit zero.

## 3. Generating sides

Let c be the number of copies added to this side. The enlarged
order is at most seventeen. Indeed the only case adding two
copies to sixteen rays was left open, so the maximum enlarged
sizes for c = 0,1,2 are 16,17,17 respectively. Every noncentre lies in a basis on
this side since all its incident bases have been included.
Every noncentre has degree at least three here except that
the matching endpoints can have degree two. Each centre
that is an original has degree at least one, since just two
of its global edges, those specific to its own crossing
basis, are represented only on the other side.

Remove the u uncovered centres, necessarily originals. Use
the covered graph generator of 057zzbj through order seventeen.
With u = 0 choose five marks including all degree-two rays.
Choose centres among the marks, requiring degree two for
each copy and no edge between two copies.

With u positive choose the remaining 5−u marks in the covered
graph. They must meet every colouring. Otherwise extending
by zeros on the removed centres gives 00000, compatible with
an opposite word giving both centres zero. For each removed
centre try all neighbourhoods at pairwise distance at least
three in the covered graph. Every degree-two ray outside the
marks must gain a neighbour. A removed centre cannot be a
neighbour of a copy, since both neighbours of a copy are
part of its basis. When two centres are removed, try both
possibilities for the edge between them. The two sets of
old neighbours intersect in at most one ray. If the edge
is present the sets are disjoint with no edge between them,
by absence of a basis through either removed ray and absence
of squares.

Use the colouring recursion, deletion test and path signs
of 057zzbj. The [checker](seven_crossings.cpp) gives these
record counts, with every other case empty.

| Uncovered u | Copies c | Records |
|---:|---:|---:|
| 0 | 0 | 188,336 |
| 0 | 1 | 522,271 |
| 0 | 2 | 2,323 |
| 1 | 0 | 91 |
| 1 | 1 | 51 |

## 4. Joining and reproduction

Match a side with c copies with one having 2−c copies.
For two copies on one side try both identifications of the
centres. With one on each, match each copy to the opposite
original, taking the smaller side first and retaining ties
in both orders. Require a total of at most 31 rays after
identifying the centres. Try all six matching permutations.

The second column counts pairs with no compatible word.
The third rejects a triangle through a supposed extra and
the fourth a square among the remaining unions.

| Copies | Pairs | Triangle | Square |
|:---:|---:|---:|---:|
| 0 + 2 | 514,432 | 495,451 | 18,981 |
| 1 + 1 | 18,694,677 | 16,717,890 | 1,976,787 |

Thus no assembly is possible. Run here with assertions enabled.

```sh
set -eo pipefail
c++ -std=c++20 -O3 -march=native -DKS_ENUM18 ../connectivity/low_degree_mates.cpp -o /tmp/cogen
c++ -std=c++20 -O3 -march=native seven_crossings.cpp -o /tmp/seven
/tmp/cogen --list 17 | /tmp/seven
```
