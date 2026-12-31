# A single forced equality on eighteen rays

Use the full geometric pairs and bases on distinct real rays in
dimension three. A forced pair means two distinct rays having equal
bits in every KS colouring.

**Theorem, partly computer-assisted.** On at most eighteen rays
there are zero, one or two forced pairs.

* With two, they have the form x = y and a = b in bit values,
  with two bases (z,x,a) and (z,y,b).
* With one, the family is the unique eighteen-ray configuration
  S below. It lies inside CK31 and has integer representatives
  of maximum entry two.
* Every exact-one triple is a geometric basis or a basis with
  one ray replaced by its forced equal. A perpendicular pair
  in such a triple always has its common perpendicular present,
  except in S.

This also extends the affine theorem of
[057zzbp](057zzbp-affine-colourings.md) through order eighteen.
**Every affine identity** of the colourings with coefficients
in any abelian group follows from the basis equations together
with one forced equality when present. Over every field the
affine dimension is n−t in the absence of a forced equality
and n−t−1 otherwise, for n rays and t bases. Every integer
solution of these equations is an integer affine combination
of colourings.

**Corollary.** Forcing equality with a degree-two terminal takes
exactly **nineteen** rays. At that order there is a unique
configuration and distinguished pair up to isometry. It is
obtained by adjoining the missing common perpendicular to S.
The result holds even for an arbitrary sublist of constraints
if one terminal is subject only to a single basis and its pairs.

## 1. The exceptional configuration

Use rays 0 through 17 for S. Ray 18 gives the extension.

    0  (1, 1, 0)       1  (1,−1, 0)       2  (0, 0, 1)
    3  (1,−1, 1)       4  (1,−1,−2)       5  (1, 1, 1)
    6  (1, 1,−2)       7  (2,−1, 0)       8  (1, 2, 0)
    9  (1, 0,−1)      10  (1, 2, 1)      11  (0, 1, 0)
   12  (1, 0, 1)      13  (2, 0, 1)      14  (1, 0,−2)
   15  (1, 1,−1)      16  (0, 1, 1)      17  (2,−1, 1)
   18  (2, 1,−1)

In S require the eight bases

    0 1 2      0 3 4      1 5 6      2 7 8
    3 9 10     9 11 12    11 13 14   15 16 17

and the ten additional pairs

    5–9     7–10    2–11    4–13    6–13
    1–15    12–15   3–16    8–17    14–17.

Here is a hand proof that 3 and 17 agree.

* Select 3 and omit 17. Then 16 is zero and 15 is one, so
  1 and 12 are zero. Since 0 is zero, 2 is one and 11 is zero.
  This empties the basis (9,11,12).
* Select 17 and omit 3. Now 8 and 14 are zero. Choose 9 or 10.
  With 9 selected, 5 and 11 are zero, so 13 is one. Then 4
  and 6 are zero, giving both 0 and 1 the value one. With 10
  selected, 7 is zero, so 2 is one. Then 0 and 11 are zero,
  forcing both 4 and 13 to one.

The [checker](affine_eighteen.py) verifies the coordinates
and their inclusion in [CK31](../../experiments/local-minimality/ck31.txt).
There are 22 colourings. The only forced pair is 3,17. In
particular (3,15,16) is an exact-one triple and the normal
to 3,16 is absent. Adding ray 18 as that normal imposes just
the new basis (3,16,18) and its pairs. It forces 15 = 18.
Both equal pairs have squared cosine 8/9.

## 2. Why S is rigid

Start with the first three rays as ordered coordinate axes.
In the following equations a ray number denotes a homogeneous
representative, with rescaling allowed. Use the same coordinates
as [054e §2](054e-equality-on-seventeen.md).

    3 = (0,1,a)     4 = (0,−a,1)
    5 = (1,0,b)     6 = (−b,0,1)
    7 = (1,c,0)     8 = (−c,1,0)
    9 = (b,a,−1)    10 = (−1−a²,ab,−b)

Here a,b,c are nonzero and 7 perpendicular to 10 says

    abc = 1+a².

Taking common perpendiculars gives

    11 = (−a,b,0)    12 = (b,a,a²+b²)    13 = (−b,−a,−a²).

Thus 6 perpendicular to 13 gives b² = a². Put r = a²+b².
Now

    15 = (r,0,−b)      16 = (−b,ar,−r)
    17 = (abr,b²+r²,ar²).

The edge 8–17 gives −abc r + b² + r² = 0, hence
2a⁴−a² = 0. So a² = b² = 1/2. By reversing axes we
may make a and b positive, giving c = 3. This determines
all the rays including 14, the normal to 11,13. Existence
was verified in §1.

## 3. The affine and triple checks

For uncovered rays use [051e](../connectivity/051e-integer-forced-zero.md)
as in 057zzbp. Each can be selected and then independently
turned off, so it participates in no forced pair or exact-one
triple. Every colouring on the covered rays extends by zero.

If v has degree two and belongs to a basis v,i,j, remove it.
Every colouring extends uniquely by x_v = 1−x_i−x_j.
Thus the affine assertions follow from order seventeen, and
there is no new forced equality by 057zzbp §3. Without any
forced pair the exact-one assertion follows directly, since
all squared projections satisfy every affine identity.

With a forced pair after removing v, the remaining seventeen
rays must all be covered by [054e](054e-equality-on-seventeen.md).
There are only seventeen graph records to consider by 057zzbp §2.
For each, append v to every possible pair i,j, meaning an
edge with no common neighbour. These 200 extensions all pass
the triple and two-pair assertions in the checker.

It remains to consider covered graphs at order eighteen
with minimum degree at least three. Use the two unit minors
of 057zzbp §1. A failure to peel all basis rows may now be
discarded directly. In the unpeeled sublist each used ray
occurs at least twice. A ray of multiplicity r gives 2r
mates, and each has a further basis giving two more rays.
These 4r rays are distinct and outside the previous ones by
absence of squares. Hence 1+6r ≤ 18 and all multiplicities
are two, excluded by
[057zzam](../even-bases/057zzam-minimum-even-bases.md).

The degree restriction allows a shorter
[generator](dense_eighteen.cpp). Generate all bare triangle
lists in the same way as
[051g](../connectivity/051g-low-degree-mates.md). Once the
triangles cover all vertices, add edges at distance at least
four. While a degree-two vertex remains, pick one with the
fewest such choices and branch only on edges at this vertex.
Every completion must use at least one such edge and distances
can only decrease. Once minimum degree three is reached,
output the graph and try all further eligible edges.
Use the same graph keys as 051g to avoid repetition.

The 650 covered bare lists give 6,050,114 graphs of minimum
degree three. The [minor test](affine_selection.cpp) discards
eight nonpeeling graphs as above. Of the rest, 137,149 fail
to reach total minor order eighteen. As in 057zzbp, 897 pass
path signs and 201 also pass the squared-cosine interval
test at depth five. The residual checker obtains

| Bases | Excluded by 054e | Excluded in §4 | One forced pair | Two forced pairs |
|---:|---:|---:|---:|---:|
| 7 | 0 | 0 | 0 | 153 |
| 8 | 0 | 5 | 1 | 25 |
| 9 | 2 | 0 | 0 | 3 |
| 10 | 10 | 0 | 0 | 0 |
| 11 | 2 | 0 | 0 | 0 |

For each unexcluded graph the differences of colourings have
a unit minor of order n−t−1. Adjoining either available
equality to the basis rows gives a unit minor of order t+1.
The checker verifies the placement of the equal pairs in
bases, the exact-one assertion and the special role of S.
Existence is needed only for the example in §1. The table
does not assert realisability of all 181 two-pair records.

## 4. Three short geometric exclusions

Besides the two exclusions of 054e we use the following
subgraphs. The labels here are local to each calculation.
The [checker](affine_eighteen.py) tests for injections
preserving the listed edges.

**A and B.** Require bases (0,1,2), (0,3,4), (0,5,6),
(1,7,8) and (15,16,17). Take the first three rays as
coordinate axes, and put

    3 = (0,1,a)     4 = (0,−a,1)
    5 = (0,1,b)     6 = (0,−b,1)
    7 = (1,0,c)     8 = (−c,0,1).

The parameters a,b,c are nonzero.

In A require basis (3,9,10) and pairs 8–9, 7–11, 5–11,
10–11, 2–15, 9–15, 4–16, 7–16, 6–17. Then

    9 = (1,−ac,c)     10 = (c(1+a²),a,−1)     11 = (−c,−b,1)
   15 = (ac,1,0)      16 = (−ac,1,a)          17 = (1,−ac,2c).

Hence a²c² = 1 from 15–16 and ab = −2 from 6–17.
But 10–11 gives 0 = −c²(1+a²)−ab−1 = −c².

In B require bases (7,9,10), (8,11,12) and pairs 3–10,
4–11, 5–12, 2–15, 9–15, 3–16, 8–16, 6–17.
Put q = 1+c². Then

    9 = (ac,−q,−a)    10 = (c,a,−1)
   11 = (a,c,ac)      12 = (−b,c,−bc)
   15 = (q,ac,0)      16 = (1,−ac,c)      17 = (ac²,−cq,−ac(q+1)).

Now 15–16 gives a²c² = q. Hence a² > 1, whereas
11–12 gives ab = c²/q < 1. This contradicts 6–17
which gives b/a = (q+1)/q > 1.

**C.** Start exactly as in §2 through ray 10, including
abc = 1+a². Use bases (5,11,12), (13,14,15) and pairs
4–11, 8–12, 3–13, 6–13, 2–14, 12–15. Then

   11 = (−ab,1,a)     12 = (−b,−a(1+b²),1)
   13 = (1,−ab,b)     14 = (ab,1,0)     15 = (−b,ab²,1+a²b²).

By 8–12 we have bc = a(1+b²), giving a²b² = 1.
But 12–15 gives 0 = 1+b²−a²b⁴ = 1.

## 5. The degree-two terminal

Let v,w be forced equal, on at most nineteen rays, where the
only constraint at v is the basis v,i,j and its pairs. All
rays are selectable by 051e, so w differs from i and j.
On removing v impose all geometric constraints on the
remainder. Every colouring extends to the original list
by assigning v the bit 1−x_i−x_j. Thus w,i,j form an
exact-one triple, with the normal to i,j absent.

This forces S. Its three nongeometric exact-one triples
are (0,4,17), (9,10,17) and (3,15,16), by substitution for
3 or 17 in a basis. The only pair in those triples which is
perpendicular and lacks a common normal is 3,16.
Thus w must be 15 and v must be 18 of §1, proving uniqueness.

## 6. Reproduction

Run here with assertions enabled. Use the same covered
graphs through seventeen as in 057zzbp, then the restricted
stream at eighteen.

```sh
set -eo pipefail
c++ -std=c++20 -O3 -march=native ../connectivity/low_degree_mates.cpp -o /tmp/cogen
c++ -std=c++20 -O3 -march=native dense_eighteen.cpp -o /tmp/dense18
c++ -std=c++20 -O3 -march=native affine_selection.cpp -o /tmp/aff
{
    /tmp/cogen --list 17
    /tmp/dense18
} | /tmp/aff 18 | python3 -B affine_eighteen.py
```
