# An extra pair of multiplicities three and two

Take 29 or 30 distinct real rays in dimension three, imposing
all perpendicular pairs and all geometric bases. Suppose the
system is ray-critical uncolourable with exactly twelve bases.
Use [056v](056v-two-nonorthogonal-high-stars.md) and its earlier
inputs, so that there is at most one ray of multiplicity three.
All other rays have multiplicity one or two by
[027c](../zero-arcs/027c-nine-required.md) and ray criticality.

**Theorem, computer-assisted.** A perpendicular pair outside the
bases cannot have multiplicities three and two. Thus every extra
neighbour of a threefold ray is private.

## 1. Seven exterior bases

Suppose x,y form such an extra pair, of multiplicities three
and two respectively. Use x,y and their common perpendicular,
which is absent, as coordinate axes. The five bases through
x or y give three perpendicular pairs in the plane H₁ normal
to x and two in H₂ normal to y.

Seven bases remain. Each is an interior triple or a side with
one plane normal and two interiors, as in
[056n](056n-two-threefold-rays.md). Write sᵢ for the number
of sides with normal in Hᵢ and g for the number of interior triples.
Let r be the multiplicity. For the numbers k defined in 056v,

    k(x) = 2+s₁,        k(y) = 3+s₂.

Indeed x has neighbour y and s₁ further occurrences of neighbours
outside its bases. Interchange x,y for the second count. We have

    1 ≤ s₁ ≤ 2,      0 ≤ s₂ ≤ 2,      g = 7−Σsᵢ ≥ 4.

If s₁ vanished, omit all three bases at x, colour the other nine
with y zero by
[057c](../type-costs/057c-one-and-two-terminal-table.md), erase
the six private mates of x and select it. The upper bounds on
s₁,s₂ follow from k(v) ≤ 7−r(v). The frame is unlisted, so
the four octants are all missed by some interior triple, by the
[frame lemma](../../notebook/23-sharper-rules.md).

Let p count the repeated interiors, a count the plane normals
away from the five initial bases and δ = Σsᵢ−a. Then on N rays
the number n of interiors satisfies

    n = 14+g−p ≥ 15,        N = 12+a+n,        p = 33−N−δ.

Use [047f](../interior/047f-fourteen-interiors.md) for n ≥ 15.
Both the side counts and the number of interior coincidences
are small. No ray besides x can belong to three bases.

## 2. A forced one and an active choice

If s₂ = 0, all four mates of y are private. Delete them and y.
On the remaining ten bases **x is forced to one**. Indeed
any colouring with x zero could be extended by selecting y.
Thus all remaining neighbours of x are private by 057c. Also
each has degree at most N−24 by
[037](../prescribed/037-horizontal-choice.md) on the N−5
remaining rays. None loses a neighbour during this deletion,
since their only possible common perpendicular with y is x.

In particular the H₁ side normals in this case are private and
unpaired. Each needs another extra neighbour besides x. Otherwise
omit its basis on the ten, give x zero on the remaining nine
and restore the normal if needed.

Each unpaired normal in H₂ needs a further extra besides y
if the normal is private or has only private mates. Indeed
omit its one or two bases and select x. This meets the three
bases through x and leaves at most eight more to be met, which
is possible by 027c. Thus y is zero. If the normal is private
and its one omitted basis was missed, select the normal. If all
its mates are private, erase those mates and select it even
if it has two bases. Both extensions would work if its only
extra neighbour were y.

There is also a useful stronger condition at twofold rays.
Fix x at one and call its neighbours inactive. Delete the
three bases at x, leaving nine contexts of active choices,
each of size two or three. Every eight can be met by 027c.
If an active twofold ray v has one occurrence in which all
other active choices are private, then **v has an active
extra neighbour**. Indeed omit its other occurrence. If this
is missed, erase the private active choices in the first
occurrence and select v. Its only possible conflicts with the
remaining selection are then along active extra pairs.

## 3. Incidences and projection groups

The [checker](extra_pole.py) uses the words of 056n, requiring
all four interior words. For the at most two sides in each
plane try all assignments of normals to the existing pairs
or to additional normals. As in 056n a word fixes which
member of a pair can occur once we label the two signs.
In H₃ no pair comes from a basis at an axis. Two side normals
of opposite sign there can themselves be perpendicular even
though their common normal is absent. Try both possibilities.

Identify pairs of interior occurrences of equal octant on
different bases. They cannot both be on sides of the same
label. The normals would coincide since the ray is interior,
giving two common rays. The graph on the seven bases joining
repetitions is simple and has no triangles or squares, by the
common perpendicular argument, since each crossing ray
occurs twice. Quotient by changes of coordinate signs and
permutations preserving the word and normal assignments.
Reject additional triangles and squares in the initial graph.

Each coordinate axis i has u = 7−sᵢ untouched bases. At the
absent pole adjoin it and require the resulting geometric bases.
This leaves the untouched bases unchanged. Use
[051l](../connectivity/051l-quadrant-switches.md) as in 056n.
The projection weight at an unpaired normal in this plane is
at most u−4 = 3−sᵢ. In particular this counts each repeated
interior on its sides, through that interior's other occurrence.
Reserve one more unit for each further extra neighbour required
at a private unpaired normal by §2. Such a neighbour is interior
and cannot itself occur on a side of the same label.

If u = 5, at most two rays repeat among the untouched bases.
Each repeated interior there requires its own paired group in
that plane. Indeed it needs a perpendicular neighbour in that
pair, so the pair cannot involve any axis. In particular at the
third pole the number of such repeated interiors is at most one,
and zero unless we paired the two normals in H₃.

## 4. Search

Use [double_pole.cpp](double_pole.cpp) from 056v, changing
the frame initialisation and applying §2. As in that note
search for additional perpendicular pairs from an interior
to another interior or to a plane normal. Include the
following extra rows in the search for pairs.

* Each further neighbour at an unpaired normal and each active
  extra in §2 is required. The latter uses only pairs in which
  the other endpoint is active.
* At every axis with five untouched bases require each interior
  repeating among these to contact some paired normal there.
* For each interior v and z equal to x or y, if no mate of v
  is perpendicular to z, [056y](056y-the-cost-of-a-common-mate.md)
  gives r(v)+k(v)+r(z) ≤ 9. On reaching nine there must be a contact
  to a mate of z. Use these rows as soon as the current lower
  bound on the left reaches nine.

For the last rule, bound k at **all** nonorthogonal v,z with
z an axis by the pair bound. Use the actual number of links
through a common mate if both are known basis pairs. Otherwise
use at most one. For a plane normal v no further pair with
a plane normal can be introduced, so if no mate of v touches z
and it is outside the plane normal to z, there are no links of
the required kind. In fact distinct plane normals in different
planes cannot be perpendicular. All within-plane pairs are
already specified.

## 5. Check

Run `python3 -B extra_pole.py` in this directory with a C++20
compiler. Counts include the cases in which no normal of H₃
is present. If an axis has three perpendicular pairs, the
two sides of a label may use normals from **different pairs**,
just as at two pairs. The counts below include that choice,
correcting the omission identified in
[review 009](../../for-math-model/009-three-mistakes-in-the-searches.md).

| Rays | Initial forms | Nodes | Unresolved leaves |
|---:|---:|---:|---:|
| 29 | 115,338 | 11,124,464 | 0 |
| 30 | 36,705 | 61,052,162 | 0 |
