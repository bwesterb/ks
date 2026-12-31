# Eight rigid arrangements of nine bases with thirty contacts

Consider nine pairwise disjoint orthonormal bases of real rays in
dimension three. Assume no orthogonal triple is assembled across
three of them. Two bases are in contact if they have a perpendicular
pair across them. By [057i](057i-nine-disjoint-bases.md) at most
30 pairs are in contact, and [057q](057q-thirty-contacts.md)
gives an example.

**Theorem, computer-assisted.** At 30 contacts there are **exactly
eight arrangements** up to orthogonal maps and relabelling. They are
rigid. Every one remains colourable on adding **any three further
required bases**, allowing shared rays. Here a colouring selects
one ray in each required base and no perpendicular pair.

Consequently any uncolourable family of at most twelve required
bases has at most **29 contacts on any nine disjoint bases**
with no transverse triple. No bound on the number of rays is needed.

A further geometric consequence is that ten disjoint bases without
a transverse triple can have **35 contacts**. The upper bound from
[057r](057r-ten-disjoint-bases.md) is 36.

## 1. Starting list and parameters

Use the nine necessary signed arrangements of 057r, numbered
0 through 8 by the lines of [nine_classes.txt](nine_classes.txt).
**Class 2 is impossible.** The other eight each have just one
realisation. Class 4 is the one in 057q.

Use the first slot string of each line except in class 7, where
we use the second string and its signs. Count bases and slots
from zero. Ray 3i+j is slot j of base i. The tables here and
[rigid_nine.py](rigid_nine.py) give exact coordinates through
common normals.

For two contacting bases U,V the following normalisation always
works. Start the cyclic order in each at the slot used in its
contact with the other. Place U on the coordinate axes and V at

    (0,1,1),     (1,1,−x),     (−1,y,−xy),

with positive diagonal metric

    G = diag(xy(1+x), x, 1),          x,y > 0.

Indeed the first ray of V is in the plane of the second and third
axes, with both entries nonzero. Rescale axes to get (0,1,1),
normalise the last metric entry to one and name the second x.
Now rescale the first axis to make the second vector as indicated.
Its first two entries are nonzero since the bases are disjoint.
Name the first metric entry xy(1+x) and take the common normal
to get the third vector.

The following pairs U,V determine the entire arrangement in all
classes except 7. Start with their six rays and whenever a ray
has two already determined neighbours, take its common normal.
All 27 rays are reached. The last two columns give two further
required dot products that must vanish.

| Class | U,V | First pair | Second pair |
|---:|:---|:---|:---|
| 0 | 4,6 | 23,8 | 11,25 |
| 1 | 3,8 | 15,16 | 4,19 |
| 2 | 3,8 | 16,4 | 18,19 |
| 3 | 4,7 | 24,0 | 25,24 |
| 4 | 3,4 | 6,0 | 16,24 |
| 5 | 4,5 | 5,3 | 11,12 |
| 6 | 5,8 | 21,26 | 10,4 |
| 8 | 4,7 | 17,15 | 25,17 |

## 2. Two equations per class

Use the usual cross product multiplied componentwise by
(1,y(1+x),xy(1+x)) to take a common normal in G.
The code visits undetermined rays in increasing order, repeating
the scan until all are assigned. At a choice of two neighbours
take the lowest two except for the choices in `PREFERRED` when
deriving the equations. Common factors of the three coordinates
can be removed. Their vanishing would make a common normal zero,
contradicting distinctness of the two previous rays.

The dot products above, up to sign and factors x,y,x+1,y+1, give
the following two expressions per class, both equal to zero.

    0    x−y²
         x³−x²y−xy³−y³

    1    x−1
         x²+xy²+x−y³+y²+y

    2    x³y³+x²y³+x²y−x+y²+y
         x³y³+x²y³−x²y²+xy²+2xy+y²−1

    3    x²y³−y−1
         x²y−xy²−xy−x−y−1

    4    x²−x−y
         x³y+x³−2xy−x−1

    5    x³y+x²y−x²+2xy−y²
         x⁵+x⁴−x³y−x³+x²y²+2x²y−2xy²+y³

    6    x−1
         xy³+xy²−x+y³+2y²−y−1

    8    x²−y³−y²
         x²−2xy−x+y²

The resulting positive parameters are given below. In each row
t is a positive root of the polynomial indicated.

| Class | x | y | Polynomial |
|---:|:---|:---|:---|
| 0 | t² | t | t³−2t²−1 |
| 1 | 1 | t | t³−2t²−t−2 |
| 2 | 1 | 1/t | t³−2t²−t−2 |
| 3 | (1+t)²(1−t)/(t²(1+t+t²)) | t | t⁴+5t³+4t²−1 |
| 4 | t | t²−t | t⁵−t⁴−t³+2t²−t−1 |
| 5 | t | t/((t+1)(t²+t+1)) | t⁵+3t⁴+5t³+4t²+t−1 |
| 6 | 1 | t/2 | t²+t−4 |
| 8 | t²(t+2)/(2t+1) | t | t⁴−4t²−5t−1 |

For class 2 subtract the equations to obtain
(x−1)(1+y)(xy−1) = 0. The possibility xy = 1 would give
(1+y)² = 0 in the first equation. Thus x = 1. For classes 3
and 8 use the value of x² from the first equation in the second
to get x, then substitute back. For class 5 divide the second
expression by the first in y. The quotient is −x³−2x²−y and the
remainder is

    x²(x+1) ((x+1)(x²+x+1)y−x).

This gives the value of y, and the first equation reduces to the
stated polynomial after removing nonzero factors. The other cases
are direct substitutions.

Each polynomial except that of class 4 has exactly one positive
root by the one sign change. In class 3 the root is below one.
In class 4 we need t > 1, and substituting t = u+1 gives

    u⁵+4u⁴+5u³+3u²+u−1.

Again there is a unique admissible root.

## 3. Class 7

This class does not admit the same propagation from two contacting
bases. Instead the signs and log equations of 057r give initial
coordinates. Use the representative in the second column of
`nine_classes.txt`, with its listed sign indices. Write wᵢ for the
squared magnitudes in [orders.py](orders.py) and Qᵢ for the
linear forms of their logs from the quotient in decreasing column
order, iterating the complementary equalities.

The first two contacts 01 and 02 each use slot zero at both
ends. The first eight rows satisfy

    3Q₇ = Q₁−Q₀,      Q₆ = Q₀+Q₇,
    Q₂ = Q₅ = 2Q₇,    Q₃ = Q₄ = Q₇−2Q₀.

Put t = w₇. Since w₆+w₇ = w₀+w₁ = 1, the first two relations
give w₀ = (1−t)/t and w₁ = t³w₀. Hence

    t⁴−t³+2t−1 = 0.

There is a unique root in (0,1), since the derivative is at least
7/4 on that interval.

In ordinary unit coordinates of frame 0, rays 3 and 7 have the
following squared entries.

    3    (0, w₀, w₁)
    7    (w₆, w₅w₇, w₄w₇)

Their nonzero entries can all be taken positive by the two listed
sign matrices. With metric diag(1−t,t³,t⁶) these rays can therefore
be placed at

    3    (0,1,1)
    7    (t(1−t),t(1−t),1).

Here w₄ = t/w₀². Starting with frame 0 and just these two
further rays, common normals determine the other 22 rays.

## 4. Checking realisations

[nine_fields.py](nine_fields.py) checks irreducibility by reducing
the monic polynomials modulo 3 for classes 0,1,2,6 and modulo 2
for the others, trying every short monic factor. Compute in the
corresponding number fields by polynomial reduction, using the
positive real embedding specified above. The code clears positive
denominators in the metric and initial vectors. It checks all
common normals and every pair of final rays.

For class 2 the required edge 2,15 has dot product **24−8t**
in the code's representatives, impossible. Each other class
has 27 distinct rays and precisely the specified perpendicular
pairs. The eight patterns are distinct by 057r. This proves both
existence and uniqueness.

## 5. Three more bases

Apply the support calculation of [057q §§3–5](057q-thirty-contacts.md)
to each arrangement. Here are details of the replication in
[nine_more.py](nine_more.py). For a ray u use its set N(u) of
old neighbours. The possible labels are the empty set, singletons,
and the neighbourhoods of the common normals of pairs of old
rays. Call the latter rays strong. Every strong ray outside the
old ones has at most three old neighbours, by direct calculation.

As in 057q a base is fixed by its three labels if it has two
strong rays, or one external strong ray and two weak members with
nonempty labels. All remaining profiles can be covered by the
three types listed there. The code uses `minimal` of
[quintic.py](quintic.py) to discard dominated profiles among these
remaining types. A support of a label is the set of old colourings
zero on it.

Any tenth disjoint base with five contacts has to be fixed, since
one strong and one empty label permit at most 3+1+0 contacts.
To avoid a transverse triple, no label may contain an old
perpendicular pair. Among the fixed bases satisfying this and
disjointness, the column `Five` counts those with five contacts.
For example class 0 admits three such extensions, proving the
35-contact assertion.

For each triple of profiles, including repetitions, keep the slot
choices with common support. Try deleting one pair of slots per
pair of profiles as in 057q. This covers all conflicts between
disjoint further bases. Conflicts between sharing bases can be
resolved by taking a subset of the chosen rays as proved there.
If all choices can be deleted call the triple exceptional.

| Class | Five | Old colourings | Labels | Fixed | Other kept | Exceptional, 1 / 2 / 3 distinct |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 3 | 128 | 197 | 337 | 4731 | 39 / 16 / 16 |
| 1 | 2 | 192 | 202 | 339 | 4193 | 39 / 22 / 31 |
| 3 | 2 | 478 | 199 | 331 | 4283 | 39 / 22 / 15 |
| 4 | 0 | 307 | 201 | 314 | 3575 | 39 / 33 / 42 |
| 5 | 2 | 288 | 203 | 325 | 3888 | 39 / 31 / 18 |
| 6 | 4 | 272 | 197 | 323 | 5950 | 39 / 11 / 8 |
| 7 | 2 | 339 | 200 | 314 | 6356 | 39 / 0 / 0 |
| 8 | 1 | 478 | 199 | 332 | 4257 | 39 / 23 / 25 |

All exceptional triples consist of fixed bases. In every case
the code finds three slots with common support and pairwise
nonzero dot products in the actual geometry. This proves the
colourability statement.

## Verification

Run the following from this directory after verifying 057r.
The second command includes the first calculation, and compiles
[three_more.cpp](three_more.cpp) with the appropriate numbers of
labels and old colourings for each class. Class numbers can be
passed as arguments to that command to run the extension check on
selected classes.

    python3 -B rigid_nine.py
    python3 -B nine_more.py
