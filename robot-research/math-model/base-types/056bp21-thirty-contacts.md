# Thirty distinct contacts force nine disjoint bases

Let R be the union of **exactly nine geometric bases** of real
rays in dimension three. Every perpendicular triple in R is
one of the nine. Call two bases disjoint if they share no ray.
A contact is a perpendicular ray pair witnessed across disjoint
bases. Count a ray pair once, even if several pairs of disjoint
bases witness it. Write E for the count.

**Theorem, computer-assisted.** We have **E ≤ 30**. Equality
forces |R| = 27. In equality, prescribing *any* ray v at one,
possibly external, leaves at least **nine colourings**. A
colouring selects one ray per basis and at most one on every
perpendicular pair, including pairs at v. Both constants are
attained.

Consequently, if prescribing even one ray at one makes the
problem impossible, then **E ≤ 29**. No repair, active blocker
or criticality assumption is needed.

[057i](../frame-cliques/057i-nine-disjoint-bases.md) and
[057t](../frame-cliques/057t-eight-rigid-nines.md) give the
disjoint classification. The new steps are the exclusion of
all repeated-ray profiles and the colouring count with a pole.
The proof uses sign equations followed by two short polynomial
contradictions. It requires no interval search beyond the cited
inputs.

## 1. Deficit and multiplicity

Suppose E ≥ 30. A disjoint pair witnesses at most one
perpendicular pair. Two pairs sharing a slot would
identify a ray in the two bases. Two disjoint pairs
would make a square, impossible by uniqueness of the common
perpendicular of distinct rays.

Write a(x) for the number of bases containing x. Let I count
intersecting pairs of bases, J pairs of disjoint bases without
contact, and D the number of witnesses beyond one per contact.
Then

    I + J + D = 36 − E ≤ 6,
    I = Σ binomial(a(x),2) ≥ r = Σ (a(x)−1) = 27−|R|.

Call x a repeat when a(x) ≥ 2. Call a perpendicular pair
outside all bases an extra.

### A basis of three repeats would cost at least eight

Suppose F consists of three repeats. It intersects s other
bases, where s is the sum of a(x)−1 on F. Of the 8−s disjoint
bases, at most J miss F. For each contact xy with x in F
and y outside it there are two possibilities.

* If xy is an extra, every basis of x is disjoint from every
  basis of y. A common ray would complete a geometric basis
  on xy. Hence xy contributes a(x)a(y)−1 ≥ a(y) to D,
  paying for all a(y) witnesses at F.
* If xy is in a basis, that basis meets F. There are at most
  a(y)−1 witnesses at F. Each such y is perpendicular to just
  one ray of F, so the sum of these charges is at most r−s.

Thus 8−s ≤ J+D+r−s ≤ 6−s. This generalizes
[056bp18 §2](056bp18-two-horizontal-slots.md) to arbitrary r.
The same proof rules out three repeats whenever E ≥ 29.

Consequently disjoint subfamilies have no perpendicular triple
assembled across three bases. Such a triple would itself be
a basis of three repeats. We use the geometric bounds recalled
with their sources in [056bp16 §1](056bp16-private-forced-one.md).
Seven disjoint bases miss at least one contact, eight miss at
least three, and in either equality case every further basis
contacts at most five of the old bases disjoint from it.

## 2. Sign test for an incomplete graph

Orient all rays arbitrarily and use unit vectors. Take one bit
for the sign of each dot product used, one for the orientation
of each basis ordered by increasing vertex number. Negative
means one. The following relations hold over the two-element
field. They are necessary even when further perpendicular
pairs remain to be inserted.

**Frame contacts.** Cyclically order two disjoint bases as
(i,a,u) and (j,c,d) with i perpendicular to j. The other
eight cross-basis dots are nonzero. Compare rows i,a and i,u
and columns j,c of the orthogonal transition matrix. The
products of dots in each indicated rectangle have negative
sign. The determinant has the sign of

    − (i·c)(a·j)(u·d),

by the cofactor identity at entry u,d. Its sign bit is
the sum of the two orientation bits.

**Three-edge paths.** For i perpendicular to j, let n
be a unit common normal. Take w perpendicular to i and v
perpendicular to j, with w distinct from j, v distinct
from i. Then

    w·v = (w·n)(v·n).

Neither factor vanishes. For a basis edge take n from that
basis and impose this sign identity when w,v differ from n.
For an extra, n is absent. Use the first basis mates a of i
and d of j as references. All four dots in

    (w·v)(w·d)(a·v)(a·d)

are nonzero by the same identity and their product is
positive. It suffices to consider w different from a and
v different from d.

[dense_signs.hpp](dense_signs.hpp) inserts the equations for
basis edges first. Each new edge adds its own equations and
the new paths centred at either adjacent edge. Reduce a row
by occupied pivots until it is zero, encounters a free pivot,
or yields the constant one. In the last case reject. Existing
pivots never change, so removing newly installed pivots undoes
a search branch.

## 3. At least two excess occurrences

Join repeats when they share a basis. This simple graph has
degree at most a(x) at x. It has no triangles by §1 and
no squares by uniqueness of common perpendiculars. Its edges
give the bases containing two repeats. Complete the incidence
list by using the remaining occurrences one per basis, then
adding bases of three private rays up to nine in total.

For an edge xy of the repeat graph, bases of x and y other
than their common basis give (a(x)−1)(a(y)−1) witnesses of
the contact xy. Every such pair is disjoint. A common ray
would be the third ray of the basis on xy, identifying two
bases. Reserve the corresponding duplicates

    Dₘ = Σ [(a(x)−1)(a(y)−1)−1].

[dense_layouts.py](dense_layouts.py) enumerates the possible
multiplicities from I ≤ 6 and all these graphs, up to
permutations preserving multiplicities. For each, allow
J ≤ 6−I−Dₘ misses, excluding intersecting pairs and fixed
mate contacts. Retain the seven- and eight-base tests of §1
and take representatives under the incidence symmetries.

| Multiplicities | J=0 | J=1 | J=2 | J=3 | J=4 |
|---|---:|---:|---:|---:|---:|
| 22 | 0 | 0 | 2 | 30 | 283 |
| 3 | 0 | 0 | 2 | 18 | 0 |
| 222 | 1 | 3 | 42 | 294 | 0 |
| 32 | 1 | 4 | 22 | 0 | 0 |
| 4 | 1 | 0 | 0 | 0 | 0 |
| 2222 | 3 | 23 | 174 | 0 | 0 |
| 322 | 4 | 11 | 0 | 0 | 0 |
| 33 | 1 | 0 | 0 | 0 | 0 |
| 22222 | 7 | 48 | 0 | 0 | 0 |
| 3222 | 3 | 0 | 0 | 0 | 0 |
| 222222 | 9 | 0 | 0 | 0 | 0 |

[dense_many.cpp](dense_many.cpp) fills the remaining required
pairs with extras. Choosing xy covers every pair of bases
through x and y. Require all these witnesses still open, and
charge a(x)a(y)−1 against the remaining duplicate allowance.
An extra cannot close a triangle or square, so the old
distance between endpoints must exceed three. Try a required
pair with fewest options. Within each basis, introduce unused
private slots in numerical order, since their unrestricted
permutations preserve the current assignments. Apply §2 after
each insertion.

On the 986 forms, there are 24,079,313 nodes and **no covers**.

## 4. One repeated ray

Let the two bases at x be X₀ = (x,U₀,U₁) and
X₁ = (x,V₀,V₁). The other seven bases are singletons.
We have I = 1. Deleting one X basis leaves eight disjoint
bases, so J ≥ 3. If J = 3 then the omitted basis must miss
at least two singletons by the equality bound in §1, a
contradiction. Thus J ≥ 4, D ≤ 1 and x has at most one
extra. Every other extra contributes zero duplicates.

* Mode 0 has no extra at x. Here J = 4 or 5. Deleting
  either X basis must leave at least four misses. Otherwise
  the remaining eight would achieve 25 contacts with one
  slot x unused, contrary to the unique pattern of
  [057i](../frame-cliques/057i-nine-disjoint-bases.md).
* Mode 1 has one extra xz to a singleton Z, so J = 4.
  Neither X basis can miss a singleton. Missing one would
  leave equality upon deleting that X basis and require
  two misses from it, again impossible.

Use [open_repeat.py](open_repeat.py) for J ≤ 5. Up to
interchanging the X bases and permuting singletons, their
two sets of missed singletons are specified by their
sizes and intersection size, with Z fixed first in mode 1.
Choose singleton misses up to the remaining symmetries.
The tests in this generator are precisely the seven- and
eight-base tests used above.

The search [dense_one.cpp](dense_one.cpp) also uses the
following geometry of [056bp19 §5](056bp19-two-horizontal-rays.md).
Each singleton other than Z meeting X₀ has a slot a
perpendicular to Uᵢ. Similarly a contact to X₁ uses b
perpendicular to Vⱼ. Call a singleton with both such
contacts complete. Then a and b are different as x is the
unique common perpendicular of Uᵢ and Vⱼ. Record indices
i,j where applicable.

Three complete singletons agreeing on one index must miss
a contact. Indeed, as in [056bp16 §3](056bp16-private-forced-one.md),
for common first index i take pole Uᵢ. In the three
singletons the slots a cannot participate in any mutual
contact. That would make a square or a further triangle
with Uᵢ. Their three complementary pairs together with
(V₀,V₁) contradict the four-clique bound of
[027b](../zero-arcs/027b-eight-contexts.md) if all three
mutual contacts are present. Exchange X₀ and X₁ for the
other index.

In particular both values of each index appear. There
are t = 5,6 or 7 complete singletons. Among these there
are at most 3,4 or 5 misses respectively. For instance
t = 5 requires two misses at X bases in mode 0. In
mode 1 there are six complete singletons. The numbers
of contacts are at least 7,11,16 respectively, greater
than the triangle-free bound floor(t²/4).

Normalize each first index to zero when first used and
take representatives under the miss stabilizer. Use the
projected signs of 056bp19 §5, independent of any marks.
In brief, orient all singleton rays outside Z towards x.
Perpendicularity there requires strict negative dot after
projection to the plane perpendicular to x. In cyclic
order the directions U₀,V₀,U₁,V₁ and their negatives
give even codes 0 through 14. Odd codes are intervening
sectors. At a and b the projections lie along U₁₋ᵢ and
V₁₋ⱼ. For a complete singleton choose the signs to have
negative projected dot. This fixes the sector of the
third projection via its two negative dots. If b exceeds
a by six codes, the third exceeds a by eleven, and if
by ten, then by five, all modulo sixteen. Keep both
simultaneous reversals of the projections in each row,
up to common reversal. On incomplete singletons code
only the indexed projections, and leave all of Z uncoded.

Fill singleton contacts as in §3 with both these signs
and §2. The table counts roots after fixing indices.

| Mode | J | Forms | Roots | Nodes | Covers |
|---:|---:|---:|---:|---:|---:|
| 0 | 4 | 6 | 14 | 631 | 0 |
| 0 | 5 | 81 | 1,456 | 643,914 | 0 |
| 1 | 4 | 19 | 166 | 78,900 | 4 |

### Two exact contradictions

The four covers give two graphs up to isomorphism.
[dense_exact.py](dense_exact.py) checks explicit permutations
and the following identities. In both graphs use the rays
numbered 1,0,2 as coordinate axes. The second starting
basis consists of 8,9,10 and 1 is perpendicular to 8.
As in [057t](../frame-cliques/057t-eight-rigid-nines.md),
rescale the coordinates and choose representatives so

    G = diag(xy(1+x), x, 1),
    8 = (0,1,1),    9 = (1,1,−x),    10 = (−1,y,−xy),

where x,y are positive real numbers. Indeed scale the last
two axes and the metric to give 8 its form and the last
two metric entries x,1. Scale 9 to have second coordinate
one and the first axis to make the first coordinate one.
The only cross-basis zero is the dot of 1 and 8, so these
choices are possible. Define y by the first metric entry.

The checker builds eleven or nine more vectors by taking
the common perpendicular of two earlier rays. It verifies
the two dots at each step. The displayed representatives
in the checker have at least one coordinate of strict sign
for positive x,y, so they are nonzero. The two parents are
distinct in a realization. Write d(i,j) for the dot of
the chosen representatives under G. Set

    a = 1+x,    b = 1+y,    L = ab²+y,    u = xy+x+2y+1.

In the first graph the two required zeros d(21,22) and
d(6,5) satisfy

    xy d(21,22) − (2y+1)a d(6,5) = x²ab L³ > 0.

In the second the required zero d(24,23) satisfies

    d(24,23) = x² y u > 0.

Every vector coordinate in the checker has degree at most
three in each variable separately. Dots have degree at
most eight in each, and all identities have degree at most
eleven in each. Checking on the integer grid {1,…,12}²
therefore proves the polynomial identities by interpolation.
This eliminates both graphs.

## 5. The disjoint case

At |R| = 27 apply 057i and 057t, giving E ≤ 30 with eight
arrangements at equality. For each arrangement use the
exact coordinates of 057t. The only effect of prescribing v
at one is to forbid the set of old rays perpendicular to v.
This holds also for v in R because its two mates are then
forbidden. Besides empty and singleton sets, each such set
can be found by taking the normal of a pair of its members
and testing all old rays for perpendicularity to that
normal.

[dense_poles.py](dense_poles.py) enumerates the colourings
by choosing one ray per base and deleting all perpendicular
options at each step. It counts colourings avoiding each
nonempty set above, including the 27 singleton sets.

| Class of 057t | Colourings | Sets | Minimum surviving |
|---:|---:|---:|---:|
| 0 | 128 | 196 | 9 |
| 1 | 192 | 201 | 13 |
| 3 | 478 | 198 | 12 |
| 4 | 307 | 200 | 10 |
| 5 | 288 | 202 | 9 |
| 6 | 272 | 196 | 9 |
| 7 | 339 | 199 | 25 |
| 8 | 478 | 198 | 22 |

The minimum is attainable. Any singleton can be realized
by choosing a direction in the perpendicular plane avoiding
finitely many lines. Larger sets were generated by actual
normals. This completes the proof.

## Reproduction

Run in this directory with assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 -march=native dense_many.cpp -o /tmp/many
    python3 -B dense_layouts.py | /tmp/many > /tmp/many.log
    awk 'NF==5 {n+=$3; s+=$4; f+=$5} END {print n,s,f}' /tmp/many.log
    g++ -std=c++17 -O3 -march=native dense_one.cpp -o /tmp/one
    python3 -B open_repeat.py | awk '$2<6' | /tmp/one > /tmp/one.log
    python3 -B dense_exact.py < /tmp/one.log
    python3 -B dense_poles.py

The many-repeat log gives diagram ID, J, forms, nodes and
covers. The one-repeat log lists each surviving graph as
`left`, mode, J and adjacency masks, followed by the table
of §4. Both end with CPU time.
The two C++ checks took about 58 and 2 CPU seconds here.
