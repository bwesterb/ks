# Fourteen unknown rays and a connected moving set

Assume X has minimum cardinality among uncolourable real systems
in dimension three. Fix a subfield K of ℝ and a positive definite
metric over K, and use projective coordinates.

**Completion theorem, computer-assisted.** Keep all the K-rays
fixed. With at most fourteen other rays, there is a placement
arbitrarily close with exactly the same perpendicularity graph
over an extension of K of degree at most **64**. As in
[072g](072g-twelve-unknown-rays.md), this bound holds for the
given placement itself unless two touching loose bases can move
with the remainder held fixed. Even in this exception the
transcendence degree is at most one.

**In terms of measurements.** Take any S of at least eleven
rays in X and let k count the omitted rays. Write F,L for the
fields of squared cosines of X,S respectively. Then the following
bounds hold for [F:L], with the same exception and the same
option of keeping S fixed while choosing a nearby placement.

| k | 0–2 | 3–4 | 5–7 | 8 | 9–11 | 12–13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Degree | 1 | 2 | 4 | 8 | 16 | 32 | **64** |

Use [070c §6](../gram-modules/070c-eleven-rays.md) to start S
with a metric over L itself. This saves the possible factor of
two in 072g. The chosen coordinates for the whole configuration
then give all the squared cosines without any further extension.
In particular **any seventeen rays** suffice for this conclusion
at order 31.

**Motion consequence.** In any moving frame, a connected
component of the varying rays has at least **fifteen** members
unless it is the unique possible pair of touching loose bases.
Here a loose basis has all three degrees equal to three. The
exception needs at least 30 rays and forces all four outside
contacts to one in the remaining system. We count contacts
with multiplicity.

In a frame fixing two rays there cannot be two components with
at least fifteen members since n ≤ 31. In particular at order
at most 29, in the frame of **any chosen basis**, the varying
rays of a nonconstant motion form one connected set with at
least fifteen members. For the motion statement we keep the
original perpendicularities, allowing new ones at special times.

## 1. Reduction to fifteen cases

Use the notation of 072g. Let U be a connected component of the
non-K rays with fourteen members, R its complement. Mark the
rays of U with a neighbour in R. Each has exactly one such
neighbour, its contact, and the contact is a K-ray. As before
a crossing pair is the pair of U-rays in a basis meeting R.

Run the checks of 072g and [072h](072h-three-pairs-of-marks.md)
at order fourteen. The tests on the bad masks for order twelve
still apply, since R now has at most seventeen rays. The
markings left by these tests are counted below according to
the degree bound obtained by starting at one mark and taking
common perpendiculars as in 072g §3.

| Bound | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 16 | Left |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 1,564 | 15,833 | 3,945 | 1,401 | 209 | 201 | 11 | 11 | 2 | 9 | 1 | **15** |

The input consists of 2,090,509 connected graphs of minimum
degree at least two without four-cycles. There are 26,406,971
graph and matching choices counted at the marking step, then
243,174,894 markings reaching the colouring tests. Of these
14,779,390 pass the essentiality check and 23,202 pass all the
colouring tests in the first program.

From this directory use nauty geng (checked with 2.9.3), C++20
and Python with SymPy. Keep assertions enabled.

    g++ -O3 -std=c++20 -DKS_COMPONENTS=14 components.cpp -o /tmp/components14
    geng -c -f -d2 14 | /tmp/components14 > /tmp/left14
    python3 -B fourteen.py < /tmp/left14

The graph counts in the smaller orders in
[components.cpp](components.cpp) are zero in this run because
only order fourteen is read. The second program
[fourteen.py](fourteen.py) prints a witness for each of the
fifteen rows.
## 2. The remaining cases

**Six local degree bounds.** Four markings have the pattern
called one basis in [072i](072i-linked-wings.md). This puts
six rays together over a field of degree at most three. In
one marking each the two variants of the two-basis pattern
there put seven or eight rays together in degree at most four.
For each mate used by the check, the two vertices are a crossing
pair, so the mate is indeed in the same known plane.

**Three impossible sets of masks.** One list of four marks and
two lists of five marks have the following property. Every
bad mask contains at least two of the entries with multiplicity.
Both five-entry lists have repetitions. Apply
[073b](../three-colours/073b-five-marks.md) to the contacts
in R, again with multiplicity. For four entries the expected
number selected can be made at most 8/5. For five entries
the repeated contact excludes the only exception there.
We obtain a colouring selecting at most one entry. Its mask
must be bad, a contradiction.

**Six impossible geometries.** Use the polynomials of
[069d](../valuations/069d-polygons-and-motion.md). Here they
exclude even one placement. Take a path u,a,b,v with the
four rays distinct and no other edge on them. By an isometry
followed by rescaling of axes they have representatives

    a = (1,0,0),    b = (0,1,0),    u = (0,1,1),    v = (1,0,1)

with diagonal metric (x,y,1) and x,y positive. In fact u and
v have both indicated components nonzero by distinctness and
the absence of chords. Generate further rays by their two
known neighbours, taking common normals in this metric.
A remaining perpendicularity gives a polynomial in x,y.
If every nonzero coefficient has the same sign, the equation
is impossible. This occurs in each of the six cases. Removing
a polynomial gcd from the components of a normal is legitimate
since the original cross product cannot vanish at a placement
of distinct rays.

## 3. Total costs and motion

When fourteen rays in total are unknown, a reduction removing
at least three rays in degree at most two leaves at most eleven,
costing at most 2·16. One removing five or more in degree at
most four leaves at most nine, costing at most 4·16. This covers
the preliminary reductions of 072g and 072h, and the new local
bounds in §2. For separate smaller components multiply the
earlier costs. The largest product for total size at most
fourteen is 16·4, for sizes nine and five. At a single
fourteen-vertex component the table of §1 costs at most sixteen
whenever the single starting mark works.

As in 072g §§5–7, postpone the possible movable pair of loose
bases until all other choices are made. It is the only step
using approximation. For a varying component of size at most
fourteen use the countable field generated by its stationary
neighbours and the metric, enlarged by all real elements
algebraic over it. Every varying ray lies outside this field
at some time and its non-field component at that time must
be the exceptional six. The uniqueness in 072g §7 gives the
motion statement.
