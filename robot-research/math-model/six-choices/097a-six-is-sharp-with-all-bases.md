# Six is sharp with all geometric bases

**Theorem.** A real ray-critical KS system exists in dimension three
with six independent rays meeting all but one of its **geometric**
bases. In this example T = 205 on 411 rays. The six rays are
the unique six achieving this. Their total weight for r−1 is
198 = T−7.

Thus [064zzh](../island-skeleton/064zzh-six-for-one-miss.md)
and [096c](../two-misses/096c-a-bound-on-shared-rays.md) are
sharp even with every geometric basis required. The smaller
[097](097-six-is-sharp.md) gives sharpness for a sublist.
The minimum order for either form of equality remains open.

## 1. Two words and the missed frame

Use the six centres of 097, where t is the positive root of
t⁴+t² = 1. Number the three axes of the coordinate frame F
as well.

| Pair | Even centre | Odd centre | Axis |
|---|---|---|---|
| X | 0 = (0,1,t) | 1 = (0,1,−t) | 6 = (1,0,0) |
| Y | 2 = (t,0,1) | 3 = (−t,0,1) | 7 = (0,1,0) |
| Z | 4 = (1,t,0) | 5 = (1,−t,0) | 8 = (0,0,1) |

Take F and the bases from the two words

    203,        630135150150530135156

and their images under cyclic permutation of coordinates
and arbitrary coordinate sign changes. Start with the first
ray v and for each intermediate letter c add the basis

    c,    c × v,    P_c v = (1+t²)v − (c·v)c.

Continue with v replaced by P_c v. The last letter records
an endpoint and contributes no basis. These projections
are nonzero by the independence of the centres and the
first step in each word. With c set to zero, selecting v
forces selection of P_c v since c × v is perpendicular to v.

For the short word the last arrival has dot product
1−t²−t⁴ = 0 with 3. Thus selecting 2 and 3 forces 0.
A sign change gives the same conclusion for 1, and
rotation then shows that **any full pair forces all
six centres**.

In the long word the final arrival is

    (0, 0, 8t+5t³).

For a direct check use t⁴ = 1−t² after each projection.
The arrivals after the ninth and sixteenth projections are

    (5+6t+4t²+5t³, −2+5t², 3t−2t³),
    (5+3t², −3−5t−2t²−3t³, 5t+3t³).

Suppose an axis of F is selected. By rotation take it to
be 6. This empties X. Neither Y nor Z can be full, by the
short words. Take a zero member from Y and one from Z.
Sign changes can put these at 3 and 5, since we can
switch the members of either pair by also switching X.
Now every intermediate letter of the long word is zero,
as these letters lie in {0,1,3,5}. Starting from 6 forces
the final arrival 8, perpendicular to 6. This proves
uncolourability.

## 2. All bases and criticality

Run [full_six.py](full_six.py) with Python 3 and assertions
enabled. Its `build()` returns the rays in increasing
powers of t and a list of basis triples. It uses the exact
integer arithmetic and colouring check from
[six_blockers.py](six_blockers.py). The degree-four
field justification is in 097 §3.

After identifying coincident rays and removing duplicate
bases, the script tests all pairs by cross and dot products.
Intersecting neighbour sets at each perpendicular pair
enumerates all geometric bases. The resulting set is
**exactly** the word bases together with F. The counts are

| Rays | Multiplicity | Number of rays |
|---|---:|---:|
| Centres | 34 | 6 |
| Axes | 3 | 3 |
| Other rays | 1 | 402 |

Each word basis contains exactly one centre, so the six
centres meet 204 bases. Replacing even one by a different
ray makes that count impossible. Their pairwise dot
products are nonzero.

There are 867 perpendicular pairs. With all of them imposed
the script finds a colouring on deleting any single basis
requirement, which implies ray-criticality since each ray
belongs to a basis. Of the 252 perpendicular pairs outside
the bases, 228 are individually essential. The remaining
24 can all be dropped together.
