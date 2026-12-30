# Exactly 21 integer rays to force a zero

**Theorem.** A real three-dimensional system on 20 rays forcing
a zero is unique up to rotation and relabelling. Its distinguished
ray belongs to no base. The least size with integer representatives
is **21**, improving the 22-ray example reported in
[round 26](../../notebook/26-what-a-base-does.md). The same
minimum holds for rational representatives.

## Why 20 rays are rigid

Suppose v is forced to zero on at most 20 rays. Delete v. If
it had at most two neighbours, set both zero by
[051c](051c-sharp-two-zeros.md), padding with an arbitrary ray
if necessary. Restoring v at one gives a contradiction. Thus
there are at least three horizontal rays, meaning neighbours
of v, and at most 16 active rays, meaning the other rays.

As in [051b §1](051b-twenty-three-on-one-side.md), try v = 1
and take a smallest contradictory active subset using just the
horizontal completions present. It has at least 15 rays. At 16
it requires five horizontal rays, too many. At 15 it requires
four horizontal rays. Thus we have exactly 15 active, four
horizontal and v. By [028b](../active-audit/028b-context-search-and-rigidity.md#geometric-rigidity)
these are precisely the rays of its pointed example, including
the determined normals and the state. The horizontal rays are
pairwise nonorthogonal, giving the assertion on bases through v.

In the labels of 028b, the squared cosine between 0 and 7 is

    a⁴ / (1 + a² + a⁴) = (5 − 3√2) / 7,     a² = √2 − 1.

Rational representatives would give a rational squared cosine.
This rules out order 20 even after a change of orthonormal frame.

## Twenty-one integer rays

The example of 051c becomes integral under the similarity

    (x,y,z) ↦ (x+y, x−y, √2 z),

followed by individual rescalings. Adjoin the image of the
common perpendicular v of its boundary pair. In order 0 to 20
the resulting vectors are

    (1,1,0)      (−1,1,3)    (1,−1,0)    (−1,−1,3)
    (0,0,1)      (1,0,0)     (−1,1,1)    (1,−1,2)
    (−1,−1,1)    (1,1,2)     (0,−1,1)    (0,1,1)
    (−2,−1,−1)   (−2,1,−1)   (2,0,−1)    (−1,−5,−2)
    (1,−5,2)     (3,−3,2)    (3,3,2)     (0,1,0)
    (−2,0,3)

If the last ray were one then both 17 and 18 would be zero,
contradicting the hand proof in 051c. There are 20 colourings,
and every other ray takes both values. Run
`python3 -B integer_zero.py` for the
[standalone integer check](integer_zero.py). It verifies all
41 perpendicularities and all eleven bases.

As a consequence any KS system admitting rational representatives
needs at least 21 rays in the union of each v with all bases
avoiding v. Use the cut argument of
[round 32](../../notebook/32-forcing-a-zero.md).
