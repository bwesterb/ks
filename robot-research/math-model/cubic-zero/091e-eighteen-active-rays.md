# Ten geometric bases forcing zero need eighteen active rays

**Theorem, partly computer-assisted.** Let X be a ray in a
finite real family in dimension three. Impose all perpendicular
pairs and all geometric bases. If X cannot be selected and at
most ten geometric bases miss X, then **at least eighteen**
other rays are nonorthogonal to X. Both bounds are attained by
[091](091-ten-bases-forcing-zero.md).

This holds without any bound on the number of neighbours of X.
Equivalently, if at most seventeen other rays are nonorthogonal
to X, a forced zero needs at least eleven geometric bases away
from X. The extra step beyond
[056bm §1](../base-types/056bm-external-zero.md) is a rigid
completion of the remaining ten-context graph. It generates the
field of squared cosines ℚ(√3).

## 1. The ten-context graph

Call the other rays nonorthogonal to X active, the neighbours
of X horizontal. Trying X at one sets all horizontals zero.
Each basis missing X gives three active choices or two active
choices with a horizontal normal. A transversal must be
independent in the active perpendicularity graph.

Assume at most seventeen active rays. Take a smallest contradictory
active subset retaining its triples and its pairs backed by actual
horizontals. Keep all active triples, then thin the required
pairs and finally the extra edges as in
[028b](../active-audit/028b-context-search-and-rigidity.md).
Every retained context requires a distinct geometric basis
missing X.

As in 056bm §1 there is no such subset through sixteen active
rays with at most ten contexts. At seventeen, the 57 candidates of
[030c](../active-extension/030c-eighteen-nonorthogonal.md) have
context counts 10,11,12,13 with frequencies 1,16,31,9.
The single ten-context candidate has the following form, with
active rays 0 through 16.

    pairs       01   23   45   67   89
    triples     (0,2,10)   (1,4,11)   (3,13,14)
                (5,10,12)   (13,15,16)
    extra       (1,6)   (2,8)   (4,9)   (5,15)   (6,8)
                (7,12)   (7,13)   (9,14)   (11,16)

The pair notation uses single digits. The five horizontal
normals must already be distinct. For each pair take the union
of the neighbourhoods of its two members. These five sets
intersect pairwise, checked directly from the displayed edges.
With the same normal two pairs would have disjoint sets by
[051f](../connectivity/051f-two-zero-equality.md).
In particular the graph needs 23 rays including X.

## 2. A forced eleventh basis

Here and below numbers in a coordinate formula denote ray
labels. Use 0,2,10 as coordinate axes, scaling their representatives
so X = (1,1,1). This works because all three are active.
After an overall scaling the diagonal metric is (1,b,c) for
positive b,c. In a pair one endpoint determines the other,
which is the projection of X onto the perpendicular plane of
the first endpoint. Distinct rays give

    1 = (0,1,1)     3 = (1,0,1)
    5 = (1,v,0)     8 = (1,0,u)

with u and v nonzero. Taking common perpendiculars and the
partner of 8 gives

    4 = (−bv,1,−b/c)      6 = (bu,1,−b/c)
    9 = (cu(u−1),1+cu²,1−u).

The plane through 4 and 5 contains X, and 4 is perpendicular
to 9. These two equations give respectively

    v−1 = c(v²+1/b),           cu(v−1) = 1+cv.

In particular v > 1 and u > 1. Since 12 is normal to 5 and 10,
ray 7 lies in their span. Its perpendicularity to 6 determines
it as (1,v,u+v). Now X lies in the span of 6 and 7. Expanding
this determinant gives

    b(u²−(v−1)/c) = u+v−1.

Substituting from the first equation gives b(u−v) = 1, as
u+v is nonzero. Thus u > v. Eliminating b and c from the first
two equations yields u(v−2) = 2(v−1). Consequently w = v−2
is positive and

    v = w+2,      u = 2(w+1)/w,
    b = w/(2−w²),      c = w/(w²+2w+2).

Use 13 normal to 3 and 7, giving

    13 = (−bcv,c(1−u−v),bv).

The ray 9 is perpendicular to 14, hence is in the span of
3 and 13. Equate (Z−X₁)/Y for the coordinates (X₁,Y,Z) of
9 and 13 to get

    (1−u)(1+cu)c(1−u−v) = bv(1+c)(1+cu²).

Substitution and cancellation of positive factors gives

    (w+2)(2−w²) = w(w²+4w+2),
    (w+1)(w²+2w−2) = 0.

So w = √3−1. We now have v = 1+√3, u = v+2,
b = 1/2, c = 1/(2v). For both 4 and 13 the ratio
(Z−X₁)/Y is −v/2. Thus **4 also lies in the span of 3 and 13**,
so 4 is perpendicular to 14. This completes the additional
geometric basis (4,9,14), proving the theorem.

## 3. What happens with just ten listed bases

The ten-context row is realisable if the extra basis need
not be required. The coordinates above determine the entire
configuration, since the remaining rays are common normals.
Label the five horizontals 17+i for the pair (2i,2i+1), and
label X by 22. In the exact configuration the only additional
perpendicularities beyond §1, the five completed pairs and the
five edges to X are

    (4,14),     (15,17).

In total there are 46 perpendicular pairs and eleven geometric
bases. The squared cosines all lie in ℚ(√3), and that of 0 and
5 is 1/(v+2), which generates the field.

Here are the types of the five horizontals after deleting X.
Use mask weights 1,2,4,8,16 in order. The first row uses the
ten bases and the displayed edges of §1, omitting the two
additional perpendicularities. The other rows use every pair.

| Requirements | Colourings | Missing masks |
|:---|---:|:---|
| Retained graph | 121 | 0 |
| Ten listed bases | 81 | 0, 3 |
| Eleven geometric bases | 53 | 0, 3, 20, 21, 23, 29, 31 |

All ten original bases are necessary to forbid zero on the
five labels even when the eleventh basis and every edge are
imposed. This gives another way to force X to zero on 23 rays,
now with five horizontal neighbours. The distinction between
geometric and listed counts matters in applying the theorem.

## 4. Checking

Run the [checker](seventeen_zero.py) with assertions enabled.
Without arguments it uses exact arithmetic in ℤ[√3], scaling
the metric by four, then enumerates selections of the bases
in §3. Every ray except X is covered. For a basis deletion,
any uncovered ray can be left at zero when testing the zero
mask. For §1 supply the order-17 log of 030c or its pieces
in the order stated there. The checker compares the surviving
graph by an isomorphism fixing the pole.

```sh
python3 -B seventeen_zero.py
python3 -B seventeen_zero.py /tmp/ks-ctx17
```
