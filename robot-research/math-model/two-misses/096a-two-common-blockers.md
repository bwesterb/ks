# Two common blockers with two witnesses

Use the hypotheses and notation of [096](096-four-centres-and-two-bases.md).
The blockers are A,B,C for F and A,B,D for G. Assume a
witness at A and at B. We prove colourability. All slope
tests below are (1) of 096. At each axis of a missed basis,
the other two blockers project perpendicularly.

## 1. ABC and BAD

Use A as first coordinate and the projections of B,C for
the next two. By BAD we have

    A = (1,0,0),    B = (1,b,0),    C = (1,0,c),    D = (1,b,d),

where b,c > 0. Put p = 1/√(1+b²). First try A,B with C,D
prescribed. The two columns are (0,b/d) and (−pb/c,0).
So we may assume

    0 < cd ≤ p² b² < 1.

Write g_A = (0,z,1). Its last coordinate cannot vanish,
since then B,D would project onto nonperpendicular rays
there. The condition g_A B D gives

    1+b²+z² = b d z.

Thus z > 0, d ≥ 2√(1+b²)/b > 2 > c and 1/z < d/b.
Drop A,C prescribing B,D,g_A. With q = 1/√(1+c²), the
slopes are

    0,        d/b,            1/z
    −qc/b,    q(d−c)/b,       q/z.

The only negative magnitude has all its required products
bounded by q² cd/b² ≤ q² p² < 1.

## 2. ABC and BCD

This time use B as first coordinate, projecting D,C
onto the next two. Write

    B = (1,0,0),    D = (1,x,0),    C = (1,0,y),    A = (1,g,h).

By ABC we have g²+h² = h y. Thus h is nonzero and so is
g, as g = 0 would give A = C. Take g,h > 0 by reflection,
so y > h.

Write f_B = (0,z,1), g_B = (0,u,1). The omitted direction
(0,1,0) would also be perpendicular to C, which blocks a
different axis of F and is interior to G. Project A,C at
f_B and A,D at g_B. The equations are

    (1+hy)z² − gyz + 1 = 0,       u² − hxu + 1+gx = 0.

In particular 0 < z < g/h. Drop B,D prescribing A,C,f_B.
For q = 1/√(1+x²) the columns are

    g/h,            0,        z
    q(g−x)/h,      −qx/y,     qz.

If x < 0 there is no negative entry. If x > 0, the
second quadratic gives h²x² ≥ 4(1+gx) > 4gx. Negative
magnitudes in the second column are at most qx/h.
All the products to check are at most q²xg/h² < 1/4.

## 3. ACD and BCD

Project C,D at A to write

    A = (1,0,0),    C = (1,b,0),    D = (1,0,c),    B = (1,g,h),

where b,c > 0. The condition BCD gives

    (1+bg)(1+ch) = 1+g²+h².                                      (2)

Write f_A = (0,u,1), g_A = (0,z,1). The omitted direction
would also be perpendicular to D, interior to F and blocking
a different axis of G. The projections of B,C and B,D
respectively give

    u² − bhu + 1+bg = 0,       (1+ch)z² − cgz + 1 = 0.             (3)

We can interchange C,D together with their bases and
coordinate axes. In either sign case we drop A,C and
prescribe B,D,g_A, after the possible interchange.
With p = 1/√(1+b²) the columns are

    g/h,            0,        z
    p(g−b)/h,      −pb/c,     pz.                                (4)

### Both factors in (2) positive

Arrange ch ≥ bg. Then h > 0 by (2). The second equation
of (3) gives g nonzero and z of the sign of g, with
|z| < |g|/h. For g < 0 all entries in (4) are nonpositive.

For g > 0 the only negative entries can occur in the
second column. Positive entries there are at most pg/h.
Hence the products to check are bounded by

    p²bg/h²,       p²bg/(ch).

The first is below 1/4 by b²h² ≥ 4(1+bg) from (3).
The second is at most p² < 1.

### Both factors in (2) negative

Put g = −r, h = −s and set

    x = br−1 > 0,      y = cs−1 > 0,      xy = 1+r²+s².

Thus (4) becomes

    r/s,            0,        z
    p(r+b)/s,      −pb/c,     pz.

First consider the magnitude pb/c against entries in the
first position of the two columns. It suffices that

    b(r+b) < (1+b²)cs.

Equivalently x < (1+b²)y. In fact x² < b² r² < b² xy.

We have yz²−crz−1 = 0. If z < 0 then |z| < 1/(cr).
Since br > 1, we have p²(r+b) < r. All additional
products are bounded by |z|r/s < 1/(cs) < 1.

If z > 0 it suffices to show z < bc. At bc the quadratic
has value bc²(by−r)−1, which is positive since

    bc²(by−r) = (x+1)(y+1)²(1+s²+y)/(r²s²) > 1

by r² < xy. This finishes the last case.
