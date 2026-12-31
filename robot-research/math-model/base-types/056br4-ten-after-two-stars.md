# The ten-base case after switching off two stars

**Theorem, partly computer-assisted.** Use the two disjoint
stars and list L of [056br2](056br2-two-star-consequences.md).
With at most **ten listed bases** altogether, the rays
individually forbidden by the two stars at zero can always
all receive zero on L.

This removes the remaining case in 056br2. It also extends
the pair obstruction in §4 there to ten bases, when
the common normal X is absent. The theorem itself allows
X to occur.

## 1. Two sufficient conditions for six bases

Take up to six arbitrary real orthogonal triples with all
perpendicularities. Let M be a set of pairwise nonorthogonal
marks. **Either** of the following suffices to give all
marks zero, for some unit pole Y.

1. Every mark f has |Y·f|² ≤ 1/16.
2. Every mark f has |Y·f|² ≥ 3/4.

The second case is [056br3](056br3-thirty-degrees.md).
For the first use the six-base angular argument in
[027h §1](../zero-arcs/027h-nine-context-cuts.md).
If Y itself occurs then select it. Among the remaining
at most five bases [027e](../zero-arcs/027e-propagating-margins.md)
gives an independent transversal at squared heights
above 37/400, compatible with Y and avoiding the marks.

Otherwise every unmarked ray can be projected towards
the azimuth circle about Y. Each triple has at most one
forbidden slot. Thus at a triple with just two available
slots their heights sum to at least 15/16. This is the
only input from the forbidden slots in the last case
of 027h §1. In detail the lower bounds on the chance
of hitting a triple or its two available slots are L₀/P
and A₀/P respectively, and at most fifteen pairs of
disjoint bases can give a loss C/P each. The same
verified inequality there gives

    6 min(L₀,A₀) − 5P − 15C = 289856707 > 0.

As there, one may pad to six bases.

## 2. Four forbidden rays along a path

It remains to consider four bases forming a path in
the two stars, and six others. Use 056br2 §§1–3. The
marks M forbidden by the stars are pairwise nonorthogonal.
Number the pairs of leaves 1 through 4 along the path.
The only candidates for M are the four rows
12,23,34,14 in the table of 056br2 §3. Every subset
is allowed below.

Here p is the absolute dot product of the star centres.
By 056br2 (1), outside [1/8,7/8] the first condition
of §1 holds with Y = X. Inside this interval put u = 1/t₁
as in 056br2. Path reversal and simultaneous negation of
the transverse directions exchange the two stars and send
u to p³/u, so we can take 0 < u ≤ p^(3/2).

**Claim.** For every such p,u at least one of the conditions
in §1 holds for all four candidates together.

### Coordinates

Use orthonormal coordinates

    X,    (U+V)/√(2(1+p)),    (U−V)/√(2(1−p)).

The rows in 056br2 have dot products (h,b,c) on X,U,V.
Reorient the second row, 23, by negating all entries, so
b ≥ 0 and c ≤ 0 throughout. The last orthonormal coordinate
is then positive. After rescaling to one there, write
the coordinates of a candidate as (x,y,1). We have

    x = √(2(1−p)) h/(b−c),
    y = √((1−p)/(1+p)) (b+c)/(b−c).

With Y proportional to an integer vector (a,d,e) the
squared inner product to test is

    (ax+dy+e)² / ((a²+d²+e²)(1+x²+y²)).                             (1)

### Interval verification

Run `python3 -B star_band.py` here with assertions enabled.
The [checker](star_band.py) uses the same four rows as
[056br2](star_slab.py) on a dyadic division of

    [1/8,7/8] × [0,1].

Discard boxes strictly above u = p^(3/2). On each remaining
box bound x,y separately. The absolute values of h,b,c
are nondecreasing in p,u. For the ratio (b+c)/(b−c) use
that it is nondecreasing in both b,c on b ≥ 0, c ≤ 0.
The square roots are enclosed by integers at scale 10⁹.

The checker tries directions based on the approximate unit
rays at the centres of the coordinate intervals, then
bounds (1) on the whole box directly. For the upper bound
take the largest possible absolute linear form divided
after squaring by the lower bound on the denominator.
For the lower bound do the reverse. Only directions
certifying all four rows with the same inequality are
used.

    band 1133 cap 447

This proves the claim on 1,580 rectangles and settles
the final case of 056br2.
