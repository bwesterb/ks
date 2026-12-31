# Five more bases by choosing the old colouring on the sphere

**Theorem, computer-assisted.** Start with seven pairwise
disjoint real orthonormal bases all in contact. Require the
four transverse bases too. Any **five** further bases can be
required, still admitting a colouring with at most one 1 per
perpendicular pair. There is no ray bound.

Consequently any uncolourable family lacks a complete seven on
disjoint bases if either

* there are at most **sixteen geometric bases**, or
* there are at most **twelve listed bases**, with arbitrary
  further geometric bases.

In the latter case one can impose all four transverse bases in
addition to the list. In either case set unused rays to zero.
This improves the two ranges of
[056bp25](056bp25-seven-and-four.md) by one.

The method is a spherical average with a choice among many
colourings at every direction. It uses the geometry and
palette from [056bp23](056bp23-seven-with-all-contacts.md)
and [056bp24](056bp24-seven-and-three.md) and the harmonic
bound on five bases from
[057n](../frame-cliques/057n-five-further-bases.md).
The latter note assumes no transverse triples in its choice
of seven old bases. Here we use only its §1 for the five
new bases.

## 1. An extension criterion

Fix any old configuration and a finite palette of its valid
colourings. Choose a uniformly random projective direction d.
Depending on d, draw an old colouring or give up. Write δ for
the overall probability of giving up.

For **one** further basis F call its winner the slot of largest
absolute dot product with d, using unit representatives. Ignore
ties, which have measure zero in any given finite family.
Write C(F) for the probability of the following event.

* We got an old colouring, F contains no old selected ray, and
  its winner is perpendicular to an old selected ray.

Suppose B bounds the sum, over disjoint pairs of k further
bases, of the probabilities that their winners are perpendicular.
Then it suffices to have a number A with

    δ + k C(F) ≤ A    for every F,          A + B < 1.           (1)

Indeed the union bound gives positive probability of an old
colouring and no bad event among the k further bases or their
disjoint pairs. Call a further basis unresolved if it contains
no selected old ray. Its winner is compatible with every old
selection. In particular it cannot be an unselected covered
old ray, since such a ray has a selected old mate. Here the
old configuration is taken to consist of covered rays.

**Intersecting bases.** Process distinct winners at unresolved
bases from weakest to strongest, keeping each unless it clashes
with an already kept winner. Suppose a winner x is discarded
because of a kept y. Every unresolved basis that chose x has
to intersect any unresolved basis that chose y. Otherwise
there was a disjoint clash. Their common ray must be x or y,
since a third would force both bases to be the unique basis
on x,y and that ray. A basis that chose the weaker y cannot
contain x. Thus every basis that chose x contains y and is
still hit. This proves (1) with arbitrary sharing. The strict
ordering gives the restoration argument for any number of
further bases.

For k = 5, use B = 0.284075 by the fourth harmonic estimate of
057n §1. We certify **A = 0.711**. Hence the probability of
successful extension is at least 0.004925.

## 2. A finite choice of colouring at each direction

The old configuration is the unique complete seven, with its
eleven geometric bases on 21 rays. Use the 24 colourings
hitting all eleven, in the order of the palette in
[seven_plus_three.py](seven_plus_three.py).

Work in three cube charts according to the largest absolute
coordinate, making that coordinate positive. In cyclic order
write the projective direction as (1,x,y), with x,y between
−1 and 1. In each chart divide the square into N by N equal
pixels with N = 192. The distribution over the 24 colours and
giving up is constant on each pixel.

Here is its entire specification. The 1,288 fixed bases in
§3 are numbered starting at zero. Use their integer directions
as supplied, without normalizing them further.

1. For each of the 84 weighted trials in
   [seven_plus_five.txt](seven_plus_five.txt), find the slot
   of largest absolute product with the pixel centre, breaking
   ties by the first slot. Add the trial weight to each colour
   for which that slot would cause the event in §1. The score
   for giving up is the integer part of one fifth of the total
   trial weight.
2. With scores sⱼ, including giving up, choose t with
   Σⱼ max(0,t−sⱼ) = 10000. It suffices to start with all
   scores and compute t as (10000 + sum of retained scores)
   divided by their count, repeatedly removing scores at least
   t until none qualify.
3. Assign each action the integer part of
   P max(0,t−sⱼ)/10000 units out of P = 16384. Give the
   leftover units to giving up.

The choice is motivated by minimizing the worst conflict cost
over fixed bases. In exploratory optimization each trial weight
penalized colours failing that trial. At a given pixel the rule
in steps 2 and 3, before rounding, minimizes mean score plus
5000 times the sum of squared action probabilities. Weights
were found by numerical optimization on coarser grids. The
proof checks the final distribution directly. It needs no
optimality of the weights or accuracy of trial winners.

## 3. Covering all possible further bases

For a slot p let S(p) be the set of old rays perpendicular
to it. Given the three supports of F, the old slots can be
recognized from their supports since each has at least two
old perpendiculars. The mask for slot p consists of old
colours that select no slot of F but select some member of
S(p). This is exactly the event defining C(F) if p wins.
If all three slots are old, F is already hit.

The [exact generator](seven_plus_five.py) uses the field and
metric of 056bp23 and the one-square-root arithmetic from
[eight_exact.py](../frame-cliques/eight_exact.py). For diagonal
metric (a,b,c) the ordinary cross product multiplied
componentwise by (bc,ca,ab) gives a common normal. Below,
all statements about unit vectors and angles refer to actual
Euclidean coordinates after the diagonal metric is accounted
for.

### Fixed bases

* If some slot p has at least two old perpendiculars, it is
  one of the 96 normals determined by old pairs. If another
  slot has an old perpendicular q distinct from p, that slot
  is the common normal of p,q and the third slot follows.
  Deduplicate by unordered support triples. Any occurrence of
  the same triple would determine the same basis by these
  same two steps. There are 930 bases here.
* If all supports are singletons, their targets p,q,r are
  distinct and pairwise nonperpendicular. Indeed a repeated
  target makes a slot old, as does a square with two
  perpendicular targets, by uniqueness of a common normal.
  Solve for a slot u perpendicular to p. The second slot is
  normal to u and q. The third is proportional to
  u(u·q)−q(u·u) and must be perpendicular to r. Write u
  projectively as v+t w with v normal to p,q and w normal to
  p,v. The resulting condition
  (u·q)(u·r)−(q·r)(u·u) = 0 is quadratic with nonzero
  constant term. Include u = w when its leading coefficient
  vanishes. As in 057n the exact roots are filtered by the
  specified supports. This adds 358 bases.

### Families depending on one parameter

Use the following three groups.

* **Group 0.** There is a fixed slot p with at least two
  old perpendiculars, and any old perpendicular of either
  other slot is p itself. Only a win by p can contribute.
  Indeed, if p is old and selected, F is resolved, and
  otherwise the other slots have no selected perpendicular.
  Sweep the other two slots around each of the 96 choices
  for p.
* **Group 1.** Only one slot u has a nonempty support, a
  singleton i. Sweep u around i. To allow arbitrary mates
  of u, use a necessary condition for u to win. In any
  orthonormal basis u,a,b we need, writing X,Y,Z for
  absolute products of the direction with u,a,b,

      2X² ≥ Y²+Z².

  Hence 10X ≥ 7Y, 10X ≥ 7Z and 2X ≥ Y+Z. Use these linear
  inequalities in absolute products with a = i.
* **Group 2.** Two slots have singleton supports i,j, and
  the third support is empty. Again i,j must be distinct
  and nonperpendicular. For each of 168 unordered pairs
  sweep the first slot u around i. The other slots are the
  normal of u,j and the normal of u and that second slot.
  The masks of the first and second slots are the colours
  selecting i and j respectively.

A basis with all supports empty contributes zero. Special
angles giving extra perpendiculars belong to the case for
their actual supports. Allowing them in a sweep with fewer
marks is harmless for the stated case.

## 4. Angular intervals

All coordinates are stored as vectors scaled by Q = 10⁷.
Integer bisection with exact signs gives the integer part
of each absolute scaled unit coordinate. Its Euclidean
vector error in units 1/Q is at most 2. We use integer
error bounds in these units throughout.

For a sweep in an orthonormal pair e,f take the unit direction
of e+s f for −1 ≤ s ≤ 1 and repeat with e,f interchanged.
These cover the projective circle. Check subintervals
[(t−1)/k,(t+1)/k] starting with k = 16 and bisect as needed.
For a stored integer vector v, normalization divides Qv by
the integer part of its length and truncates components.
When this denominator is at least Q/2, the vector error
relative to exact normalization is at most 4, since
√3 + 2 < 4.

Normalize k e+t f from the stored vectors. Before normalization
the perturbation in the integer vector is at most 4k and the
exact length at least Qk. Normalization changes directions
by at most twice the perturbation divided by the exact length.
Together with the rounding error and the angular radius at
most 1/k this gives total error

    12 + ceil(Q/k).

Use the same bound on the perpendicular mate from k f−t e.

For the two normal operations in group 2 let a,b be the
input error bounds and v the cross product of the integer
representatives. The perturbation of v/Q in scaled units is
at most h = a+b+4. Indeed expand the difference using one
exact unit factor and one stored factor of length at most
1+4/Q, with input errors at most Q. Thus both unnormalized
lengths in scaled units are at least

    L = floor(|v|/Q)−h.

Normalization has error at most the perturbation divided
by the smaller length. This follows by expanding the squared
distance into the squared length difference plus the product
of lengths times squared unit distance. Use the output bound

    ceil(Qh/L) + 4.

Subdivide if L ≤ 0 or the bound exceeds Q/3. Each subsequent
stored vector, viewed at its own normalization, again has
length at most 1+4/Q in unscaled units.

## 5. Integrating a masked event

In a chart write D = (N,u,v) in cyclic order for the pixel
centre, with u,v odd and |u|,|v| < N. A point of the pixel
can vary each of u,v by at most one. Test each possible
winner i with each sign separately. For sign σ the four
halfspaces have normal vectors

    σ pᵢ ± pⱼ,        j ≠ i.

In group 1 use the eight halfspaces for its necessary
conditions instead. Take the linear combinations of stored
integer vectors and add the error bounds with absolute
coefficients. If the result has coordinates (a,b,c) in
chart order and error R, a necessary pixel test is

    (a+2R) N + b u + c v + |b| + |c| ≥ 0,

since the norm of the chart vector is less than 2N. For
each u these tests leave an interval of possible v indices.
Use prefix sums of upper pixel masses weighted by the
appropriate colour masks. All passed pixels are charged in
full for their masked probability, even when only part of
a pixel can contribute.

The projective area density on the chart is
f(x,y)/(2π) for f = (1+x²+y²)^(−3/2). Its mean f on a
pixel is at most its centre value plus 1/N². Indeed the
operator norm of the Hessian of f is at most 3. At squared
radius s the two eigenvalues are −3/(1+s)^(5/2) and
3(4s−1)/(1+s)^(7/2). The linear term averages to zero and
the mean squared distance to the centre is 2/(3N²).
Putting d = N²+u²+v² gives the pixel mass bound

    2N/(π d √d) + 2/(π N⁴).

Use 3.141 below π and floor(10000√d)/10000 below √d.
Round each summand up to units 10⁻¹². The final integer
unit after weighting is 1/(10¹² P). The check of (1)
uses the sum of the giving-up mass and five times the
basis event mass. Each angular subinterval must pass
individually.

## 6. Reproduction

Run in this directory with assertions enabled.

    python3 -B seven_plus_five.py > /tmp/ks-seven-five.in
    g++ -std=c++17 -O3 seven_plus_five.cpp -o /tmp/ks-seven-five
    cat /tmp/ks-seven-five.in seven_plus_five.txt | /tmp/ks-seven-five

The [integer checker](seven_plus_five.cpp) uses 128-bit
intermediates for square roots and products where needed.
It prints the following upper bounds. The table shows
exact integer units.

| Case | Bases or terminal intervals | Largest k | Upper bound |
|---|---:|---:|---:|
| Giving up alone | | | 2694486670708625 |
| Fixed | 1288 | | 11640924550582525 |
| Group 0 | 3116 | 32 | 11645274953567690 |
| Group 1 | 683 | 32 | 11634554301995405 |
| Group 2 | 15104 | 128 | 11648999103152650 |

The last four bounds include giving up. Each is below
0.711 × 10¹² P = 11649024000000000. No angular interval
reaches the implementation limit k = 1024. The check also
passes with undefined-behaviour sanitization.
