# A private base at eleven needs five blockers through order thirty

**Theorem, computer-assisted.** Suppose a family of at most thirty
real rays in dimension three has exactly eleven geometric bases and
is uncolourable. Enforce all perpendicular pairs and all geometric
triples. Every base consisting of three private rays has at least
**five** perpendicular pairs going outside the base.

A private ray occurs once. After discarding rays outside all bases
every private ray has at least one such extra neighbour. Indeed
deleting its base leaves ten bases, colourable by
[036](../frame-average/036-ten-bases-always-colour.md). A ray
without extra neighbours could be selected to restore the deleted
base if necessary. Thus [057l](057l-three-signed-winners.md)
excluded three outgoing pairs, for any order. The new case is a
private base with degrees **3,3,4**.

The extra difficulty is that at the last slot there are now
**two alternative winners**. We use a bound for two winners at
small overlap, then a different sector estimate when the forced
winners make sufficiently large angles with the third axis.

## 1. Four blockers at three axes

Let E be the private base and use its three directions as axes
e₁,e₂,e₃. Suppose e₁,e₂ have just one extra neighbour x₁,x₂
respectively and e₃ has two, denoted y₁,y₂. These four blockers
are distinct by uniqueness of the common perpendicular of two
axes. We can assume every ray occurs in a base by the preceding
reduction.

Delete E including its three rays. The other ten bases B force
both x₁,x₂ to one in every colouring and require at least one
of y₁,y₂ to be selected. Otherwise we could restore E. By
[057j](057j-ten-bases-cannot-force-a-clifton-pair.md),

    |x₁·x₂| > 1/3.

All representatives are unit. By
[027c](../zero-arcs/027c-nine-required.md) every ray is private
or belongs to two bases, in which case call it a centre.
Write e for the number of centres among x₁,x₂ and z for the
number among y₁,y₂. At a uniform direction p let a ray win
if it has greatest absolute projection in any of its bases.

Write J in units of 10⁻⁷ for the probability of the event

    x₁ and x₂ win and at least one of y₁,y₂ wins.

Orient the axes and x₁,x₂ to have

    x₁ = (0,c₁,b₁),       x₂ = (c₂,0,b₂),       bᵢ,cᵢ > 0.

None can vanish since the blockers are outside E.
Then b₁ b₂ > 1/3. In the event counted by J, the projections
of the xᵢ have the same sign. Indeed opposite signs and absolute
values at least a = 1/√3 would give x₁·x₂ ≤ 1/3. Reverse p if
necessary so both projections are positive. Now p₃ > 0.
Otherwise

    p₁²+p₂² ≥ (1/c₁²+1/c₂²)/3 ≥ 2/(3(1−b₁ b₂)) > 1.

The next two sections give these combined upper bounds on J.

| e | z = 0 | z = 1 | z = 2 |
|---:|---:|---:|---:|
| 0 | 774868 | 866640 | 1000672 |
| 1 | 916333 | 987066 | 1057798 |
| 2 | 916333 | 987066 | 1080086 |

## 2. A small coefficient

If cᵢ ≤ 17/100 for either i then both yⱼ have absolute inner
product at most 17/100 with xᵢ. For two winners at such overlap,
the probability that both win, measured in the same units, is
at most the **average** of two prices, one per ray,

    387434 at a private ray,    528899 at a centre.              (1)

Here are details of the change to
[055c §2](../pentagon-types/055c-ten-bases-cannot-force-a-clifton-pair.md).
In their equatorial azimuth split, let s ≤ π/2 be the separation
of the two rays. For a fixed angle of the mate frame, let g(λ)
be the nonincreasing upper envelope of the length available in
signed height at azimuth λ. At a centre take the upper envelope
of the length of the union for both frames. The contribution at
that end is bounded by

    (∫_[s/2,R] g + ∫_[(π−s)/2,R] g)/(2π),       R = atan √2.

Both intervals are nonempty. This expression is largest at the
least permitted s, since extending the longer interval adds a
part with larger values than those removed from the shorter one.
At cos s = 17/100 the lower limits in tangent coordinates t
are √(83/117) and √(117/83).

Use the same 192 intervals of t and 96 intervals for the mate
angle tangent as in 055c. Its [slice calculation](../pentagon-types/joint.py)
encloses the signed heights. Charge each t interval for its
length above each of the two lower limits, with the limits
rounded down, using the left endpoint for 1/(1+t²). Then take
the suffix maximum of heights as before. The two prices in (1)
include the factor of two to allow averaging the two ends.

Apply (1) separately to xᵢ,y₁ and xᵢ,y₂. A union bound gives

    J ≤ 2·387434 + (2 min(e,1)+z)(528899−387434)/2.               (2)

## 3. Both coefficients at least 17/100

Partition by the winning axis in E. Use the three intervals

    [0.17,0.20],   [0.20,0.30],   [0.30,1]

for each cᵢ, allowing either choice at a common endpoint.

### First two sectors

When e₁ wins E we have p₁ > 0. Otherwise |p₁| ≥ p₃ implies

    a ≤ c₂ p₁+b₂ p₃ ≤ (b₂−c₂)p₃
      ≤ (√(1−0.17²)−0.17)/√2 < a,

using p₃ ≤ 1/√2. Similarly p₂ > 0 when e₂ wins. Thus in
either sector the corresponding contact has a fixed relative
sign. The proof of [057l §1](057l-three-signed-winners.md)
bounds the contribution by half the sum of its one-sided
comparison costs.

At xᵢ use 155524 if private and 234938 if a centre. At eᵢ
the blocker makes angle asin cᵢ with the third axis.
Use the following bounds in the three intervals respectively,

    86000,     133000,     155524.

For the first two use the bound 420000 β from 057j §4 and
asin c ≤ c/√(1−c²). For the third use the uniform bound.
Each forced centre therefore adds 39707 to the estimate.

### Last sector

Put t = p₃, h = √(1−t²), r = t/h. Necessarily

    a ≤ t ≤ √(2/3).

The lower bound comes from e₃ winning, the upper from one
winner perpendicular to it. We have oriented p to positive
third coordinate. The area measure is dt times horizontal
azimuth length divided by 2π.

In each quadrant write

    p₁ = ±h cos φ,     p₂ = ±h sin φ,     0 ≤ φ ≤ π/2.

That e₃ wins E and that the xᵢ have projections at least a gives

    acos(min(1,r)) ≤ φ ≤ π/2−acos(min(1,r)),
    ±cos φ ≥ u(c₂,t),       ±sin φ ≥ u(c₁,t),
    u(c,t) = (a−√(1−c²)t)/(c√(1−t²)).                            (3)

The signs are those of p₁,p₂ respectively. Let W be the sum
of the four allowed lengths. For fixed t the function u increases
in c, by t/√(1−c²) ≥ a, so replace c by its interval's lower
endpoint. At these endpoints u decreases in t since
a t < √(1−c²).

We need another bound for the winning yⱼ. For a fixed sign of
its projection write θ for azimuth relative to the corresponding
choice of yⱼ. Set

    W₂ = 2 acos(1/√(3(1−t²))).

This bounds the length by requiring projection at least a.
With the two mates of yⱼ oriented to have third coordinates
c,d ≥ 0, c ≥ d, c²+d² = 1, use also

    W₃ = [acos(rc/√(1+d²)) + acos(rd/√(1+c²))
          − atan d − atan c]₊.

Take zero if an arccosine argument exceeds one. Indeed choose
the sense of azimuth so that the mates have signed horizontal
components d,−c perpendicular to yⱼ. Winning implies
cos θ ≥ rc+d sin θ and cos θ ≥ rd−c sin θ, giving the two
one-sided bounds as in
[055d §2](../pentagon-types/055d-three-forced-winners.md).

Let P bound min(W₂,W₃) uniformly over the mate orientations.
For a centre use C = min(W₂,2P) since either base may be won,
with the same height requirement. Summing both signs and both
possible winners gives a total length bound

    min(W, 2((2−z)P + z C)).                                    (4)

### Directed evaluation

Use height intervals of length 1/2000, angular units π/4096,
and intervals of length 1/512 for d². Keep all height intervals
meeting the necessary range. For W₂,W₃ use the lower endpoint
of t and minimise the arguments and subtracted arctangents over
each d² interval as in 055d. Use the upper endpoint of t for
(3), taking the lower bin endpoints of c₁,c₂. For the threshold
u, round its numerator down with integer square roots at scale
10⁹. Round the denominator up for a nonnegative lower numerator
and down otherwise. Use the cosine bounds of
[three_sectors.py](../pentagon-types/three_sectors.py) for all
interval endpoints. A negative signed cosine requires a lower
bound on φ. A positive signed cosine requires an upper bound.
Reflect these intervals for the signed sine.

Integrate (4) by upper sums and add the bounds for the first
two sectors. Maximising over the six unordered pairs of bins
gives

    J ≤ [730728, 866640, 1000672] indexed by z, plus 39707 e.

Taking the larger bound here and in (2) gives the table in §1.

## 4. Conflict cost and the sharing graph

Let w be the number of centres in B. Its covered order is
30−w. It is at most 27 and at least 23 by the forced-one bound
[037b](../prescribed/037b-forced-one.md), so 3 ≤ w ≤ 7.

Apply the comparison inequality 055d (3). Its proof uses the
same selection here, namely every centre winning at least once
and private winners in still unhit bases. Unless a conflict
occurs, all selected rays give a colouring of B, so the joint
event of §1 occurs. This is the only change needed in that
inequality. In particular the k bounds invoked there still
follow from the original eleven bases through order thirty.

Form the graph H on the ten bases, with one edge for each
centre joining its two bases. Its maximum degree is three.
It has no triangle, since the three common rays would form
a geometric base, forcing one of the original three bases
to coincide with it. A quadrangle would be a quadrangle of
rays, also impossible.

For an edge of H take its type to be the degrees of its two
endpoints minus one, in descending order. Use the centre table
T of 055d §3 and its notation m,q for the number of extra
neighbours and the centres among them. Write b for the sum of
the two digits of the type and k = b+m+q. For each type take
the maximum S of

    T − 44920(b+3m+q) + 2860(w−1)[k ≤ 2].

The final term covers 5720 times the number of pairs of centres
with k ≤ 2 in 055d (3). Thus S for the six types is

| 00 | 10 | 11 | 20 | 21 | 22 |
|---:|---:|---:|---:|---:|---:|
| 168280+2860(w−1) | 216910 | 293300 | 243650 | 327880 | 470320 |

Let U count disjoint pairs of bases in B without a perpendicular
contact. The substitution of 055d §4, keeping the term in U,
now gives the necessary bound

    J ≥ −98150 + 488280 w − Σ_edges S + 73990 U.                (5)

Indeed the other terms on the upper side of 055d (3) after
substitution are 78750 + (30−2w)·199220 + 2·44920(45−w)
minus 73990 U.

### Restricting e,z and U

The e centres among x₁,x₂ have no shared mate, by 027c on the
other ten bases. Hence they must use type 00. When both y₁,y₂
are centres, their edges of H must be disjoint and no other edge
can meet both. Indeed the yⱼ cannot be orthogonal, since together
with e₃ they would form a second geometric base through that
private ray. And a common neighbour of the two in B would be
their unique common normal e₃.

Find the largest independent set of H for which no outside
vertex has three neighbours in the set. These are disjoint
bases with no orthogonal triple assembled across three of them,
since every geometric base occurs in the original eleven.
If the size is at least eight we have U ≥ 4 by
[057k](../frame-cliques/057k-eight-frames-and-four-more.md).
If it is seven use U ≥ 2 by
[057h](../frame-cliques/057h-two-missing-contacts.md).

One extra observation applies when H consists of three disjoint
edges and isolated vertices and z = 2. At least one of the four
cross pairs between the two bases through y₁ and the two through
y₂ lacks a contact. This is the slope argument of
[057e §6](../frame-cliques/057e-seven-dense-frames.md), since the
common normal e₃ is outside B. With λ = |y₁·y₂| in (0,1),
the two positive slope parameters r of the first pair of mate
frames are distinct. A contacting frame in the second pair must
have parameter in {λr,r/λ}. These two sets intersect in at most
one value. Now select one endpoint of each edge of H and all four
isolated vertices, avoiding an endpoint of the missing cross
contact. These seven bases already miss two contacts by 057h,
so **U ≥ 3**.

## 5. Final check

For each w generate the ten-vertex graphs H with w edges,
maximum degree three and girth at least five. Use
[bases_thirteen.py](../odd-holes/bases_thirteen.py) with
multiplicity bound two. The connected parts are grown one edge
at a time, either adjoining a leaf or joining old vertices at
distance at least four. These suffice by deleting leaves or cycle
edges. The adjacency key only identifies isomorphic graphs.
Combine components in sorted order and pad with isolated vertices.

For each H try the z edges for y₁,y₂ subject to §4. From the
remaining type 00 edges allow any e from zero up to the smaller
of two and their count. In every case the lower bound (5) exceeds
the upper bound in §1.

| w | Graphs | Smallest excess |
|---:|---:|---:|
| 3 | 4 | 5604 |
| 4 | 7 | 67444 |
| 5 | 14 | 157328 |
| 6 | 26 | 181778 |
| 7 | 45 | 227018 |

For example, the smallest excess uses three isolated edges,
e = z = 1 and U ≥ 2. The bounds on J are 992670 from below and
987066 from above.

Run `python3 -B four_blockers.py` from this directory.
[The checker](four_blockers.py) performs both angular estimates
and the graph counts with integer arithmetic. The comparisons
and contact bounds from 055d, 057h and 057k use their own checks.
