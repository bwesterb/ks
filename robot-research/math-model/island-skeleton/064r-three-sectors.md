# Dropping three centres at a missed basis

This note gives hand restrictions on the 2,1,1 row of
[064p](064p-blockers-by-octants.md). They use only the
five rays and the missed basis. In particular no count
of auxiliary bases is needed. The 2,1,1 case in general
remains open here.

Suppose an independent selection meets all listed bases
of a real three-dimensional system except the coordinate
basis. As always impose every perpendicular pair.
With two single blockers, one interior, and the remaining
blockers all in the xy plane, write the selection as

    A = (0,1,u),    B = (1,0,v),    E = (1,y,z),
    Cₜ = (1,t,0) for t in D.

We can assume u,v,y,z > 0 and some t positive in any
counterexample by 064p. The 2,1,1 case has two parameters
in D. Unless otherwise stated the size of D is arbitrary.
Exchange of the x and y axes acts by

    u ↔ v,      (y,z) ↦ (1/y,z/y),      t ↦ 1/t.

Here are the first consequences for an uncolourable system.

* If **all parameters in D are positive**, then
  z ≥ min(uy,v). If D has just two elements the
  inequality is strict.
* If all are positive and z > max(uy,v), then
  min D ≤ 1/U and max D ≥ L where

      U = u[u(1+z²)+yz] / [y(1+u²)],
      L = v[v(y²+z²)+z] / [y(1+v²)].

  Thus at large z the horizontal blockers must reach
  both close to the x axis and close to the y axis.
* If there is a **unique positive parameter** s, then
  y < s forces z < uy, and y > s forces z < v.
  In particular for z ≥ max(uy,v) we need y = s.

The main additional method is §2. Choose a right-angle
sector in each of three planes. If vectors from different
sectors have positive inner product we can fill all three
stars independently.

## 1. Keeping E

Write h² = 1+u² and j² = 1+v², using positive square
roots. First suppose all t are positive. As in
[064n §2](064n-three-blockers-in-one-plane.md) drop A,B.
Take common normal (v,u,−1). The projected ratios at
the two stars are

    a(Cₜ) = (h²−uvt)/(h(v+ut)),    b(Cₜ) = (uv−j²t)/(j(v+ut)).

For E we get the same first ratio at t = y−z/u and
the same second ratio at t = yv/(v−z), taking the limit
for the second if z = v. For z ≤ min(uy,v) both effective
parameters are nonnegative, with the first finite and
the second positive or infinite. All ratios then lie in

    −v/h ≤ a ≤ h/v,        −j/u ≤ b ≤ u/j.

The mixed products in 064n (2) have factor p = uv/(hj).
The two extreme negative products after multiplication
by p are −1 and −p², with −1 requiring a = h/v and
b = −j/u.
For z < v add e₁, whose ratios are those at t = 0.
Then the lower endpoints in the display are absent.
For z < uy we can instead use e₂ at t infinite, and
the upper endpoints are absent. In either case all the
tests are strict, giving a colouring.

There is another easy sufficient condition. If u,v ≥ 1
and z ≥ max(1,y), select e₃,A,B,E. For each Cₜ let
Wₜ = (−t,1,0)/√(1+t²). In its remaining pairs the slopes
along Wₜ have product −1. Take a shorter slope. The
absolute projected ratios of A,B,E are less than one,
since their numerators are

    1/u,     −t/v,     (y−t)/z

over the common denominator √(1+t²), and t > 0.
Thus all choices are compatible, also across different
lines since those have absolute inner product below one.

## 2. Three sectors

Assume all t positive and suppose

    z > uy,       y²+z² > vz,       max D < L.                     (1)

We prove colourability. Choose e₁ and all Cₜ. Write
R = y²+z². Take a number q such that

    y j²/(vR+z) < q < min(y/z, v/max D).

The interval is nonempty by (1). For A,B,E use the
following orthogonal endpoints in their respective
perpendicular planes.

| Centre | First endpoint | Second endpoint |
|:---|:---|:---|
| A | (1,0,0) | (0,u,−1) |
| B | (v,−q,−1) | (qv,j²,−q) |
| E | (0,z,−y) | (R,−y,−z) |

In each plane take the sector of nonnegative combinations
of its two endpoints. The product of any endpoint
with either endpoint of another plane is positive with
the sole exception of the two first endpoints for A,E.
Indeed the two checks from A and B involving the second
endpoint of A give 1−uq and uj²+q, both positive since
q < y/z < 1/u. The products with E from that endpoint
are uz+y and z−uy. Finally the four products from B
with E are

    y−qz,       vR+qy+z,       j²z+qy,       q(vR+z)−j²y.

Each Cₜ has positive product with all these endpoints.
Use qt < v and t < L < R/y, the last strict inequality
following from R > vz.

Each listed pair in a plane has a slot in its sector,
since two perpendicular rays have direction angles
differing by 90° modulo 180°. At the boundary the pair
consists of the two endpoints. Choose e₁ at such a pair
for A, and the second endpoint for E. This avoids every
possible zero between different planes. Pairs in one
plane cannot conflict, since a leaf has a unique mate
there. This gives the colouring.

Exchanging x,y gives the other test, proving the second
consequence stated above.

## 3. Dropping A and a positive horizontal blocker

Let s > 0 be in D. Drop A,Cₛ, prescribing e₁, B, E
and all other horizontal blockers. Write

    g = y−z/u,    m = √(1+s²),    p = s/(hm),    H = (us,−u,1).

Here H is a common normal of the two dropped centres.
Use projected ratios a,b in the notation of 064n §2.
For e₁ use t = 0. We have

    a(Cₜ) = −(h²+u²st)/(hu(s−t)),       b(Cₜ) = −1/(mu),
    a(B)  = (uvs−h²)/(h(us+v)),         b(B)  = (uvm²−s)/(m(us+v)),
    a(E)  = a(C_g),                     b(E)  = (y−s+um²z)/(mu(s−g)).

Suppose all other t are negative, y < s and z ≥ uy.
Then g ≤ 0. The ratios satisfy

    −1/α ≤ a < α,     −1/β ≤ b < β,     α = us/h,    β = mu.

For the first interval use monotonicity on t ≤ 0 and
the two endpoints 0 and −∞. The value a(B) is that
at t = −v/u. For the second, b(B) lies strictly between
the bounds by substitution. For b(E), adding 1/(mu)
gives a positive multiple of z while subtracting it
from mu gives a positive multiple of s−y.

The two same-plane tests are strict. Since pβ = α and
pα < β both mixed tests are strict too. This proves
colourability. Exchange x,y for the other half of the
third consequence.

## 4. The tie in §1 for two positive parameters

Suppose D has two positive members and z = v = uy.
If both u,v ≥ 1 we have the second test of §1.
Otherwise exchange axes to have v ≤ 1.

Failure of a single change at each of A and B requires a
right angle between the projections of two other centres
as in [064m §1](064m-five-for-one-miss.md). For A, the
projection of E is along e₁. None of the other projections
is perpendicular to e₁. Likewise at B using e₂.
Thus the angle tests of 064n (1) require the two distinct
parameters

    s = h²/(uv),      t = uv/j²,        t < s.

Use §3 dropping A,Cₛ. Here g = 0 and y = v/u < s.
The ratios a are nonpositive with a(B) = 0, the
smallest being a(Cₜ). Also

    −1/(mu) ≤ b ≤ b(E) < mu,

since uvm²−s = uv+u²s > 0 gives 0 < b(B) < b(E).
It remains to check 1+p a(Cₜ)b(E) > 0. Substitution
reduces this to

    h²s(s−y) > t[u²(s−y)+uz(1+s²)].

Divide the difference by h²s² and substitute s,t,y,z.
The result is

    ((1+u²)² − u⁴v² − u²v⁴ − v⁴) / (h⁴j²) > 0,

using v ≤ 1. This gives the colouring.

## 5. A further necessary incidence at y = s

In the unique-positive case of §3 with y = s and
z ≥ uy, an uncolourable system must actually list

    Cₛ,    (−s,1,0),    e₃.

Indeed in §3 only b(E) = β changes the strict bounds.
It gives equality with a b ratio −1/β, or in a mixed
test with an a ratio −1/α. The two directions in Cₛ⊥ with
ratios β,−1/β are perpendicular, one being e₃, which is
the projection direction of E onto this plane.
To see that the displayed basis is needed, start with
the prescriptions of §3 and project onto A⊥ and Cₛ⊥
whenever the projection equals an available leaf. A
projection to the latter plane with ratio β or −1/β
would belong to that very basis. In its absence all
reached slopes in the two planes remain in the intervals
of §3 and both endpoints are absent in Cₛ⊥.
Indeed switching planes multiplies a ratio by p, and
any projection lying in neither leaf of a pair can be
ignored. If the common normal H occurs in the set one
may select it, so bases containing H can be omitted from
the projection procedure.

All reached leaves are now compatible with each other
and with the prescriptions. Indeed on a given plane
the ratio of every prescription projection times that
of every reached leaf exceeds −1. In A⊥ the upper
endpoint α is absent, and in Cₛ⊥ both endpoints are
absent from reached leaves. The same estimates apply
to leaves in a common plane, and the mixed estimates
use pβ = α with β absent. Fill the unforced
pairs with their shorter slopes as in
[091r §1](../cubic-zero/091r-seven-horizontal-centres.md).
This proves the incidence claim.
