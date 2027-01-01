# Five selected rays cannot have the 2,1,1 pattern with both signs positive

Take finitely many distinct real rays in dimension three,
all perpendicularities and a list of orthogonal triples.

**Hand theorem.** Suppose five independent rays meet every
listed basis except F. Suppose two block one axis of F,
one blocks each of the other axes, and one is interior
relative to F. If the two blockers in the same plane
have the same sign of the product of their two nonzero
coordinates, the system is colourable.

In particular any uncolourable example of the 2,1,1 row in
[064p](064p-blockers-by-octants.md) needs **opposite signs**
in the double group. No bound on the number of rays or
listed bases enters the proof. The main new ingredient is
a way to drop a single blocker together with both members
of the double group, choosing the axis blocked by that group.

## 1. Notation and the two witnesses

Suppose there is no colouring. Take F as the coordinate
axes, with the interior E positive. By 064p we may write
the five selections as

    A = (0,1,u),    B = (1,0,v),    E = (1,y,z),
    Cₛ = (1,s,0),   Cₜ = (1,t,0),   0 < s < t,

where u,v,y,z > 0. Put

    x = 1/t,         w = uv,          H = 1+u²,       J = 1+v²,
    a = u²/H,        b = v²/J,        p = w/H,        q = w/J,
    r = u(z−uy)/H,   l = v(z−v)/(yJ), g = y−z/u.

In particular pq = ab < 1 and sx < 1. Exchanging the
first two axes acts by

    u ↔ v,      s ↔ x,      y ↦ 1/y,       z ↦ z/y,
    a ↔ b,      p ↔ q,      r ↔ l.

We have z > min(uy,v) by [064r §1, §4](064r-three-sectors.md).
A right angle between the projections of two of B,E,Cₛ,Cₜ
onto A⊥ is necessary by
[064m §1](064m-five-for-one-miss.md). For projections here
E is equivalent to C_g since E−C_g is a multiple of A.
The right angle requires either

* one of s,t,g equal to 1/p, or
* g negative and one of s,t equal to 1/r.

Indeed the alternative to using B is that the product of
two of s,t,g equal −1/a. The exchanged statement holds at B.

We will use

    D = (1+x²)(1+s²),        R = (x+s)/D < 3/4.                    (1)

For the bound use D ≥ 1+(x+s)²/2 and 1/√2 < 3/4.

## 2. Two tests changing two selections

We use the extension test of
[064n §2](064n-three-blockers-in-one-plane.md). To drop
two centres, retain the other three and add an axis
compatible with them. Use projected ratios α,β at the
dropped centres, relative to their common normal, and
let c be the cosine between the two directions of projection
as there. We need all common-normal coordinates nonzero
and all products αα′, ββ′, cαβ′ strictly above −1,
including products coming from the same prescription.

### Drop both C rays and take e₃

When z ≥ v a colouring follows if

    w > R,            vz > R(y−s).                              (2)

Indeed on the plane of leaves through Cₖ, k in {s,t},
take the direction (k,−1,0)/√(1+k²). After removing
the denominator √(1+k²), the ratios of A,B,E are

    −1/u,     k/v,     (k−y)/z.

Thus positive values before division are at most k/v
and negative magnitudes at most max(1/u,(y−s)/z).
The four factors involving the horizontal parameters
in the product tests are

    s/(1+s²),    t/(1+t²),    s(1+st)/[(1+s²)(1+t²)],
                              t(1+st)/[(1+s²)(1+t²)].

The last is R and is largest, proving (2).
When g ≤ s the second inequality follows from the first.

### Drop A,Cₜ and take e₁

Define the quantities

    J_A = 1−a sx−ps(1+x²),
    F_A = (1−xy)(1−a sx) − suz(1+x²)/H
        = 1−xy−s[a(x+y)+r(1+x²)].

The following conditions suffice for a colouring.

    g ≤ s,             J_A > 0,            F_A > 0.                (3)

To check this, use the common normal (ut,−u,1) and the
formulas of 064r §3 with t as the dropped parameter.
All common-normal coordinates are positive. Write
h = √H, m = √(1+t²), c = t/(hm). Then

    α(Cₖ) = −(H+u²tk)/(hu(t−k)),       β(Cₖ) = −1/(mu)
    α(B)  = α(C_{−v/u}),              β(B)  = (w m²−t)/(m(ut+v)),
    α(E)  = α(C_g),                    β(E)  = (y−t+um²z)/(mu(t−g)),

using k = 0 for e₁. Over k ≤ s the first ratio decreases
from the unattained limit ut/h to its negative minimum
at s. Positivity of J_A and F_A gives ps < 1, rs < 1
and y < t. Hence the α products pass, since for k ≤ s

    sign(1+α(Cₛ)α(Cₖ)) = sign(1+a sk).

The β ratios lie between −1/(mu) and the strict upper
bound mu, giving the β products. Positive α times negative
β is safe because c ut/h < mu. For negative α times
positive β we need only 1+cα(Cₛ)β(B) and
1+cα(Cₛ)β(E) positive. Clearing positive denominators
gives respectively J_A > 0 and F_A > 0, as claimed.

Write J_B,F_B for the exchanged expressions. The first
condition in the exchanged test is (v−z)/(vy) ≤ x, so
it is automatic for z ≥ v. If g ≥ s then y > s and

    F_B ≥ (1−s/y) J_B,

by z ≤ u(y−s). Thus for g ≥ s and z ≥ v we need
only J_B > 0 to succeed at B.

## 3. Drop A and both C rays and take e₃

Here z > uy. Put

    M = max(ut, H/v, H/(z−uy)).

A sufficient condition for colourability is

    z > (y−s)(u+tM)(1+st)/[(1+s²)(1+t²)].                        (4)

In particular we succeed whenever y ≤ s.

Retain e₃,B,E. For the three dropped centres use the
following closed right-angle sectors in their respective
perpendicular planes.

    A       (X,−u,1)       −H/L ≤ X ≤ L
    Cₖ      (kQ,−Q,1)      −1/[(1+k²)Bₖ] ≤ Q ≤ Bₖ,      k = s,t.

The two endpoints in each row are perpendicular, so each
listed pair offers a slot in the sector. Choose L slightly
above M. For this L first take the limiting values

    Bₜ = (u+tL)/(1+t²),     Bₛ = Bₜ(1+st)/(1+s²).

We will increase Bₜ slightly and then choose Bₛ slightly
above its corresponding value in the second formula.
Here are the strict inequalities that this permits.

* The C sectors are mutually compatible provided

      Bₜ(1+st)/(1+s²) < Bₛ < Bₜ(1+t²)/(1+st).

  There is slack at the upper end since s ≠ t.
* The A sector is compatible with each C sector if

      (u+kL)/(1+k²) < Bₖ,        Bₖ(kH−uL) < L.

  These come from 1+Q(u+kX) > 0. For the first comparison
  at s there is slack already at the limiting value,
  since (t−s)(L−ut) > 0. At t the second comparison
  follows from

      L(1+t²)−(u+tL)(tH−uL) = (L−ut)(H+utL) > 0.

  Hence the second comparison at s holds too, since

      (1+s²)(tH−uL)−(1+st)(sH−uL) = (t−s)(H+suL) > 0.

* The A sector is compatible with B,E since
  L > H/v and L > H/(z−uy). For the C sectors we need

      (1+k²)Bₖ > k/v,        (1+k²)Bₖ > (k−y)/z,
      Bₖ(y−k) < z.

  The first two follow from L > 1/v and L > 1/z
  and the preceding lower bounds on Bₖ. For the last,
  only k = s matters since Bₛ > Bₜ. This is precisely
  the slack from (4) at the limiting values with L = M.

Every chosen ray also has positive third coordinate.
Thus the indicated perturbations work by continuity.
Within a plane choices from different pairs cannot conflict
since a leaf has a unique mate there. This proves (4).

## 4. A first range by monotonicity

Suppose

    z ≥ v,       g ≤ s,       x ≤ p,       s ≤ q,       z ≤ uy+v. (5)

Then r ≤ p and l ≤ q. Failure of (2) forces w ≤ R.
For F_A we may replace r by p and then increase x,s
to p,q respectively to obtain a lower bound. This gives

    F_A ≥ 1−pq(1+p²+a)−y(p+qa)
        = (1−ab)[1−(up)²−wy].

Likewise J_A ≥ (1−ab)[1−(up)²]. Since up ≤ w/2 and
w < 3/4, both are positive if y ≤ 1 and (3) works.
Otherwise use J_B,F_B and 1/y < 1. This finishes (5).

In particular this covers max(uy,v) ≤ z ≤ uy+v.
Indeed g ≤ 0 and its exchanged counterpart is also
nonpositive. The two right angles of §1 then require a
parameter at least 1/p and a parameter at most q,
which must be t and s respectively since 1/p > q.

## 5. The range z > uy+v

Here r > p and l > q. By 064r §2,

    s < 1/r,       t > l.

Indeed the U,L there are respectively r+a(1+y²+z²)/y
and l+b(1+y²+z²)/y. Thus the witnesses in §1 must be
at t and s respectively, giving

    p ≤ x ≤ r,              q ≤ s ≤ l.

Again (2) gives w ≤ R. In (4) we have M = H/v,
since x ≥ p and z−uy > v. Its failure, together with
failure of the exchanged test, yields

    vz ≤ (y−s)R(H+wx),       uz ≤ (1−xy)R(J+ws).                   (6)

In particular s < y < 1/x. Write

    d = 1−sx > 0,     e = x+s,      D = d²+e²,      N = D−d.

From x ≤ r and s ≤ l we have

    uz ≥ Hx+u²y > Hx+u²s,        vz/y ≥ Js+v²/y > Js+v²x.

Add these inequalities and use (6), with 1−xy < d
and 1−s/y < d. Multiplying by D/e gives

    D(1+u²+v²) < d(2+u²+v²+we),
    N(u²+v²) < d(1+we)−N.                                      (7)

Since z > v, J_A ≥ F_A. Thus failure of (3) forces
F_A ≤ 0. Likewise F_B ≤ 0. The first says

    (1−xy)(1+u²d) ≤ suz(1+x²).

Use (6), cancel 1−xy and multiply by 1+s². Rearranging
this and the exchanged inequality gives

    d[1+u²(1+s²)] ≤ se(v²+ws),
    d[1+v²(1+x²)] ≤ xe(u²+wx).

But N = x²+s²+sx+s²x² exceeds both se and xe. Hence
summing and using (7),

    2d < N(u²+v²)+we(x²+s²)
       < d−N+we(d+x²+s²)
       < 2d,

since we ≤ e²/D < 1. This contradiction settles the range.

## 6. The intermediate range

It remains, after exchanging coordinates if necessary, that

    v < z < uy.

At B the right angle requires one parameter in {q,l}
with l < q. At A the angle requires one parameter equal
to 1/p or else g = 1/p.

If g = 1/p, then y > 1/p. Unless t > y, the exchanged
version of (4) succeeds. Hence t > y > 1/p > q.
In the other case t = 1/p > q. Thus in either case

    s in {q,l},       x ≤ p,       y < t,

where y < t again follows from the exchanged (4).
If g ≤ s then (5) applies. Assume g > s.

Failure at B in §2 now requires J_B ≤ 0, that is

    1/p ≤ t ≤ bs+q(1+s²).

Replacing s by q gives

    0 ≥ 1−pq(1+q²+b) = (1−ab)[1−(vq)²].

Consequently u ≥ 1/b and w ≥ v+1/v ≥ 2. Failure of
(2) requires

    vz ≤ R(y−s).                                                 (8)

### If s = l

Then vz = v²+yJs, so (8) and R ≤ s+x give

    v²/y + v²s < x < 1/y.

This forces v < 1, b < 1/2 and s < x/v² ≤ p/v² < 1/w ≤ 1/2.
But now

    p[bs+q(1+s²)] ≤ ab[b+1+s²] < (1/2)(1/2+1+1/4) < 1,

contradicting the bound on t.

### If s = q

Drop A,B and retain e₂,E,Cₛ,Cₜ. We use 064r §1 with
common normal (v,u,−1). All common-normal coordinates
are positive since g > s. The two ratios at Cₖ are

    α(Cₖ) = (H−wk)/(√H(v+uk)),    β(Cₖ) = (w−Jk)/(√J(v+uk)).

Use k infinite for e₂. For E the first ratio uses g and

    β(E) = [u(v−z)−Jy]/[√J(v+uy−z)] < −√J/u.

Thus all β are nonpositive since s = q. The α range is
from −v/√H to α(Cₛ) < √H/v. With c = w/√(HJ),
the only test remaining is 1+cα(Cₛ)β(E) > 0.
Clearing denominators, it suffices to have

    u³y > (H+u²/J)(z−v).

Failure implies

    vz/y > w/(1+1/u²+1/J) ≥ w/2 ≥ 1,

since 1/u² ≤ b² and 1/J = 1−b. This contradicts
(8) and finishes the proof.
