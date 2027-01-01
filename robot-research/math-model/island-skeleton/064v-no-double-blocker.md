# Five selected rays missing one basis cannot have a double blocker

Take finitely many distinct real rays in dimension three,
all perpendicularities and a list of orthogonal triples.

**Hand theorem.** Suppose five independent rays meet
every listed basis except F. If two block one axis of F,
one blocks each of the other axes, and one is interior
relative to F, the system is colourable.

Together with [064p](064p-blockers-by-octants.md) this
leaves **only one distribution** in an uncolourable system.
Exactly one selected ray blocks each of the three axes of F
and the other two selected rays are interior relative to F.
The number of bases through a selected ray is unrestricted.

The case of two blockers of like sign is
[064t](064t-positive-blockers.md). Here we treat opposite
signs. Two different uses of right-angle sectors help with
the exceptional cases. In §4 some of the endpoints themselves
are perpendicular to prescriptions or to other endpoints.
In §6 we choose the sectors so that every comparison is strict.

## 1. Coordinates

Assume no colouring. By 064p and 064t we can take F as the
three coordinate axes and the five selected rays as

    A = (0,1,u),    B = (1,0,v),    E = (1,y,z),
    Cₜ = (1,t,0),   C₋d = (1,−d,0),

with u,v,y,z,t,d > 0. Independence gives dt ≠ 1, dy ≠ 1.
We will use

    H = 1+u²,        J = 1+v²,       m = 1+t²,      n = 1+d²,
    P = H/u²,        b = v²/J,       T = H/(uv),    q = uv/J,
    g = y−z/u,       W = yv/(v−z) when z ≠ v.

Thus T = Pu/v > q = bu/v. Exchange of the first two
axes swaps u,v, inverts t,d, takes y,z to 1/y,z/y,
and g to (v−z)/(vy). Recall from
[064r §3](064r-three-sectors.md) that

    y < t   implies   z < uy,      y > t   implies   z < v.       (1)

The projections of two of B,E,Cₜ,C₋d onto A⊥ must be
perpendicular by [064m §1](064m-five-for-one-miss.md).
This requires

    one of t,−d,g equal to T, or two with product −P.            (2)

Indeed E projects just like C_g. At B, for z ≠ v,
the analogous condition uses t,−d,W and q,−b.
At z = v the projection of E lies on the second axis,
perpendicular to none of the other three projections.
Thus for z ≥ v the condition at B becomes

    t = q,       dt = b,       or      t = v(z−v)/(yJ).            (3)

## 2. Two changes at a time

We use [064n §2](064n-three-blockers-in-one-plane.md).
When dropping two selections, prescribe the remaining three
and an axis compatible with them. Use a common normal N
of the two dropped centres U,V and the projected ratios

    α(Y) = Y·(N × U) / (|U| Y·N),
    β(Y) = Y·(N × V) / (|V| Y·N),        c = U·V / (|U||V|).

If the denominators are nonzero and all products αα′, ββ′,
cαβ′ strictly exceed −1, we have a colouring. Both factors
can come from the same prescription. In the two rules
below we use N = (uk,−u,1) for the dropped A,Cₖ and
prescribe e₁.

* **Negative rule.** If d > v/u, z < v, t < T and g < T,
  drop A,C₋d.
* **Positive rule.** Suppose 0 < g < y < W < t and z < v.
  If g < T, dg < P and

      g < h(t) = H t² / [u²t + uv(1+t²)],

  drop A,Cₜ.

To verify these extensions of 064n, write M = √(1+k²).
For E, α(E) = α(C_g). From 064r §3,

    β(Cᵢ) = −1/(uM),        β(B) = [uvM²−k]/[M(uk+v)],
    β(E) = [y−k+uM²z]/[Mu(k−g)].

The sign of β(E)−β(Cᵢ) is the sign of k−g. That of
β(E)−β(B) is the sign of

    [k(z−v)+vy] / [(uk+v)(k−g)].

Thus in each rule β(E) lies between β(Cᵢ) and β(B).
For the positive rule apply 064n with remaining parameters
−d and g. For the negative rule apply it with t and g
when g > 0. If g ≤ 0 then −v/u < g ≤ 0 since z < v.
The first ratio

    α(Cᵢ) = −(H+u²ki)/(√H u(k−i))

at g is between the ratios at 0 and −v/u, those of e₁
and B. So it suffices to use the negative rule of 064n
with just t remaining. The interval comparisons preserve
all the strict product tests since both extrema of each
ratio are already covered.

### Dropping both horizontal blockers

Here we select e₃. Removing the denominators √m and √n,
the respective ratios at Cₜ and C₋d are

| Prescription | First | Second |
|:---|---:|---:|
| A | 1/u | 1/u |
| B | −t/v | d/v |
| E | (y−t)/z | (y+d)/z |
| e₃ | 0 | 0 |

Use c = (1−dt)/√(mn).

## 3. Between the two heights

Assume first min(uy,v) ≤ z < max(uy,v). By exchange
take v ≤ z < uy. Then y ≤ t by (1), so 0 < g < t.

If t > q, (3) forces dt = b, since v(z−v)/(yJ) < q.
Thus d < v/u and we can use the exchanged negative rule
of §2. Indeed the exchanged g is nonpositive.

If t ≤ q < T then (2) forces dt ≥ P > 1, so d > v/u.
Use the horizontal test of §2. In the first column
the largest negative magnitude is t/v since y ≤ t
and z ≥ v. The same-plane product passes by t ≤ uv/J.
As c < 0, the only other check is

    (dt−1) max(1/u,(t+d)/v) < u mn.

For the first term use (dt−1)/n < t/d < u² since
d > v/u and t < uv. For the second use

    (dt−1)(t+d) < td(t+d) < t mn < uv mn,

where d(t+d) < mn follows from dt < 1+d²t².
This settles the intermediate range.

## 4. At or above both heights

Suppose z ≥ max(uy,v). By (1) y = t, and by exchange
we can take dt < 1. Since g ≤ 0, (2) now requires

    t = T       or       z = ut + H/(ut).

In the horizontal test the first column is 1/u, −t/v,
0, 0 and the second is nonnegative. It suffices that

    uv > t/m,       td(1−dt) < v²mn,       t(1−dt)(t+d) < vz mn.  (4)

If t = T, use uvt = H > 1, vt = u+1/u ≥ 2 and
vz ≥ vut > 1. All three follow since td < 1 and
t(t+d) < m.

Assume now z = ut + H/(ut). If uv > t/m and v > u/t,
then v²m > uvm/t > 1 and vz > uv(t+1/t) > 1,
so (4) still works.

For the two remaining cases we choose closed right-angle
sectors in the perpendicular planes of the dropped centres.
Any required orthogonal pair in a plane has a slot in the
sector. If both endpoints occur they form just such a
pair. Within the plane choices from different pairs cannot
conflict, since a ray has a unique mate there. Across
planes we check the endpoint products and specify the
choices in boundary pairs.

### Case v ≤ u/t

Drop A,E and prescribe e₁,B,Cₜ,C₋d. Put K = m+z²
and L = (t,−1,0). Take the following orthogonal endpoints.

| Plane | First endpoint | Second endpoint |
|:---|:---|:---|
| A⊥ | L+A/H | (u,ut,−t) |
| E⊥ | Cₜ−mE/K | L |

Use the **first** endpoint in either boundary pair.
The second endpoint at A has product u−vt ≥ 0 with B.
The first endpoint at E has product z(z−mv)/K > 0 with B
since z > um/t. The second endpoint at E is orthogonal
to Cₜ. All other products with prescriptions are positive.
Across the rows the two second endpoints are perpendicular.
The first two endpoints, one from each row, have product

    [t−m(t+uz)/K]/H = z/(uKH) > 0.

The remaining cross products are positive by substitution.
Thus the boundary choices avoid all zeros.

### Case uv ≤ t/m

Drop A,E,Cₜ and prescribe e₁,B,C₋d. Write

    D = (ut,−u,1),     N = (H,tu²,−tu),      K = m+z².

Take these orthogonal endpoints.

| Plane | First endpoint | Second endpoint |
|:---|:---|:---|
| A⊥ | D | N |
| E⊥ | D−zE/K | N |
| Cₜ⊥ | D | (t,−1,−um) |

Again use the **first** endpoint in every boundary pair.
Here N is perpendicular to D and E. Its products with
the prescriptions are H, H−tuv and H−dtu², all positive.
The first endpoint at E has positive first and third
coordinates and negative second coordinate, using utz > 1.
The second endpoint at Cₜ has product t−uvm ≥ 0 with B.
Every other product with prescriptions is positive.
Across rows the zeros are those of N with either first
endpoint D or D−zE/K, and of D with the last endpoint
(t,−1,−um). All other cross products are positive.
In particular that last endpoint has product umz²/K
with D−zE/K. This proves colourability also at equality.

## 5. Below both heights

It remains to consider z < min(uy,v). By exchange take
y ≤ t, so 0 < g < y ≤ t and y < W.

If t < T then (2) forces dt ≥ P and hence d > v/u.
Use the negative rule of §2. Thus t ≥ T.
If W > q then t,W both exceed q. The witness at B
therefore forces dt = b or dW = b, giving d < v/u.
Now use the exchanged negative rule. We conclude that

    0 < g < y < W ≤ q < T ≤ t.                                  (5)

We can further assume

    dt ≥ b,           dg ≤ P.                                    (6)

Indeed if dt < b or dg > P, then the witnesses at A
and B require t = T and W = q. We show how to drop A,B.
Take common normal (v,u,−1). From 064r §1,

    α(Cᵢ) = (H−uvi)/(√H(v+ui)),      β(Cᵢ) = (uv−Ji)/(√J(v+ui)),

with α(E) = α(C_g), β(E) = β(C_W) = 0. Take i = 0 for
e₁ and i infinite for e₂. Here c = uv/√(HJ).

* If dt < b then d < v/u. Select e₁. All α are
  nonnegative, the only negative β is β(Cₜ), and
  β(C₋d) > cα(C₋d) with both maxima at C₋d. Substitution
  gives 1+β(C₋d)β(Cₜ) > 0 precisely by dt < b.
* If dg > P then d > v/u. Select e₂. All β are
  nonpositive, the only positive α is α(E), and
  α(C₋d) < cβ(C₋d) with both minima at C₋d. This time
  1+α(C₋d)α(E) > 0 precisely by dg > P.

Thus (6) holds. By the positive rule of §2 we need only
consider g ≥ h(t) and the equality case dg = P.

## 6. Three sectors below both heights

Under (5) put

    M₀ = zn/(y+d),       f(t) = v²H/(v+uJt).

We can drop A,B,C₋d and prescribe e₁,Cₜ,E under either
of the following conditions.

    M₀ < min(u,dv),                  or
    dy > 1   and   z < f(t).                                     (7)

Choose these three right-angle sectors with positive
parameters L,N,M.

    A⊥       (1,uR,−R)         −1/(HL) ≤ R ≤ L
    B⊥       (v,Q,−1)          −J/N ≤ Q ≤ N
    C₋d⊥     (d,1,Z)           −n/M ≤ Z ≤ M

By taking products, compatibility with prescriptions
is ensured by

    HL > ut,         N > Jt/v,         M > M₀.                    (8)

Here we used g,W < t. Products across sectors are
v+R(uQ+1), d+R(u−Z), dv+Q−Z. For strict positivity
it suffices that

    vHL > uN+1,          N > uJL/(v+L),
    dHL > u+n/M,         L(M−u) < d,        M < dv−J/N.            (9)

Under the first condition of (7) fix M between M₀ and
min(u,dv), then take N large and L sufficiently large.
For the second condition, dy > 1 implies M₀ < dv since
z < v and n < d(y+d). Also

    dv−M₀ > d(v−z),         M₀−u < dz.

The first follows by dy > 1 and the second by z < uy.
If M₀ < u the first condition already applies. Otherwise
M₀ ≥ u. Take M slightly above M₀ and for now put

    L = d/(M−u),          N = (vHL−1)/u.

For sufficiently small increase we have L > 1/z > 1/f(t)
and M < dv. Thus N > Jt/v > u and HL > ut.
Furthermore J/(dv−M₀) < Jy/(v−z) = JW/v < Jt/v,
so M < dv−J/N.

The inequality dHL > u+n/M at this L is equivalent to
M < un, which holds since z < uy. For N > uJL/(v+L)
substitute L = (uN+1)/(vH). Clearing positive factors
gives (N−u)(uN+J) > 0. We have established every strict
comparison except two equalities in (9). Reduce L
slightly and then reduce N just below the corresponding
(vHL−1)/u. By continuity (8) and (9) now both hold.
This proves (7).

## 7. The range g ≥ h(t)

We still have (5) and (6). The function h increases, so
h(T) ≤ g < q. By 064n (4) this implies v > P > 1.
We claim

    tz < bvy.                                                    (10)

Indeed W ≤ q and g > 0 give

    z/y = uv(W−g)/[W(v+ug)] ≤ (uv−Jg)/(v+ug).

Thus (10) follows from

    h(t)(Jt+buv) > v(ut−bv).

For verification multiply the difference by
uJ(t²v+tu+v). The result is

    t³J(H+v²) − t²u³v + t²uv⁵ + t²uv³ − tu²v² + uv⁵.

The two negative terms are dominated respectively by
t³u²v² and t²uv³ since t ≥ T > u/v. This proves (10).

If dy < 1 then M₀ < u by z < uy. Also z/v < by/t ≤ dy
by (10) and (6). Since dy < 1 gives dy < d(y+d)/n,
we have M₀ < dv. Use (7).

If dy > 1, then d > 1/q > v/u so dt > P. If dg = P
we can use §8 below. Otherwise (2) requires t = T.
Now y = W(1−z/v), so (10) implies

    z/v < bW(1−z/v)/t < 1−z/v.

On the other hand

    v/f(T) = 1/b + 1/H < 1+1/P²+1/H < 2

by v > P and 1/H = 1−1/P. Thus z < f(T) and (7)
again applies.

## 8. The equality dg = P

This case allows t larger than T. By (5), d > v/u
and dy > dg = P > 1. Since dt,dW both exceed P,
the witness at B forces W = q. Hence

    y = q(1−z/v).

We may assume z ≥ f(t) by (7). Write

    r = t/T ≥ 1,      λ = z/(v−z),      K = 1+y²+z².

Then λ > b/r since z/v ≥ bH/(b+Hr).

### Dropping B,E

Prescribe e₂,A,Cₜ,C₋d and take common normal
(−uv,J,u). For Cᵢ use i equal to t, −d or infinity
for e₂. Both ratios at Cᵢ are positive, with

    α(Cᵢ) = √J(v+ui)/(Ji−uv),
    √K β(Cᵢ) = u(1+vz)/J + z(H+v²)/(Ji−uv),
    α(A) = 0,          √K β(A) = −vy.

To check positivity at −d use ud > v and

    √K [cα(Cᵢ)−β(Cᵢ)] = (v−z)(H+v²)/[J(Ji−uv)],

where c = (1+vz)/√(JK). In particular both maxima
occur at t and cα(Cₜ) > β(Cₜ). Thus the sole comparison
needed for a colouring is

    K > vy(1+vz)(v+ut)/(Jt−uv).

Write the final ratio as uρ. We have

    ρ = [b+(1−b)Hr]/(Hr−u²b)
      = 1−b + b(H−u²b)/(Hr−u²b) ≤ 1−b+b/r.

So failure implies K ≤ uvy(1+vz)(1−b+b/r).
Substitute y = q/(1+λ), z = vλ/(1+λ), and multiply
by (1−b)(1+λ)². This gives

    1−b+2(1−b)λ+λ² ≤ u²b [b(1−b)/r + (1−b+b/r)λ].              (11)

### Switching to the two horizontal blockers

We show that (11) forces

    u²b(λ+b) > 1+λ.                                             (12)

Put F = [1−b+2(1−b)λ+λ²]/(1+λ). It suffices that
F(λ+b) exceed the bracket in (11). If λ ≥ b, bound
b/r there by b. If λ < b, bound it by λ. Respectively
the resulting two differences multiplied by 1+λ are

    λ[λ²−b²+λ(1−b)] > 0,
    (1−b)[2bλ−λ²+b−λ] > 0.

This proves (12). Using rλ > b, we obtain

    u²[rλ(1+λ)−b(1−b)] > u²b(λ+b) > 1+λ,

so

    uz(t+1/t) > rHλ/(1+λ) > 1+u²b(1−b)/(1+λ)² = 1+y².           (13)

Now use the horizontal test in §2. In the first column
the largest negative magnitude is (t−y)/z since t > W.
In the second the maximum is (y+d)/z since z < min(uy,v).
Here dt > 1, so only 1/u in the first column can give
a negative mixed product. Both tests are strict since

    t−y < (dt−1)(y+d)/n < t(1+y²) < uzm.

The first difference after clearing n is (dy−1)(t+d).
For the second use (dt−1)/n < t/d and 1/d < y.
The last inequality is (13). This contradiction finishes
the equality case and the proof.
