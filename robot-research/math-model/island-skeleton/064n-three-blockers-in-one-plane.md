# Five selected rays cannot block the missed basis three, one, one

Take finitely many distinct real rays in dimension three,
imposing all perpendicular pairs and a list of orthogonal
triples. A selection is independent if no two selected rays
are perpendicular. Say that a selected ray blocks an axis
when perpendicular to it.

**Hand theorem.** Suppose five independent rays meet every
listed basis except F. If three block one axis of F and
one blocks each of the others, the system is colourable.

Equivalently, take five centres in the three coordinate
planes with distribution 3,1,1, all away from the axes and
pairwise nonorthogonal. Take arbitrarily many bases through
any of them, together with the coordinate basis. One can
meet every basis by an independent selection. Which centres
remain selected may change.

By [064m](064m-five-for-one-miss.md), five is the first
possible size for a selection missing one basis in a KS
system. This result leaves the distributions 2,2,1 and
2,1,1 or 1,1,1 with respectively one or two of the five
rays blocking no axis. A ray blocking two would already
belong to F.

## 1. Two necessary right angles

Write F as the three coordinate axes e₁,e₂,e₃. Change
coordinate signs and choose representatives so that the
five rays are

    A = (0,1,u),    B = (1,0,v),    C_t = (1,t,0) for t in D,

where u,v > 0 and D consists of three distinct nonzero
real numbers. Define

    P = 1+1/u²,     Q = 1+1/v²,
    T = (1+u²)/(uv) = P u/v,       S = uv/(1+v²) = u/(Q v).

In particular T > S. Interchanging axes 1 and 2 swaps u
and v, replaces each t by 1/t and exchanges T,S with
1/S,1/T respectively.

Suppose there is no colouring. The single-blocker test
of [064m §1](064m-five-for-one-miss.md) says that two
of the other four selected rays have perpendicular
projections in A⊥. Indeed, replace A by e₁. If this
fails, some basis through A has both its other slots
blocked by the remaining centres. The same applies at B.

Substituting the coordinates, these two right angles say

    at A,    T ∈ D    or    st = −P    for distinct s,t ∈ D,
    at B,    S ∈ D    or    st = −1/Q  for distinct s,t ∈ D.       (1)

For example, the right angle at A using B,C_t gives
1+u² = uvt, and the one using C_s,C_t gives
(1+u²)(1+st) = st.

## 2. A test for dropping two centres

When dropping U,V we prescribe all remaining centres
together with a suitable axis meeting F. These prescriptions
are independent in each application. Write H for any common
normal of U,V. For a prescribed ray Y put

    a(Y) = Y·(H × U) / (|U| Y·H),
    b(Y) = Y·(H × V) / (|V| Y·H),
    p = (U·V)/(|U||V|).

The denominators must be nonzero. By 064m §2, extension
to every basis through U,V follows if for all prescribed
Y,Z we have

    1+a(Y)a(Z) > 0,    1+b(Y)b(Z) > 0,    1+p a(Y)b(Z) > 0.      (2)

The sign of p is unrestricted here. Negating V changes both
p and b in the last expression and leaves the tests unchanged.

### Drop A and B if all t are positive

Prescribe e₁ and all C_t, writing e₁ as C₀. Take H=(v,u,−1),
h=√(1+u²), j=√(1+v²). For t ≥ 0,

    a(C_t) = (1+u²−uvt)/(h(v+ut)),   b(C_t) = (uv−(1+v²)t)/(j(v+ut)).

These decrease from h/v and u/j to the unattained limits
−v/h and −j/u. Thus (2) holds with p=uv/(hj).

### Drop A and C_t and select e₁

Here are two sufficient rules. In either, retain B and the
two remaining C rays.

* **Positive t.** Both other parameters are smaller than
  t and T, their product is greater than −P, and both
  are smaller than

      H₁(t) = (1+u²)t² / (u²t + uv(1+t²)).

* **Negative t.** We have t < −v/u and both other parameters
  are positive and smaller than T.

For verification set h=√(1+u²), j=√(1+t²), H=(ut,−u,1).
Take s among the two other parameters and zero. We get

    a(B)   = (uvt−1−u²)/(h(ut+v)),   b(B)   = (uv(1+t²)−t)/(j(ut+v)),
    a(C_s) = −(1+u²+u²ts)/(hu(t−s)), b(C_s) = −1/(ju),    p=t/(hj).

In both rules t, ut+v and all t−s have the same strict
sign. The following table gives the signs in (2) after
removing positive factors. The parameter w ranges over
the same list as s.

| Product added to 1 | Expression with the resulting sign |
|:---|:---|
| a(B)a(C_s) | T−s |
| a(C_s)a(C_w) | P+sw |
| b(B)b(C_s) | t/(ut+v) |
| p a(B)b(B) | (1+u²+v²)t²+uvt+v² |
| p a(B)b(C_s) | ((1+u²)t+uv)/(ut+v) |
| p a(C_s)b(C_w) | ((1+u²)t−u²s)/(t−s) |
| p a(C_s)b(B) | (1+u²)t²−s(u²t+uv(1+t²)) |

The quadratic in the fourth row has negative discriminant.
In the last row with t negative, the coefficient of s
being subtracted is smaller than uv t² because u²t+uv < 0.
Since 0 ≤ s < T the result is positive. All other signs
follow directly. This proves both rules.

We can exchange axes to drop B and C_t instead. In particular
if t=−z with 0 < z < v/u and both other parameters exceed S,
the negative rule after exchange works.

## 3. Dropping all three coplanar centres

Retain A,B and select e₃. Put W_t=(−t,1,0)/√(1+t²).
Each basis through C_t which e₃ misses offers a pair

    e₃ + l W_t,    e₃ − W_t/l,       l > 0.

The projected ratios of A and B, meaning their components
along W_t divided by their e₃ components, are respectively

    1/(u√(1+t²)),       −t/(v√(1+t²)).

If **u,v ≥ 1** both have absolute value strictly below one.
Choose the slot with smaller absolute slope, breaking ties
consistently. Different W directions have absolute inner
product below one, so two choices cannot be perpendicular.
For the same W direction the pairs are disjoint orthogonal
pairs in a plane, so choices from distinct pairs cannot
conflict either.

Here is a second sufficient condition.

    v > 1,    uv > 1,    1+st > 0 for all s,t ∈ D.               (3)

Now all W directions have positive pairwise inner products.
Take L=max(1/u,1/v). Choose the first slot when l ≤ L
and the second otherwise. Positive slopes are at most L,
negative ones have magnitude strictly below 1/L. Every
positive projected ratio is at most L and every negative
one has magnitude at most 1/v < 1/L. Thus no prescription
can block a choice. Choices with slopes of the same sign
are compatible since W_s·W_t > 0, and those of opposite
sign since the product of their magnitudes is below one.

## 4. Ordering the three slopes

All negative parameters violate (1). For three positives
use §2. For just one positive t the positive rule of §2
works at t, since the other two parameters are negative.
We are left with two positives and a third parameter −z,
where z > 0. We may assume at least one of u,v is below
one by §3.

We use the comparison

    H₁(T) > S    exactly when    v < P.                           (4)

Indeed the sign of (1+u²)T²−S(u²T+uv(1+T²)) is the sign of
(1+u²)²−u⁴v², the positive factor being
(1+u²+v²)/(u²v²(1+v²)).

### Both T and S occur

If v < P and u < Q, drop A,C_T when zS < P, using (4).
Otherwise zT > 1/Q, so drop B,C_S by the exchanged rule.

In the other case we can arrange v ≥ P by exchanging the
axes. Thus v > 1, uv ≥ u+1/u ≥ 2 and u < 1 < Q. If
zT > 1/Q drop B,C_S as above. If zT ≤ 1/Q then all
products of two parameters exceed −1, so (3) works.

### Just one occurs

Arrange that T occurs, and write c for the other positive
parameter. By (1) at B,

    zT = 1/Q    or    zc = 1/Q.

If c > S then z < 1/(QS) = v/u. Drop B,C_{−z} by the
exchanged negative rule. Hence suppose c < S. We have
zc ≤ 1/Q < P. If v < P drop A,C_T by (4).

Otherwise v ≥ P. Again v > 1, uv ≥ 2 and u < 1. If
zT ≤ 1/Q use (3). This leaves zc = 1/Q and zT > 1/Q.
Drop B,C_c by the exchanged positive rule. Indeed the
remaining product after inversion is −1/(zT) > −Q.
The other positive parameter 1/T is below both 1/c and
1/S. For the comparison with the exchanged H₁ we need

    T > K(c),      K(c) = (v²c+uv(1+c²))/(1+v²).

This holds since K increases on positive arguments and

    K(c) < K(S) = S(1/Q+1+S²) < 2S < T.

Here S² < 1/(1+v²) because u < 1, and T/S = PQ > 2.

### Neither occurs

By (1) the positives are P/z and 1/(Qz). If z > v/u
both are below T. Drop A,C_{−z} by the negative rule.
If z < v/u both exceed S, so use the exchanged negative
rule. At equality the two positives are T,S, contrary to
the case. This finishes the proof.
