# Choosing one of two slope tests

This arithmetic lemma is for the last case in
[064zt](064zt-no-intersecting-witnesses.md). All variables
a,u,R,n,d are positive, with a > u. Put

    T = (a−u)/(1+a²),   g = u+T,    v = R T−u > 0,
    P = 1/(1+R),        p = √P,     K = R P,
    Y = u²+R T²,        Δ = 1−u v,  V = 1+R n².

Suppose

    R(n g+d T) = Δ + R n d Y,          n d ≤ P,
    n Y < T,        d Y < g.

Use the interchange

    u′ = p v,      T′ = p g,    a′ = 1/(p a),    R′ = R,
    v′ = u/p,      g′ = T/p,    n′ = p d,        d′ = n/p.

It preserves the assumptions, including the defining relation
for T, and fixes Y, Δ, n d. Put

    L = (g+n Δ)/(V(1+T v)),       U = max(d,1/a)

and let L′,U′ be the same expressions after interchange.

**Lemma.** At least one of L U and L′ U′ is strictly less
than one.

## 1. The two symmetric ways of failing

Put r = R n d, so 0 < r ≤ K < 1. The first equation gives
Δ−R n g = R d(T−nY) > 0, and hence

    L = [g+r(T−nY)/V]/(1+T v) < 2g.

Together with L′ < 2g′ we obtain

    p L L′ < 4 T g ≤ 1

from T a²−a+g = 0. This rules out both L ≥ a and L′ ≥ a′
since a a′ = 1/p. It also rules out both d L ≥ 1 and
d′ L′ ≥ 1 since d d′ = n d/p ≤ p.

## 2. A crossed failure

Suppose L ≥ a and d′ L′ ≥ 1, using the interchange to
choose this order. The first comparison above gives

    a(a+v)V ≤ r(1−nY/T),                                       (1)

using a−g = T a². Introduce the dimensionless quantities

    b = g/T,      M = T²/P,       J = P/(n T),
    δ = Y/M,      ε = u v/M.

Then

    1 < b < 1/P,      δ = K+P(b−1)² ≥ K,
    ε = K b−δ = (b−1)(K−P(b−1)).

Since L′ < g′+r T′, the inequality d′ L′ ≥ 1 gives
J < 1+r P b ≤ 1+K P b < 1+K. From a > g and g+v = T/P,
(1) implies

    b(M+K/J²) < r(1−δ/J).

In particular

    b < J(J−δ) < P(1+K P b)(1+K b) < (1−K²)(1+K b).

For the first inequality drop M and use r ≤ K. For the
second use δ ≥ K and the bound on J. Rearrangement gives

    b(1−K+K³) < 1−K²,

so K+K² < 1 by b > 1.

## 3. Restoring the dropped term

We have J−δ < 1. Also

    r[r(J−δ)+ε] < K(K+ε) ≤ K² b < K²/P < 1,
    b(J−K b)/(J−δ) = b−b ε/(J−δ)
                   > b−J ε
                   ≥ b−(1+K)K(b−1) > 1.

The second line uses b < J(J−δ), ε ≤ K(b−1), and K+K² < 1.
But the original equation for n,d reads

    1−K b/J = M[r(J−δ)+ε].

Thus the preceding strict comparisons give
b M > r(1−δ/J), contradicting §2. This rules out a
crossed failure and proves the lemma.
