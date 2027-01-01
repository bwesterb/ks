# The two interior ratios have opposite signs

This is the hand part of [064zm](064zm-one-arrow-on-a-conic.md)
when i and j have opposite signs. We continue its notation
including (1) and the two rows for the equation j = −z−μ i.

Drop B,C,E and prescribe A,D and one of the two axes
freed by B,C. We give intervals in the B,C planes. For
the E plane take the smallest slope interval containing

* the projections of the first two intervals and
* the projections of A,D.

Use [064s](064s-widening-all-sectors.md). All three
slope charts use positive Z component. Provided the
common normals are included, we need only check the
following.

1. The first two intervals have width strictly below 90°
   and project into each other.
2. All sources for the E interval project there with positive
   Z component. From there they project back into the two
   given intervals.
3. The projections of A,D into the E plane have positive
   product.

Indeed the image of the whole E interval is inside by
linearity with the Z component preserved in the projections
to B⊥ and C⊥. If one endpoint in E⊥ comes from the interval
at B or C, project the other endpoint back there to see
that they have positive product. Otherwise use the third
check for the width in E⊥. This proves all requirements
once the axis and the projections of A,D are included
at B,C.

## 1. Positive i, negative j

Write j = −J with J > 0. By (2) of 064zm we may assume

    w = pJ−i ≥ r(k²+vJ),       v = J−pi,      0 < w < pJ.

In particular v = k²J+p w > 0. Put

    η = w/k²,      d = i/J,      α = p−d,      L = 1−pd,
    b = L/k²,      Q = 1+α²/k²,     x = rJ.

Then η < S. For ABD use w = pz−(1−pμ)i < pz and
pz/k² = F₀/(1+r²). For ACD use pμ = 1−qz and
w = z(p−qi), so η = S(p−qi)/(p+rq).
Consequently

    r(1+bJ²) ≤ η < S = r+F₀,      0 < d < p,      b > 1,
    x < 1/(2√b),                   b x < α/k².

The bound with the square root uses rF₀ < 1/4.
We record also

    dL < 1/2,       d√L ≤ 1/2,       L ≤ k√Q,
    α√b ≤ √((Q−1)L) ≤ Q/2,         pRS = F₀(r+F₀) < 1/2.         (3)

Here d²L ≤ d²(1−d²) and L = k²+pα give the first
three bounds.

### The two intervals

Write B(a) = Z+aY, C(c) = Z−cY′. Projection between
the planes multiplies a slope by p. Use intervals

    B    [−r,M],      C    [−pr,M/p].

Initially take M = 1/r. We decrease M slightly to make
both widths strictly below 90°. The two prescriptions A,D
project at −r,i and −q,J. Use f_C = C(T), where T = 1/(pt).
These inclusions continue to hold after the decrease since
x < 1/2 and t > r.

We have

    D = B(i)−(v/k)B = C(J)−(w/k)C,
    E = B(−1/i)−[w/(kiJ)]B = C(−1/J)−[v/(kiJ)]C.

The BE,CE common normals are B(i),C(J). In E⊥ the slopes
of the projections to B⊥,C⊥ satisfy

    v a − w c = k² iJ.

Thus c can be used as slope chart in E⊥. It suffices to
keep c in [−pr,M/p]. Indeed a increases with c, with
a(−pr) > −r since w < pv, and a(M/p) < M since M > pJ.

Projecting from the C interval into E⊥ keeps positive
Z component. Indeed with N = E·E, the amount of E
subtracted is (1−c/J)/N < 1 since prJ < 1 and
N ≥ 1+1/J². A return to C⊥ moves the slope toward J
by 064s §3. From B⊥ the Z component also stays positive
using ri < 1. The resulting c slope is

    (p a + h/J)/(1−h),      h = (1−a/i)/N.

It increases with a since the immediate return to B⊥
preserves order and the relation between a,c in E⊥ is
increasing. At −r this gives a slope above −pr since
1/J > pr. At M > i we have h < 0 so it gives a slope
below pM. These checks cover projections from both
intervals.

### Prescribed projections into E⊥

Put L_A = A·E, L_D = D·E. Directly

    N₀ = i²N = i²+Q,
    i² L_A = i²+i(r+αR),       i² L_D = d L η J,
    A·D = 1−dx+L RJ.

For A and D the projected c slopes are

    (−q+L_A/(JN))/(1−L_A/N),    (J+L_D/(JN))/(1−L_D/N).

Thus it suffices to check

    L_A(1+pr/J) < N(1+prq),       L_D(1+pr/J) < N(1−px).        (4)

Indeed these ensure positive denominators by q < pr < 1/J
and give both upper bounds strictly at M = 1/r. The slopes
increase from −q,J under these projections.

For D, multiplying the left of (4) by i² gives

    d L η(J+pr) < d L(b x+J/2) < N₀/2.

Here η J < x+J/2 and pr η = p α x/k² = (b−1)x.
For the last inequality d L J/2 ≤ (1+i²)/4, and

    d L b x < d L√b/2 ≤ d√(L Q)/2 ≤ Q/4

by (3). Since px < 1/2 this proves the second bound.

For A the right side minus the left, times i², is

    Q + prq i² − d(1+pd)x − dαRJ + pr b(αr−k²R).

It is positive since αJ = k²η < k² S and by (3)

    d(1+pd)/2 + d k²/(2p) + L/4 ≤ p(1+p²)/2+3k²/4 < 1.

The left side increases with d up to p, and the final
gap is (1−p)(2p²−p+1)/4.

### The product at E

It remains to show N(A·D) > L_A L_D. The difference
multiplied by i² is

    N₀(1−dx+L RJ) − d L η J − L η(r+αR).

Here Lηα R = (Q−1)L RJ, L η r = α b x and
η J < x+p RJ. Thus the difference is bounded below by

    Q − x(dQ+dL+αb) > 0.

For the strict sign use x < 1/(2√b), dQ ≤ Q,
dL < 1/2 and α√b ≤ Q/2. This finishes the first case.

## 2. Negative i, positive j

Write i = −u, j = J, with u,J > 0. We have J < u/p
since μ < 1/p. Use (2) of 064zm after exchanging D,E.
This gives

    w = pu−J > 0,       v = u−pJ > 0,         J > r/p,
    w(J−pr) ≥ k² r u(1+J²).

Put η = w/k². We first prove

    0 < η < 2,      w S < 1.                                    (5)

For ABD, since u = (J+z)/μ we have
w = z(p+rJ)/μ. The inequality above becomes

    z(pJ−r)(1+prJ) ≥ k² r J(1+J²).

Thus zp > k²r since (pJ−r)(1+prJ) < pJ(1+J²).
This says F₀ > r(1+r²). Hence r < 1/2 and p² > 1/2,
the latter by k²R < pr. Also r J² < F₀(1+rJ/p), using
w(J−pr) ≥ k² r u(1+J²) and

    η = R(p+rJ)/(p+rq).

Consequently rJ < 1 since (rJ)² < (1+√2 rJ)/4.
Now η < (1+p)/(2p²) < 2, and w < (1+p)r since
k²R < pr. Use rS < 1/2 to finish (5).

For ACD we instead have

    η = [S−(1−qR)u]/(p+rq) > r/p.

The lower bound follows from J−pr < pu. Since qR < 1/4,
this implies F₀ > 3u/4 > 3r/(4p²). In particular
r < 2/3 and p² > 1/2, using k²R < pr again. We get
η < S/p < (7/6)√2 < 2 and w < k² S/p < r/p.
Thus w S < (4/9+1/4)√2 < 1, proving (5).

### Three intervals in one sign

Here write B(a) = Z−aY, C(c) = Z+cY′. Use

    B    [0,M],     C    [0,pM]

for a sufficiently large finite M. Prescribe f_B. The
projections of A,D have slopes r,u and q,J. Now

    D = B(u)−(w/k)B = C(J)−(v/k)C,
    E = B(−1/u)−[v/(kuJ)]B = C(−1/J)−[w/(kuJ)]C.

In E⊥ the two slopes satisfy

    v c − w a = k² uJ.

For 0 ≤ a ≤ M we have 0 < c < pM since M > u.
The BE,CE common normals B(u),C(J) are included. From
either interval the amount of E subtracted by projection
is at most 1/N < 1 where N = E·E. From B the a slope
stays inside by immediate return. From C the a slope
increases with c by the relation above, as in §1. It is
positive at zero and below p²M at c = pM > J.

It remains to check the projections of A,D to E⊥. Put

    d = J/u,        α = p−d,      L = 1−pd,      Q = 1+α²/k²,
    N₀ = J² N = J²+Q,       L_A = A·E,      L_D = D·E.

Then

    L_A = 1−r/u+L R/J > 0,       J² L_D = L η J.

Here u > J/p > r. By (5)

    J²(N−L_A) = Q+d r J−L R J > Q−α J S > 0.

Indeed L R−dr < α S uses k²R < pr, and α J = d w.
Also L η J < 2J ≤ N₀. Thus both prescribed projections
to E⊥ have positive Z component and positive finite a
slopes since their original slopes were positive.
Their product is positive too, since

    L_A L_D/N ≤ (L η J+L² η R)/N₀ < 1+k² η R < A·D.

For the second bound use L² ≤ k² Q as in (3). For
the last use A·D = 1+ru+R w. This checks all the
conditions at the start of the note.
