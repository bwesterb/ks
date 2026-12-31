# Islands with more bases and higher multiplicities

Use T required bases of real rays in dimension three, with no
colouring. Discard rays in no required basis. Let n count the
remaining rays and r(x) their multiplicities. Use the caps and
islands of [038](038-sharp-island-area.md). Define the integer

    b = n − Σₓ (r(x)−1)(r(x)−2)/2.

Each threefold ray subtracts one from b, each fourfold ray
subtracts three, and so on. Only an **upper bound** on b
is needed. No restrictions on sharing or criticality are used.

**Theorem, computer-assisted constants.** The following entries
are strict lower bounds on the probability of being in an island,
in millionths. The last column gives lower bounds on the number
of islands just using b ≤ 30.

| T | b ≤ 30 | ≤ 29 | ≤ 28 | ≤ 27 | ≤ 26 | ≤ 25 | ≤ 24 | ≤ 23 | ≤ 22 | Islands |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|12|574874|578697|582177|585411|588644|591877|595110|598343|601454|29|
|13|462477|465810|468720|471630|474540|477450|480359|483269|486179|23|
|14|351253|354265|357236|360168|362863|365288|367713|370138|372562|18|
|15|240898|243619|246310|248916|251154|253393|255631|257869|260108|12|
|16|131203|133686|136094|138172|140251|142329|144408|146486|148564|7|
|17|21975|24240|26180|28119|30059|31999|33939|35879|37819|2|

For example fifteen bases on thirty rays with a fourfold ray
require at least **thirteen islands**. Fourteen bases on 29
rays with a fourfold ray and at least three other rays of
multiplicity three or more require **nineteen**. Divide by the
upper bound 0.020529465 on a single island from 038. For seventeen
bases the simple first moment 2−T(3/√2−2) is already negative.

## Proof and constants

Use the proof and notation of
[039 §§1–4](039-harmonic-overlap.md). In the variance estimate
we can take D₀ = 9T−2b because

    Σₓ r(x)² = 9T−2n + Σₓ (r(x)−1)(r(x)−2).

When using an upper bound on b this gives a lower bound on D
as required there. Keep the same lens polynomial. At T = 12,13
use exactly the same signed polynomials and cut on the maximal
failure count M. For T = 14 to 17 take the signed coefficients
in [higher.py](higher.py) with the following constants.

| T | f | h | C |
|---:|---:|---:|---:|
|14|0.010467|−0.013999|50|
|15|0.012562|−0.017263|40|
|16|0.014698|−0.020799|30|
|17|0.016792|−0.024625|25|

At these four orders treat M = T or T−1 by evaluating the
harmonic bound at a maximizer, as in 039 §4. In all other
cases m ≤ T−2 almost everywhere, so the measure with density
(m−2)₊/X has density at most (T−4)/X₀. Use the spread estimate
with α = X₀/(T−4). All other steps are unchanged.

At T = 17 one must allow W = E(m−1) > 1. The identities in
039 (1) use only m integral and at least one. In particular
Var(m) − W(1−W) is still E[(m−1)(m−2)₊]. To enclose W(1−W)
from above when 0 < L ≤ W ≤ U, take the larger of L(1−L)
and U(1−L).

Run in this directory with assertions enabled.

    python3 -B higher.py

This uses the exact rational routines of
[harmonic_overlap.py](harmonic_overlap.py). It recertifies
the lens polynomial, the two inequalities on the triangular
domains, the derivative bound on the kernel and the spread
estimate at each required density. It prints the table by
rounding certified lower bounds down to millionths.
