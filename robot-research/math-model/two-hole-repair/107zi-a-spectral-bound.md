# A spectral bound for choosing real rays

Take finitely many distinct real rays in dimension three with
nonnegative weights w, some positive. Let α(w) be the maximum
weight of an independent selection, meaning one without a
perpendicular pair. Use unit representatives and set

    A = Σₓ w(x) xxᵀ.

**Theorem, by hand.** For any unit direction u we have

    α(w) > (11/13) λmax(A),
    α(w) ≥ weight of some selection compatible with u
         ≥ (11/13) uᵀAu.

The latter bound is strict when uᵀAu > 0. In fact one random
independent set compatible with u has inclusion probabilities
strictly above (11/13)(u·x)² simultaneously for all x outside
u⊥. As in [084](../spherical-mixtures/084-half-the-squared-projection.md)
one can thin to exact marginals if desired. Here the independent
set can miss bases, so no size restriction on the family is needed.

**Thirteen bases off a prescribed choice.** In any system of
real rays, prescribe one ray u at one. If **at most thirteen
listed bases omit u**, there is an independent selection
containing u and hitting all but at most one listed basis.
There is no bound on the number of slots in u⊥. All
perpendicularities are allowed, and u can be external.

Indeed on the t ≤ 13 remaining bases use weights counting
occurrences. Then A = tI. Unless t = 0 we get more than
11t/13 ≥ t−2 hits, and adjoin u. In particular at fourteen
bases this works for every covered ray, and at **fifteen
bases for every shared ray**. The first conclusion in an
uncolourable system already follows from the more restrictive
single-cap construction of
[039e](../islands/039e-every-direction.md). Here we may remove
rays of a cap before adjoining u.

## 1. One density, with no numerical integration

Let q be a unit pole with probability proportional to the
following density with respect to uniform spherical probability,

    L((q·u)²),        L(X) = X²(1−4X)²(12−11X).

Select x if |q·x| > c = 1/√2. Two perpendicular rays cannot
both pass. At s = (u·x)² the probability is 1−c P(s), with

    358912 P(s) = 502993 − 336105s − 662130s²
                     + 1827210s³ − 2055375s⁴ + 744975s⁵.

For verification, let ℓₙ denote the coefficients of L, in
ascending order 0,0,12,−107,280,−176. The integral of L is
Σ ℓₙ/(2n+1) = 701/315. Conditional on v = |q·x| under uniform
probability, q·u up to sign has distribution

    √s v + √(1−s) √(1−v²) cos θ

for uniform θ on a circle. Integrate the even powers over
v from zero to c, expanding the last factor by the binomial
theorem. The 2j-th moment of cos θ is binom(2j,j)/4ʲ.
After division by c the normalized integral is

    P(s) = (315/701) Σₙ ℓₙ Σ_{j=0}^n binom(2n,2j) binom(2j,j)
                      · s^(n−j) (1−s)^j / 4^j
                      · Σ_{k=0}^j (−1)^k binom(j,k) / ((2e+1)2^e),
    e = n−j+k.

Here is a short check of the only sign needed. Write

    Q(s) = 461919744 ((140/99)(1−11s/13) − P(s)).

For consecutive a,b in 0,2,8,9,16, expand

    [16(1+y)]⁵ Q((a+by)/(16(1+y))).

The smallest coefficient on the four intervals is respectively
195824208864, 195824208864, 213723086399, 213723086399.
Taking y ≥ 0 and including the leading coefficient proves
Q positive on [0,1]. Since 140/99 < √2 this gives

    1−cP(s) > 11s/13.

Now remove all selected rays in u⊥. The other inclusion
probabilities are unchanged. Sum with weights w and take the
expectation. For the eigenvalue bound choose a top eigenvector
of A, whose eigenvalue is positive.

## 2. A test for several prescribed choices

Suppose an independent selection misses t bases. Mark each
slot z there perpendicular to any choice, counting the slot
once even with several blockers, and put

    D = Σ_{marked slots z} zzᵀ.

The matrix of the available rays weighted by their numbers of
slots is tI−D. If 2 ≤ t ≤ 13, a sufficient condition for
extension to all but one is therefore

    11 λmin(D) ≤ 26−2t.

For t = 2 and a zero available matrix an extra condition is
needed. Equivalently require at least one available ray.
For t ≥ 3 the inequality already implies this. Marked slots
all in one plane give λmin = 0.

For two prescribed choices x,y, assign the marked slots to
blockers, with counts a,b. Then

    D ≤ a(I−xxᵀ) + b(I−yyᵀ),
    λmin(D) ≤ (a+b−√((a−b)²+4ab(x·y)²))/2.

The last expression is the smaller eigenvalue on the plane of
x,y. This allows many blocked slots for nearby choices. The
test is sufficient only.

## 3. Conway–Kochen

On the [31-ray example](../../experiments/local-minimality/ck31.txt)
take all seventeen bases. There are 66 independent selections
meeting sixteen, as in [085c](../three-poles/085c-which-triples-fit.md).
Our thirteen-base test applies directly to the two fourfold
rays. In fact **all 31 single choices and all 394 compatible
pairs** occur within such selections. A failure already occurs
for three choices. Among the 2,696 independent triples, 702
have no extension meeting sixteen bases. Ten of these triples
miss only nine bases to start with.

Run `python3 -B spectral.py` here for the polynomial arithmetic
and the control. [spectral.py](spectral.py) enumerates all
singles by allowing each of the seventeen possible failures
in turn, then tests containment of each compatible subset of
size at most three. This example does not obstruct a stronger
two-choice theorem.
