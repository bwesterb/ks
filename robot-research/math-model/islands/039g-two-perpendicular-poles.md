# Two disjoint selections, only two missed incidences

Take T required bases of real rays in dimension three. Impose
all perpendicular pairs and assume uncolourability. A pole p
selects the rays x with |p·x| > 1/√2, using unit vectors.
Call it good if just one basis fails, so a generic good pole
belongs to an island of [038](038-sharp-island-area.md).

**Theorem, computer-assisted constants.** On at most 30 rays,
through **fifteen bases** there are two perpendicular good
poles. Through **fourteen bases** the two missed bases can
be chosen **different**. Thus there are two disjoint independent
selections. Except for two bases, every basis has one ray in
each selection and one in the remainder. Each exceptional basis
has just one ray in the union, with opposite selections at the
two exceptions.

The description with two exceptional bases refers to the
different-failure conclusion. At fifteen bases one common
failure remains possible. All statements hold more generally
with the ray count replaced by b from
[039b](039b-more-bases.md). The last two rows below extend
the range.

| T | b at most | Both good | Different failures | Island pairs | With different failures |
|---:|---:|---:|---:|---:|---:|
|12|29|264752|175633|26|18|
|12|30|260440|171909|26|17|
|13|29|144730|72995|15|8|
|13|30|141995|70773|14|7|
|14|29|57934|3377|6|1|
|14|30|56386|2293|6|1|
|14|32|53235|91|6|1|
|15|29|3038| |1| |
|15|30|2473| |1| |
|15|34|185| |1| |

The probabilities are strict lower bounds in **millionths**
for two axes of a uniform random frame. Counts are lower bounds
on **unordered pairs of distinct selections**, not on the
number of different pairs of failed bases. The theorem through
eleven bases follows also from §3 below. No criticality is needed.
In fact it suffices to assume every cap misses at least one
basis. For the island counts we use uncolourability.

## 1. Why the number of failures gives a spectral constraint

Let A be the good region of area a under uniform spherical
probability σ. Write M for the number of missed bases and

    B = 2−T(3/√2−2),        X = (M−2)₊.

Then 1_A = 2−M+X, so ∫ X = a−B. The degree-two part of M
vanishes by [039e §1](039e-every-direction.md). Indeed the
integral of M against 3(p·q)² is the same for every p, and
the degree-two harmonics are the trace-free quadratic forms.

Let Eₗ be the squared L² norm of the degree-l part of 1_A.
The addition theorem for degree two gives

    E₂ = 5 ∫∫ X(p) X(q) P₂(p·q) dσ(p)dσ(q) ≤ 5(a−B)².           (1)

Here Pₗ(1) = 1. The factor 5 is the dimension of this harmonic
space with σ normalized to mass one. The inequality uses X ≥ 0.

Write C(t) for the probability that two randomly rotated unit
vectors of dot product t are both in A. By the
[circular mean formula, equation (3.3)](https://page.math.tu-berlin.de/~quellm/paper/diplom.pdf#page=34),

    C(t) = Σ_{l even} Eₗ Pₗ(t),        E₀ = a²,      Σ Eₗ = a.

The formula also follows by averaging the addition theorem in
azimuth as in [039d](039d-thirty-four-rays.md). For L² limits
the averaging operator is a contraction by Jensen's inequality.
Only even degrees occur by antipodal symmetry. We need C(0).

## 2. A triangle inequality along a great circle

The squared norms are constrained by the fact that the function
is an indicator. Take three equally spaced points on a great
circle at successive angles θ,θ, then rotate them together.
If the two outer indicators differ, at least one adjacent pair
differs. Set t = cos θ. The probability of a disagreement
between adjacent points is 2(a−C(t)), giving

    2C(t) − C(2t²−1) − a ≤ 0.

Add four nonnegative multiples of this nonpositive expression
to C(0). For all even degrees define

    Lₗ = Pₗ(0) + Σᵢ wᵢ (2Pₗ(tᵢ) − Pₗ(2tᵢ²−1) − 1),

    10⁶ t = (998542, 993956, 988771, 978031),
    10⁵ w = (4515, 4577, 2015, 3653).

The verified bounds are L₀ = 1, L₂ ≥ −β and Lₗ ≥ −γ for
every even l ≥ 4, with β = 0.4941 and γ = 0.2825.
Thus by (1)

    C(0) ≥ Σ Eₗ Lₗ
         ≥ a² − γ a(1−a) − 5(β−γ)(a−B)² = H(a).                (2)

To verify the infinitely many bounds, use the three-term recurrence
for the Legendre polynomials through degree 201. For |t| < 1 put

    Dₗ(t) = Pₗ(t)² + (Pₗ₊₁(t)−tPₗ(t))²/(1−t²).

This is nonincreasing with l. The second numerator term before
squaring is l/(l+1) times tPₗ(t)−Pₗ₋₁(t). Replacing l/(l+1)
by one and expanding gives Dₗ₋₁(t). Hence for l ≥ 200 use
|Pₗ(t)| ≤ √D₂₀₀(t) separately at each of the nine arguments.
The proof of two good poles at T = 15 needs only this part
and the area bound from 039b.

## 3. Accounting for the identity of the failure

For each basis F let A_F consist of good poles failing at F.
It is inside the gap of F. The
[equatorial bound in 039h](039h-same-failure.md) proves
that for **any** measurable subset U of this gap,

    Pr(p,q ∈ U) ≤ 0.154 σ(U)

for a random perpendicular pair p,q. Summing over F, the
probability of two good poles with the **same** failure is
at most 0.154 a. Thus (2) gives the lower bound

    H(a) − 0.154 a                                               (3)

for different failures. Both functions of a are increasing
from the lower bounds of 039b onwards, as checked by their
derivatives. The checker uses these same bounds with b = 32
and 34 for the last extensions. For T ≤ 11 the first moment
a ≥ B ≥ 0.665 suffices. Directly C(0) ≥ 2a−1 > 0.154 a.

No ray can be selected by perpendicular poles simultaneously.
For each fixed pair of different islands the probability of
hitting them in the specified order is at most F₀/4, using
F₀ = 0.020529465 for the first area and
[038e](038e-diameter.md) for the conditional second probability
on the perpendicular great circle. Divide the probability
bounds by F₀/2 for unordered pairs.

## 4. A smaller combinatorial object

Write S and U for the disjoint selections, missing respectively
F and G with F ≠ G. The following structure is forced.

* Every listed basis has at most one vertex of S and at most
  one of U. Remove the remaining vertices and the list becomes
  **T−2 edges and two singletons** on a bipartite graph. No
  two edges repeat by uniqueness of the common perpendicular.
  The singleton in F belongs to U and that in G to S.
* With r(x) counting the listed bases at x the two selections
  each have total weight T−1. Their complement has weight T+2,
  counting one omitted slot per retained edge and two per
  singleton. At an edge the missing direction is determined by
  its endpoints.
* The two singletons are linked by the directed alternating
  path of [038d §2](038d-separated-islands.md), using
  perpendicularities between the parts on forward steps and
  the retained edges on backward steps. Thus merely finding
  two disjoint partial transversals is a weaker test.

This reduction gives a necessary pattern. Additional restrictions
on its size or the number of ways to restore the missing entries
would be needed for a new lower bound on the number of rays.

Run `python3 -B equator.py` for the exact spectral constants and
table, and see 039h for the separate same-failure certificate.
The area input calls [higher.py](higher.py) from 039b. Its lens
minorant is checked by running that program separately.
