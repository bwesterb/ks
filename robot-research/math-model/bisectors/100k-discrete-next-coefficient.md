# A finite list for the next coefficient

Keep the real six normals and the mixed place of
[100i](100i-exact-returns.md). Thus ν has residue
characteristic zero, and

    L = 1+x²,    M = 1+y²,    λ = 1+z²,    h = −z² = 1−λ,
    ν(y) = ν(z) = ν(M) = 0,     c = ν(λ) > 0,    ν(x) > 0.

Write a bar for reduction. Assume uncolourability. By 100i
we have ν(x) = ℓc for some positive integer ℓ. Put

    U = λ^ℓ/x,     v = yz,     V = v̄,     B = V².

We have B²−B+1 = 0. Exchange the Y partners if necessary
so that

    Ū = σV,      σ = ±1.

This is possible since the exchange replaces v by h/v
and B by its inverse.

**Theorem, by hand.** The following residue exists and is
an algebraic integer in a finite list,

    e = residue of (σU/v−1)/λ.

* For ℓ = 1 we have **e = 0 or e = σ/B**.
* For ℓ ≥ 2 form the ℓ integers

      jₖ = k − (−1)ᵏσ,       0 ≤ k ≤ ℓ−1.

  For at least one of these, **e+jₖ is 0, B or −B**,
  with the following additional possibilities at ℓ = 2.
  In that case (e+jₖ)(e+jₘ) = −σB can also occur in
  the test, with k,m possibly equal.

This concerns the first correction to a ratio whose leading
term is fixed by 100i. Together with
[100j](100j-first-variation.md) it forces both y² and
x²/λ^(2ℓ) to differ from their limiting roots of unity
by valuation at least c. In particular there can be no
intermediate fractional orders of variation of these
quantities below c.

## 1. Lists at the final level

Use the choices e₃,X′,Y and the four planes from 100i §1.
For convenience recall the cross tests. At R the parameter
is r, at D it is d, and at P or Q it is b. The paired
products are −L, −M and −(1+g²) respectively. Here

    P   g = z,       A = 1,      δ = 0,
    Q   g = −1/z,    A = 1/h,    δ = 1.

Thus gy = Av. Include r = d = 0 for X′,Y. We need

    b ≠ x+gr,      d ≠ Av−b,      yr+1 ≠ xd.                    (1)

At each step of any P,Q chain, starting at r = 0, form

    b = −(1+g²)/(x+gr),     r_next = Lg/(x−b).

The parameter at step j has valuation (j−ℓ)c, the return
has opposite valuation. Index the chains of length ℓ by
i. Their final values bᵢ and returns rᵢ are units. Put

    Dᵢ = Aᵢv−bᵢ,       Tᵢ = 1+yrᵢ
                          = (x−bᵢ+L Aᵢv)/(x−bᵢ).

Call a chain matching if bᵢ reduces to V. At the others
bᵢ reduces to −V and Dᵢ,Tᵢ reduce to 2V,2.

For matching chains we need one more term. Put E = σU/v−1.
Then with O(λᵐ) denoting valuation at least mc,

    bᵢ/(Aᵢv) = (1+E)(1+jλ+O(λ²)),                               (2)

where j = 0 at ℓ = 1 and j = jₖ at ℓ ≥ 2, with k the
number of P steps **after** the first in the chain.

Indeed use W and H from 100i §3. At ℓ = 1 the parameters
are exactly −U and U/h. Otherwise let ρ = −1 for a first
P, 1 for a first Q. Then W₁ = ρ(1−λ)+O(λ²). At step two
the addition to form H contributes ρ to the relative linear
coefficient. From then on all such additions have order at
least two. Each intermediate P multiplies by −h up to
relative error O(λ²) and each Q by 1. These estimates
follow directly from the denominators in 100i. Inverting H
for the last b and dividing by A contributes in all the
relative coefficient k−ρ. The sign of bᵢ/U in reduction
is ρ(−1)ᵏ, so matching gives ρ = (−1)ᵏσ.

## 2. Chains of length at least two

Assume ℓ ≥ 2. We shall rule out two cases at once.

* If η = ν(E) < c, then every matching Dᵢ,Tᵢ has
  valuation η by (2).
* Otherwise set η = c and suppose e, the residue of E/λ,
  fails every test in the theorem. Write fᵢ = e+j at
  each matching chain. Then fᵢ ≠ 0, and Dᵢ/λ,Tᵢ/λ
  have residues −V fᵢ and fᵢ by (2).

Choose the b's as in 100i §2. All nonpositive valuations
used come from the lists, and the units from the last
level. In D take nonnegative valuations avoiding residues
V,2V and the **exact** matching values Dᵢ. This is possible
except when the nonnegative option in a pair of unequal
valuations is such a Dᵢ. Indeed no two residues among V,2V
have product B−1. At each exception take instead

    dᵢ = −M/Dᵢ,      ν(dᵢ) = −η.

These negative-valuation choices cannot conflict with a b
unless η = c and that b comes from the preceding level.
Then λb reduces to ±V by 100i §1, and λdᵢ reduces to
(1−B)/(V fᵢ). Thus a conflict would require fᵢ = ±B,
using 1/B = 1−B. This has been excluded. The other
choices at D satisfy the b tests by construction.

For R pick a parameter of nonpositive valuation. On units
avoid residue 1/V for zr, possible because paired zr
values have product reducing to 1. If the chosen r conflicts
with a b, take its partner, a listed return. That return is
compatible with every chosen b by 100i §2. All tests
yr+1 ≠ xd hold since ν(xd) ≥ ℓc−η > 0, except possibly
for matching final returns. There the left side Tᵢ has
valuation η, so equality requires ℓ = 2, η = c and a
negative choice d from a matching chain m. But

    residue of x dₘ / λ = −σ B / fₘ,

so equality requires fᵢ fₘ = −σ B. This too is excluded.
Thus either case would give a colouring. This proves the
assertion for ℓ ≥ 2, including integrality by the displayed
monic tests.

## 3. Length one in the original orientation

Here exactly one tag i is matching. First suppose E = O(λ)
and e is different from 0, σ/B and σ. In §4 we deal with
the additional cases ν(E) < c and e = σ.

Again use the b choices of 100i §2. The only possible units
are the two final values. For Dᵢ, Tᵢ as above and
dᵢ = −M/Dᵢ we have

    Dᵢ/λ  reduces to  −V e,
    Tᵢ/λ  reduces to  e−σ/B,
    x dᵢ  reduces to  −σB/e.

Two exact real checks will be helpful. For either tag let
g be its slope and H = 1+g², so b = −H/x. If Av−b ≠ 0
then its D partner −M/(Av−b) is compatible with r = 0 and
with the return at the **other** tag. For r = 0 a conflict
would require

    H + xgy + x²M = 0,

impossible by completing the square. The other return is
−Lgx/J, J = H+g²x². Clearing denominators, a conflict
would require

    J(H+x²) − gx³y + x²y² = 0.

This too is impossible, since J > g²x².

At D take nonnegative valuations while avoiding residue V,
the two exact values Av−b at the final tags, and the unit
Tᵢ/x. This can only fail if forced to take dᵢ instead.
To see this consider paired units.

* The nonmatching forbidden value reduces to 2V. It cannot
  pair with a residue V, and pairing it with Tᵢ/x is
  excluded by the other-tag check above. Each exact
  forbidden value is a single real number and cannot pair
  with itself.
* The residue of Tᵢ/x is σV(e−σ/B). A partner reducing
  to V requires e = σ, since the product reduces to B−1.
  That case has been set aside.

Thus we may use the stated rule, taking dᵢ if necessary.
It has negative valuation and conflicts with none of the b's.
The D choices are compatible with both final returns.
For dᵢ use the exact checks for r = 0 and for the
nonmatching return, and ν(Tᵢ) = c for the matching one.

Take negative valuations in R when available. They are safe
since xd has nonnegative valuation and the b's are integral.
On pairs of units, if one option conflicts with a chosen b,
take its partner, a final return. Otherwise avoid residue
1/V for zr and the exact value r = (x dᵢ−1)/y. Pairing
this exact obstruction with one of residue 1/V for zr would
require z(x dᵢ−1)/y to reduce to V. Thus x dᵢ would reduce
to 1−B, requiring e = σ/B. This completes the colouring
contradiction for the cases of this section.

## 4. Length one in the opposite orientation

We now handle both ν(E) < c and e = σ. Exchange the Y
partners. Write

    w = h/v,    W = 1/V,    t = W² = 1/B,    M₀ = 1−w²/h.

In (1) use the new slope −1/y in place of y and w in
place of v. The paired product at D is now −M₀. The
matching tag i still names the one with bᵢ reducing to V.
Put

    d* = −M₀/(Aᵢw−bᵢ).

This reduces to W. In each P,Q pair take positive valuation
avoiding x and Aw−d* if possible, otherwise take the
partner. Both forbidden values have positive valuation.
We check exactly which further choices this rule can create.

* If ν(E) < c, each Aw−d* has valuation ν(E). This
  follows using

      d*/w − 1 = ((1/h−Aᵢ)w² + bᵢw−1)/(Aᵢw²−bᵢw).

  Its partner also has positive valuation and cannot be x,
  of valuation c. Hence only the original final values b
  can be chosen units.
* If e = σ, put ξ equal to the residue of (d*/w−1)/λ.
  The identity above and (2) give

      ξ = 1−δᵢ−σt.

  For the matching tag P we have σ = −1 and for Q we
  have σ = 1. Thus {ξ,1−ξ} = {−t,1+t}. The two forbidden
  values Aw−d* have valuation c. Their partners, divided
  by W in reduction, give B/ξ and B/(1−ξ).

In both cases the choices exist. No parameter of negative
valuation is needed, and every chosen unit b has reduced
value Wp with

    p ∈ {B,−B,t,B/(1+t)}.

Only bᵢ can give p = B. The following three inequalities
hold for all p,q in this set,

    p ≠ 1,     pq ≠ B,      (1−p)(1−q) ≠ t.

Indeed in a complex embedding the first three values have
modulus one, and their products lie in {±1, ±t, −B}.
The fourth has modulus 1/√3. The four values 1−p are
t, 1+B, B, 2t/(1+t). The second and fourth have modulus
strictly greater than one, and the products of the others
are −B,1,−t.

For R take negative valuations when available. On units
avoid residue 1/W for zr and all actual conflicts with
chosen b. Each latter conflict requires zr to reduce to
Wp. No two forbidden residues can have product 1, by the
first two inequalities. For D take nonnegative valuations
avoiding residue W and exact conflicts with chosen b. An
exact conflict at a unit b forbids a value reducing to
W(1−p), nonzero. Two such residues cannot have product
t−1 by the last inequality. A product with W can equal
t−1 only for p = B. In that case, if necessary, take
the partner d* of this exact forbidden value. All b choices
already avoid its conflicts. The final test yr+1 ≠ xd,
with the new y, holds by the choice of r.

This proves the remaining exclusions, hence the theorem.
