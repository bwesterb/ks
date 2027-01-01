# Six is sharp for one missed required basis

**Theorem.** There is an uncolourable family of real rays
in dimension three with all perpendicularities imposed, and
six independent rays meeting all but one required basis.
The example has 177 rays and 91 required bases. Each of the
six rays is a blocker at the missed basis, with two blockers
of opposite signs per axis as required by
[064p](../island-skeleton/064p-blockers-by-octants.md).

Thus the [six-selection theorem](../island-skeleton/064zzh-six-for-one-miss.md)
is sharp. So is [the shared-ray bound](../two-misses/096c-a-bound-on-shared-rays.md)
α(r−1) ≤ T−7. Each of the six rays has multiplicity 15,
so their total weight is 84.

The distinction between required and geometric bases matters.
There are twelve further geometric triples. Requiring all
of them still gives a **ray-critical** real KS system, but
six selections then cannot meet 102 bases since the maximum
multiplicity is still 15. The example settles sharpness for
the listed-basis formulation.

## 1. Six centres and two words

Let t be the positive real root of t⁴+t² = 1. Use the
coordinate frame F as a required basis. Take the six centres

| Pair | Even index | Odd index |
|---|---|---|
| X | 0 = (0,1,t) | 1 = (0,1,−t) |
| Y | 2 = (t,0,1) | 3 = (−t,0,1) |
| Z | 4 = (1,t,0) | 5 = (1,−t,0) |

They are pairwise nonorthogonal since 0 < t < 1.
For centre c set

    P_c v = (1+t²)v − (c·v)c = (c × v) × c.

Read a word of indices from left to right. Start at the
first centre v. For each intermediate letter c require
the basis

    c,      c × v,      P_c v,

then replace v by P_c v. The last letter is an endpoint
only. A repeated basis is required just once. Take the words

    203,        2505105152

and all images under cyclic permutation of the coordinates
and arbitrary changes of coordinate signs. In particular
one can switch the two members of any two of X,Y,Z
simultaneously. The six centres meet every added basis,
missing only F.

Each projection is nonzero. The starting centre differs
from the first intermediate centre, and subsequently the
current ray is perpendicular to the preceding centre, so
cannot be another centre. At each step with c set to zero,
selection of v forces selection of P_c v since the other
leaf is perpendicular to v. This is the projection rule
in [064zh](../island-skeleton/064zh-exact-extension-by-projection.md).

In each word the last arrival is perpendicular to the
endpoint. In fact, taking dot products with the endpoint,
the results before imposing t⁴+t² = 1 are respectively

    1−t²−t⁴,
    (t⁴+t²−1)²(t¹⁰+5t⁸+5t⁶+5t⁴+3t²+1).

These follow by the displayed recursion. One can instead
reduce after each step by t⁴ = 1−t². For the long word the
last vector then has coordinates

    (t³−t²+2t−2,    −2t³+t²−3t+2,    t³−t²+2t−1).

## 2. What the words force

The short word requires a basis containing 0 and the two
normals of 0 with 2 and 3. Thus selecting both members
of Y forces both members of X. By rotation **any full
pair forces all six centres**.

Here is the effect of the long word. Suppose 0,1,5 are
all zero. In the first basis the two leaves are

    R = P₅ 2,       N = 5 × 2,

where a digit denotes its centre. If R were chosen, every
later arrival in the word would have to be chosen. The
last is perpendicular to 5 by construction and to 2 by
the calculation above. It is therefore N, perpendicular
to R. This proves N is forced when the three centres
are zero. In particular the first and last bases of this
word coincide.

By the coordinate sign symmetries this says

* If X is empty and a member z of Z is zero, both
  normals z × y, y in Y, must be chosen. Thus Y is empty.

The same applies after cyclic rotation. Suppose X is empty.
Neither other pair can be full by the short words. Some
member of Z is zero, so Y is empty. By rotation with Y
empty and a member of X zero, Z is empty as well.
Now for a fixed y in Y we must select both normals
z × y for the two members z of Z. But these are
perpendicular by the short word rotated to Y. This
contradiction proves that **no pair can be empty**.

Finally any choice of axis in F empties one pair.
This proves uncolourability by hand.

## 3. Verification and minimality within the construction

Run [six_blockers.py](six_blockers.py) with Python 3 and
assertions enabled. Its function `build()` returns all ray
coordinates in increasing powers of t, and the 91 required
triples as zero-based indices. The ring arithmetic is exact.
Indeed t² = (√5−1)/2 has a negative conjugate and cannot
be a square in the real quadratic field, so t has degree four.

The script uses signed cyclic images, identifying reverse
words. Reversing a word uses the same bases in reverse
order. At the final step the endpoint is perpendicular
to the arrival, hence projects onto its partner. Continue
backwards, since each partner is perpendicular to the
preceding arrival.

The six short words and twelve long words give respectively
6 and 84 distinct bases besides F. There are 387 perpendicular
pairs. The script checks the following facts by branching
on individual rays and propagating each basis with just one
remaining option. For every successful assignment it checks
all required triples and all imposed pairs again.

* All 91 required bases are individually essential even
  with every perpendicularity imposed. Among the 114 pairs
  outside those bases, 90 are individually essential. The
  remaining 24 can all be dropped together.
* Before requiring F the six centres admit exactly nine
  patterns, all six or one member of each pair. The
  exclusion of all other patterns already follows from §2.
* Even requiring **all 103 geometric triples**, removing
  any one ray admits a colouring. This checks criticality
  of the full ray set as well as of the listed family.

The first check proves minimality under deleting constraints
from this particular list. It leaves open how few rays and
required bases can realise equality in general.

For equality with all geometric triples required see
[097a](097a-six-is-sharp-with-all-bases.md).
