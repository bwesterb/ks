# More than 46 degrees across a selection with three bases missing

Put m = (5−√5)/4 = 0.6909830056… .

**Theorem, hand proof.** In dimension three let an independent set S
of real rays meet all but at most three required bases. If it cannot
be extended then **two rays of S have overlap strictly below m**.
In particular its angular diameter exceeds 46.29°.

This is a restriction on arbitrary independent sets in a KS system.
It does not require the rays in S to come from a cap selection.
The constant is a bound. Sharpness is open.

## 1. Energy of four or five rays in dimension three

Suppose all overlaps in S are at least m. Orient representatives
to have positive dot products as in [088](088-two-missing-bases.md).
Take N of these vectors uᵢ with repetitions allowed. We want
a unit vector h with small total cost

    C(h) = Σ (1−(h·uᵢ)²).

If G is the N by N Gram matrix, the minimum cost equals
N−λmax(G), by the common nonzero eigenvalues of UᵀU and UUᵀ
for U having columns uᵢ.

Write G = eI + mJ + E, with e = 1−m, J all ones and E
entrywise nonnegative with zero diagonal. Put S₀ = Σᵢ<ⱼ Eᵢⱼ.
The projection R onto the kernel of G has rank at least N−3
and |Rᵢⱼ| ≤ 1/2 for i ≠ j, since 2R−I is orthogonal. Thus

    S₀ ≥ −tr(RE) ≥ (N−3)e.

Testing on the vector of ones yields

    min C ≤ (N−1)e − 2S₀/N.

For N = 5 this is at most 16e/5 < 1. For N = 4 it is at
most 5e/2 < 1, but we need the sharper

    min C ≤ 3−√5.                                      (4)

For four rays some eigenvalue of E is at most −e, by testing
on a kernel vector of G. Taking its componentwise absolute
values gives a Rayleigh quotient at least e. Hence
Σᵢ<ⱼ Eᵢⱼ² ≥ e² by the trace of E². Put a largest entry at
positions 1,2. Then E₁₂ ≥ e²/S₀.

Test G on b = (r,r,1,1) with r = √5/2. Above the diagonal
the weighted excess satisfies

    Σᵢ<ⱼ bᵢ bⱼ Eᵢⱼ ≥ S₀ + (r²−1)e²/S₀ ≥ r² e,

since S₀ ≥ e and the middle expression increases on [e,∞).
Thus its Rayleigh quotient is at least the one for the comparison
matrix with G₁₂ = 1 and all other off-diagonals m. For the latter
b is an eigenvector of eigenvalue L = 1+√5, because

    2r+2m = Lr,        2mr+1+m = L.

This proves (4). Equality requires S₀ = e and E₁₂ = e,
hence just one duplicated pair. For a minimising h one may
then take Ub/‖Ub‖. The heights (h·uᵢ)² are 5L/18 on the
two equal rays and 2L/9 on the other two.

## 2. Passing from blocked slots to costs

For any unit h write c(v) = (h·v)². A slot perpendicular
to a chosen ray p has height at most 1−c(p). If x is the
only available choice in a basis and the other slots are
blocked by p,q, we have

    1−c(x) ≤ (1−c(p))+(1−c(q)).

Suppose S cannot be extended. By 088 we can assume exactly
three bases are missed. Mark their slots available if they
are compatible with S. A fully blocked basis is impossible
by 088. By [088b §2](088b-sharp-three-bases.md) some basis
has just one available slot x. Select it, recording two
blockers p,q ∈ S. At most two bases remain to be met.

* If a whole basis is now blocked, the sum of the three
  blocker costs is at least one, for every h. The blocker x
  occurs at most once in this basis. Replace its cost by
  those of p,q. This gives at most four rays of S with total
  cost at least one, contrary to §1. One can pad shorter
  lists by repetition.
* Otherwise the two remaining bases each have a single
  available choice, say y,z, and y ⟂ z by 088 §1.
  The four other slots have total height at least one,
  since c(y)+c(z) ≤ 1. Again their blockers have total
  cost at least one. If x is used at most once among them,
  substitution gives at most five rays of S, impossible
  by §1.

Finally x blocks one slot in each remaining basis. Take
s,t ∈ S blocking the other slots v,w. Now
[088b (3)](088b-sharp-three-bases.md) gives for every h

    3−√5 ≤ P + Q ≤ Σ_{u in (p,q,s,t)} (1−c(u)),

where P = 1−c(x) and Q = c(v)+c(w). Equality must hold
throughout at a minimiser in (4).

Equality in the Cauchy estimate of 088b (3) requires the
parameter there to be 1/(4A) and

    P/Q = (3+√5)/2,

by substitution of A = (3+√5)/4 in (1). Yet at the
minimiser of §1, P must equal the sum of the two costs at
p,q and Q that at s,t. There are just two costs of each
size. Their sums have ratio one, or

    (1−2L/9)/(1−5L/18),       or its reciprocal.

None is (3+√5)/2. This excludes equality and proves
the theorem.

## 3. Islands and a weighted test

Every subset of rays of a KS system of pairwise angles at
most 45° misses **at least four** required bases. In particular
this holds for the rays of the system lying inside any one
convex island in [038e](../islands/038e-diameter.md).
The assertion concerns rays inside the region of poles.
The full set selected by such a pole can be much larger.

More generally, on the rays selected by a pole missing one
basis, join pairs with overlap below m. Give each vertex
weight equal to the number of required bases containing it.
Every vertex cover of this graph has weight at least three.
Indeed deleting weight at most two leaves a selection
missing at most three bases. For the graph joining pairs
with overlap at most μ of 088 the same argument gives at
least two, and for overlap at most 1/2 at least one.

In the setting of [088 §4](088-two-missing-bases.md), the
matching test for a 29-ray twelve-basis system can also use
this result. Take a matching of four edges and any additional
compatible private ray outside the eight matched bases. Among
these five rays there must be a pair with overlap below m.
