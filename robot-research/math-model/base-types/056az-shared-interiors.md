# Shared interiors force long alternating paths

Use the hypotheses and notation of
[056aw](056aw-six-alternating-paths.md). In a real uncolourable
family impose all perpendicular pairs and a list of orthogonal
triples. Take a coordinate frame whose own triple is unlisted.
Assume four listed triples D₀,…,D₃ consist entirely of rays with
three nonzero coordinates and every other listed triple contains
a ray in at least one coordinate plane.

The four closed projective octants, excluding the axes, give
independent selections Sᵢ with exactly one failure Dᵢ each.
For i ≠ j there is an odd alternating path on the symmetric
difference of Sᵢ and Sⱼ joining the ray of Dᵢ in octant j to
the ray of Dⱼ in octant i. Write Lᵢⱼ for the shortest length.
Call the pair direct at length one, short through length three
and long from length five.

**Theorem, hand proof.**

* If Dᵢ and Dⱼ intersect then **Lᵢⱼ ≥ 5**.
* A nondirect perpendicular contact between disjoint Dᵢ,Dⱼ
  rules out one of the two short-path witnesses of 056aw.
  This also restricts which coordinate planes can be used
  on a length-three path.
* If the four Dᵢ are connected by shared rays then **Σ Lᵢⱼ ≥ 20**.
  If they form a three-leaf star through three different rays of
  one of them the bound is **24**. If three share the same ray
  the bound is **22** without any connectivity assumption and
  **24** with connectivity.

For instance these tests apply at a perpendicular extra pair
satisfying k(x)+k(y) = T−4 in the full geometric setting
of [056ax §5](056ax-terminal-budgets-at-a-plane-cut.md).
The four interior triples are then determined by the graph
before any coordinate signs are known.

## 1. Reading a contact in signed matrices

Write q = i XOR j and use s,t for the other two nonzero
octant indices. As in 056aw §3, choose unit representatives
for Dᵢ, using row signs for octant i. Index its columns by
1,2,3 so that column a has octant i XOR a. Thus its only
negative entry is on the diagonal. Denote the magnitudes
on the diagonal by dₐ and the positive off-diagonal entries
by uᵣₐ. Write Rᵢ(r,a) = uᵣₐ/dₐ. Use primes for Dⱼ and
its own row signs.

Set

    P = (Rᵢ(s,q), Rᵢ(t,q)),      Q = (Rⱼ(s,q), Rⱼ(t,q)).

The two path endpoints are the two q columns. In taking dot
products between the matrices we must change the sign of
row q of one of them. A short path requires Pᵣ Qᵣ ≤ 1 for
some r = s,t by 056aw (1).

Suppose column a of Dᵢ is perpendicular to column b of Dⱼ.
These are the possibilities, retaining the original column
indices for each matrix.

| Contact (a,b) | Consequence |
|:---|:---|
| (q,q) | Pₛ Qₛ + Pₜ Qₜ = 1 |
| (q,s), (s,q), (t,t) | Pₛ Qₛ > 1 |
| (q,t), (t,q), (s,s) | Pₜ Qₜ > 1 |

The remaining entries (s,t) and (t,s) pair rays of the same
octant, so they cannot be perpendicular.

The first row is the dot product. For (q,s) the zero dot gives

    uₛq d′ₛ = d_q u′_qs + uₜq u′_ts.

Thus Rᵢ(s,q) > Rⱼ(q,s) and Rⱼ(q,s) Rⱼ(s,q) > 1 by 056aw
(3). The case (s,q) interchanges the bases.

For (t,t) we have

    u_qt u′_qt = dₜ d′ₜ + uₛₜ u′ₛₜ.

On the other hand orthogonality within Dᵢ gives
uₛₜ uₛq = d_q u_qt + dₜ uₜq, so Rᵢ(s,q) > u_qt/uₛₜ.
Apply the same inequality at Dⱼ and multiply to obtain
Pₛ Qₛ > 1. Interchanging s,t proves the last row.

Now suppose the two triples share a ray. It belongs to one of
their two common octants. Say it occupies column s of Dᵢ and
column t of Dⱼ. Then both contacts (s,q) and (q,t) hold, by
orthogonality to the shared ray in its two triples. Consequently
both products exceed one and the path is long.

## 2. A forced coordinate along a short path

If Pₛ Qₛ > 1 and a length-three path exists, write the
successive nonnegative pairs in its chart as P,A,B,Q,
following 056aw §3. They satisfy

    P·A = A·B = B·Q = 1.

Then

    Aₜ ≥ Qₜ,      Bₜ ≥ Pₜ,      Aₛ < Qₛ,      Bₛ < Pₛ.

In particular the two intermediate vertices must have **nonzero
t coordinate**. This follows because Aₛ ≤ 1/Pₛ < Qₛ and
Bₛ ≤ 1/Qₛ < Pₛ. Thus Aₛ Bₛ < 1 and Aₜ Bₜ > 0. Comparing
A·B with B·Q and with P·A now gives the remaining two inequalities.
With the witness known from §1, even a graph with optional
edges can be tested for short paths using these restrictions.

## 3. Counting long pairs

Let h be the number of long pairs and d the number of direct
pairs. The six odd lengths give

    Σ Lᵢⱼ ≥ 18 + 2(h−d).

If a ray belongs to at least three Dᵢ, it belongs to exactly
three, since its own octant j excludes it from Dⱼ. Then h ≥ 3.
Every remaining possible direct pair uses this ray and a ray
from Dⱼ. The common ray cannot be perpendicular to two rays
of Dⱼ, as this would put it in Dⱼ. Thus d ≤ 1 and we get
twenty-two. If the intersection graph is connected, one further
pair shares a ray and h ≥ 4, giving twenty-four.

Suppose now that the intersection graph is connected and every
shared ray occurs twice among these four triples. The graph is
a tree. A triangle of intersections would make its three distinct
shared rays pairwise perpendicular and force equality of the
three bases. A four-cycle would give a four-cycle of rays, also
impossible since two distinct rays have a unique common normal.
In particular h ≥ 3. In the following argument relabel the four
bases and their missing octants together as needed.

### Star

Let D₀ be the centre and yᵢ its common ray with Dᵢ for
i = 1,2,3. Write σ(i) for the octant of yᵢ. These labels
are all different and avoid both 0 and i, so σ is a three-cycle.
For every leaf pair i,j we may choose the order so that
σ(i) = j. The endpoint in Dᵢ is therefore yᵢ, which is
perpendicular to yⱼ. But yⱼ has octant different from i.
A direct pair would make yᵢ perpendicular to two rays of Dⱼ,
putting yᵢ in Dⱼ. Thus d = 0 and the bound is twenty-four.

### Path

Let the path D₀,D₁,D₂,D₃ have successive intersections
u,v,w. Reverse the order if necessary so v has octant 0.
Then w has octant 1, since it avoids 2,3 and has different
octant from v. In the pair 13 the endpoint in D₃ is w.
It is perpendicular to v in D₁, whose octant is different
from 3. Thus 13 is not direct by the same two-ray argument.
This leaves d ≤ 2 and proves the bound of twenty.

In fact if u has octant 3, then d = 0 again. Pair 02 cannot
be direct, since v is perpendicular to u in D₀ and u has
octant different from 2. A direct pair 03 would give a
four-cycle through u,v,w and the member of D₃ in octant 0.
The latter ray is distinct from v since v occurs twice already.
Hence here too the bound is twenty-four.
