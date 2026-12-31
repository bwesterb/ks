# Three simultaneous orders on perpendicular pairs

**Lemma.** In any real orthonormal frame take two perpendicular
pairs of interior rays, xy and zw, with the same exceptional coordinate
i in the sense of [047 §2](047-twelve-interior-rays.md). Write
(i,j,k) in cyclic order. For an edge e = xy put

    Dₐ(e) = lₐ(x)+lₐ(y),                  lᵢ(x) = log |xⱼ/xₖ|.

The three quantities **Dᵢ, −Dⱼ, −Dₖ** have exactly the same order
on these edges, including ties. Thus one comparison obtained by
matching two pairs of endpoints determines the comparison of the
other two sums, even when neither pair of summands is comparable
there.

**Proof.** Orient representatives so the products of corresponding
coordinates have one sign at i and the opposite sign at j,k.
By perpendicularity,

    exp(Dⱼ) + exp(−Dₖ) = 1.

Consequently −Dₖ is a strictly increasing function of −Dⱼ.
Their sum is Dᵢ since l₁+l₂+l₃ = 0. This proves the equivalence.
The comparison works for edges sharing a vertex as well.

## Propagating the lemma

Keep, in each of the three coordinates a, a partial order with
equalities on the 2n formal quantities ±lₐ(x). This also allows
comparisons between lₐ(x) and its negative. We never need to
evaluate logarithms. A real placement satisfies all the following
rules.

1. For a perpendicular pair xy with i = c(x) XOR c(y), impose
   lⱼ(x) < −lⱼ(y) and −lₖ(x) < lₖ(y).
2. For a relation vₐ(x) = vₐ(y) in the sense of 047, impose
   lₐ(x) = ±lₐ(y). Take the minus sign just when the signs
   σₐ of the two projections differ. This is equivalent to
   the octant XOR being neither 0 nor a.
3. Close each order by transitivity, substitution of equals and
   sign reversal. If two coordinates compare the same way between
   two signed rays, the third compares the opposite way. It is
   strict if either input is strict, and equal if both are equal.
   This follows by adding the two inequalities and using the
   zero sum. Compare, for instance, x with −y across all three.
4. For two imposed edges with common i, compare each of the three
   sums in the lemma by both possible matchings of endpoints.
   If a ≤ c and b ≤ d, the order between a+b and c+d is strict
   when at least one comparison is strict and otherwise equal.
   Conflicting outcomes across matchings or coordinates exclude
   that branch.
5. Propagate a known sum comparison back to every coordinate and
   matching. Given a+b < c+d and a ≥ c, infer b < d. If the sums
   agree, the order between b and d is exactly the reverse of
   that between a and c whenever known. Repeat until stationary.

Each step only adds equalities or strict comparisons. The process
terminates. A strict comparison within an equality class is
impossible. The tests are necessary, with no claim of sufficiency.

## Using the search

[log_order.hpp](log_order.hpp) implements the rules in the
`KS_SIGNED_ORDERS` branch of [relations.cpp](relations.cpp).
The default builds used for 047 through 047c are unchanged.
Compile with C++20 and assertions enabled. For example,

    g++ -std=c++20 -O3 -DKS_INTERIORS=12 generate.cpp -o /tmp/g12
    g++ -std=c++20 -O3 -DKS_INTERIORS=12 -DKS_SIGNED_ORDERS relations.cpp -o /tmp/r12
    /tmp/g12 | /tmp/r12 > /tmp/rows12

The independent selections hitting every interior triple can
be generated once per graph, then reused across octant assignments.
First hit all unmet triples. Then add any independent subset of
the remaining vertices. For a fixed selection we need only try
axes whose side edges it hits. Within one search node, cache
the feasibility test of individual relations. A row known to
offer at least as many valid choices as the current shortest
row can be skipped.

For graphs with many automorphisms, the code also sorts isolated
edge components among themselves and the two ends of each such
edge. A lexicographically least octant word among all relabellings
survives both the old automorphism test and the requirement that
the colours on an isolated edge be increasing. The remaining
duplicate key encodes the ordered colours of other vertices followed
by the sorted unordered colour pairs, minimised over all 24 octant
permutations. Equal keys therefore imply an explicit symmetry.
There are at most 28 bits in the key through fourteen vertices.

## Checks and scale

On all 126,864 graphs with twelve vertices, the signed build gives
10,973,667 octant assignments passing the initial test, then
1,747,149 orders after symmetry and initial comparison, 159,615
starts of the relation search, 990,788 nodes and **207** final
records. The old count was 72,911. Applying the same plane test
as in [047b](047b-twelve-forces-conway-kochen-or-peres.md) to
the new 207 gives the same two survivors. They are Peres 33 and
Conway–Kochen 31, both of rank 23 on 24 log variables.

For a reproducible workload at fourteen take lines 398 + 3001j,
0 ≤ j < 2874, numbering from one in the output of the fourteen-vertex
generator. The following counts are measured on this sample.

| Build | Octants | Orders | Starts | Search nodes | Records |
|:---|---:|---:|---:|---:|---:|
| Original | 757,725 | 155,264 | 26,941 | 11,419,820 | 6,071,101 |
| Signed | 757,725 | 46,337 | 4,504 | 36,970 | 122 |

The difference is particularly large for sparse graphs whose
candidate colourings formerly led to many mutually inconsistent
equalities. These are counts of search states. They do not prove
a lower bound at fourteen interiors.
