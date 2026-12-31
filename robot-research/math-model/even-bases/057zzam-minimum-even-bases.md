# The first binary dependence of real bases is on 27 rays

**Theorem, computer-assisted.** On at most 29 distinct real
rays in dimension three, take a nonempty family of distinct
orthogonal triples in which every ray occurs evenly often.
Then the family uses **27 rays, each twice, in 18 triples**.
There is just **one incidence pattern**. Index the rays by
Aᵢ,Bᵢ,Cᵢ for i modulo 9. The triples are

    Uᵢ = (Aᵢ,Bᵢ,Cᵢ),         Vᵢ = (Aᵢ,Bᵢ₊₂,Cᵢ₊₆).

In particular U and V are two partitions of the same rays
into bases. Their union has binary incidence row rank 17.
Every real placement of this pattern has exactly the 54
displayed perpendicular pairs on these rays.

Consequently any basis-by-ray incidence matrix has full
binary row rank through 26 real rays. The bound is sharp,
even for a list of **all** the geometric bases. The
[companion note](057zzan-moving-twenty-seven.md) constructs
an example by hand and describes every placement.

Only the chosen even family is constrained in the proof.
There can be unused rays, further bases and additional
orthogonalities in the initial problem. The
[dodecahedral system](057zzal-dodecahedral-frames.md)
shows that a second pattern occurs on 30 rays.

**Corollary.** Through 29 rays the binary row rank
deficiency is at most one, and every KS system has
full row rank. Indeed, once this pattern is present,
any other basis must use at least two of the at most
two outside rays. There is room for at most one such
basis and it cannot enter an even relation. A proper
three-colouring of the 27 rays from the companion
note extends to a zero-one colouring of the whole
system. Select the colour containing the old member
of that basis, or any colour if there is no such
basis. Set the outside rays to zero.

## 1. Why a fourfold ray is impossible

Write n for the number of used rays, t for the number of
chosen bases and r(x) for the multiplicity at x. Suppose
x has 2r(x) mates, the other members of its bases. At
each mate y there are r(y)−1 further pairs, one from
each other basis through y. All their endpoints are
different, and none is x or a mate of x. Indeed two
distinct rays have a unique common perpendicular.
A shared endpoint would give two common perpendiculars
with x. A mate of x in such a pair would force its basis
through y to contain x.

Thus

    n ≥ 1 + 2r(x) + 2 Σ [r(y)−1] ≥ 1 + 6r(x)

where the sum is over mates y. Only r = 2 or 4 occurs.
Call a fourfold ray high, and let q count them. Then

    3t = 2n + 2q,       t even.

At a high x with h high mates the count gives n ≥ 25+4h,
so h ≤ 1 even through 31 rays. Each high belongs to at
most one basis with another high. Counting bases meeting
the highs gives t ≥ 7q/2, hence n ≥ 17t/14. For n ≤ 29,
this leaves t ≤ 22.

For each used ray z put p(z) = (x·z)² using unit vectors.
Summing the frame identity over all chosen bases gives

    t = Σ r(z)p(z) ≥ 4 + 2(8+2h) = 20 + 4h.              (1)

Indeed x contributes four. Each further pair at a mate
lies in a plane containing x, so its two p values sum
to one, with each counted at least twice. Both values
are positive since the endpoints differ from x.

It follows h = 0 at every high. If t = 20, equality in
(1) forces all sixteen endpoints to be ordinary and
every remaining ray to be perpendicular to x. Such a
remaining ray cannot meet an endpoint since that
endpoint already has a common perpendicular with x
among its mates. No basis containing any mate has
room for a remaining ray by construction. A basis of
three remaining rays is impossible in the plane x⊥.
Hence n = 25 with q = 1, contradicting 3t = 2n+2q.

For t = 22 we have q = 33−n ≥ 4, while 4q ≤ t gives
q ≤ 5. All eight mates of each high are ordinary, and
two high rays have at most one common mate. The union
of the mate sets therefore gives

    8q ≤ n−q + binom(q,2).

This fails for both q = 4 and q = 5. Thus no high occurs.

## 2. Enumerating cubic dual graphs

Make one vertex per basis and one edge per ray joining
the two bases using it. The resulting graph is cubic
and simple. A triangle would have three mutually
perpendicular shared rays and all three bases would
coincide. A four-cycle would give a square of rays,
again forbidden by uniqueness of the common normal.
Each component has at least ten vertices by looking
out to distance two from one vertex. Since t ≤ 18
the graph is connected. Its vertex-edge incidence
matrix has binary row rank t−1 since a relation must
take both or neither endpoint of every edge.

The [enumerator](even_duals.cpp) starts with one
vertex and completes the first vertex still needing
neighbours. Use all subsets of old neighbours followed
by as many new vertices as needed, with degree at most
three and distance at least four before each addition.
This generates every connected target up to relabelling.
Discard repeated graphs by the relabelling key of
[051k](../connectivity/051k-degree-four.md). Output
the line graph, one vertex per ray. Its triangles are
exactly the chosen bases.

## 3. Signs, then order

Use [057zzaj §§1–2](../path-signs/057zzaj-signs-and-rank.md)
on the line graph. For every choice of determinant
signs after the binary elimination and reorientation,
the sign of the unit dot product Dᵢⱼ is known on every
three-edge path with no immediate reversal. Pairwise
perpendicularities in the input give zeros and the
diagonal gives ones. Other pairs may be zero or nonzero.

The [sign solver](even_signs.cpp) iterates the identities

    Dᵢⱼ − Σ Dᵢₓ Dⱼₓ = 0,          x in a chosen basis.

If all nonzero terms have known and equal signs,
reject. If one term has one unknown factor and all
other nonzero terms have known and equal signs, force
the missing sign to give an opposing term. If instead
all the others vanish force the term to vanish. Ignore
terms with a known zero factor throughout.

For a surviving assignment use an order graph on
Pᵢⱼ = Dᵢⱼ² and 1−Pᵢⱼ. For a basis (a,b,c) and i
outside, put Pᵢₐ ≤ 1−Pᵢᵦ. This is strict if D(i,c) is
known nonzero, equality if known zero. For i,j outside
with Dᵢⱼ known nonzero, suppose only the term at a can
have its sign in the expansion over this basis and
at least one other term is known to have the opposite
sign. Then

    |Dᵢⱼ| < |Dᵢₐ Dⱼₐ|,       Pᵢⱼ < Pᵢₐ, Pⱼₐ.

Reverse every comparison on complements and reject
a cycle with a strict step.

Here are counts by the first test excluding a graph,
and the remaining two abstract candidates.

| Bases | Rays | Graphs | Binary | Signs | Order | Remain |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 15 | 1 | 1 | 0 | 0 | 0 |
| 12 | 18 | 2 | 2 | 0 | 0 | 0 |
| 14 | 21 | 9 | 8 | 1 | 0 | 0 |
| 16 | 24 | 49 | 37 | 12 | 0 | 0 |
| 18 | 27 | 455 | 76 | 376 | 1 | 2 |

## 4. Finishing the two candidates

Use the zero-based labels in the emitted graphs. In
both cases take 0,1,2 as the coordinate axes and set

    v₃ = (0,a,1),     v₅ = (b,0,1),     v₉ = (c,−1,a).

The first two use their perpendicularities to 0 and
1, and distinctness. The third is perpendicular to 3
and differs from 0 and 4, where 4 is the remaining
ray in (0,3,4). Thus a,b,c are nonzero. Moreover

    v₅·v₉ = a+bc ≠ 0

since both are perpendicular to 10 and if they were
perpendicular to each other, 5 would equal the third
member of the displayed basis through 9 and 10.

Starting with 0,1,3,5,9 in that order, after each
insertion repeatedly construct the least numbered
missing ray with at least two constructed neighbours.
Use the cross product of its two least numbered such
neighbours, in order, without removing common factors.
All rays are constructed and every such product must
be nonzero in a placement by distinctness.

In the first graph two required zeros expand to

    v₁₉·v₁₈ = −(a+bc)(a²b−ac+b)Q,
    v₂₂·v₂₁ = −(a+bc)(a²+1)²(ab−c)Q,

    Q = (a²b−ac)² + 2a²b² − abc + c² + a² + b²c² + b².

Here Q > 0 by completing the square in c in the
middle three terms. The second equation gives ab = c,
then the first gives b = 0, impossible.

In the second graph U₀ through U₈ are the following
ordered triples. They give exactly the claimed pattern.

    ( 0, 1, 2)   (25,26,24)   ( 9, 3,11)
    ( 8,19,17)   (15,10, 5)   (13, 7,20)
    (16,14, 4)   ( 6,12,18)   (23,22,21)

The [companion proof](057zzan-moving-twenty-seven.md)
verifies existence and the stronger absence of extra
perpendicularities in every placement.

## 5. Reproduction

From this directory run with assertions enabled.
The two renamed earlier entry points may give warnings.
The [integer polynomial checker](even_patterns.py)
also verifies the placement and colouring claims in
the companion proof. No Python packages are needed.

    g++ -std=c++20 -O3 even_duals.cpp -o /tmp/even-duals
    g++ -std=c++20 -O3 even_signs.cpp -o /tmp/even-signs
    /tmp/even-duals > /tmp/even-graphs
    /tmp/even-signs < /tmp/even-graphs > /tmp/even-last
    python3 even_patterns.py < /tmp/even-last

The graph search uses 65,092 nodes and retains 39,704
distinct partial or complete graphs. The sign stage
uses at most 16 residual bits after gauge fixing. The
combined run takes about two seconds after compilation.
