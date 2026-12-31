# A three-centre path on thirty rays

**Theorem, computer-assisted.** Suppose thirty distinct real rays
in dimension three are covered by precisely eleven orthogonal
triples. Impose every perpendicular pair and every geometric
triple. If the three repeated rays occur twice each and form a
path under the relation of sharing a basis, the system is
colourable.

The two bases corresponding to the edges of the path control one
another. The sum of their numbers of interior triples is at most
**five** in a putative counterexample.

## 1. Deleting the two bases

Assume uncolourability. Name the centres a,b,d along the path and
the four bases meeting them

    B = {a,b,c},       D = {b,d,e},
    A = {a,p,q},       S = {d,u,v}.

All other bases are loose. There is no extra pair among centres.
In particular a and d have common perpendicular b and orthogonality
would put them in the same triple. Use m, q, z and k as in
[056i §1](056i-two-pairs-of-centres.md), with q(x) denoting
a count. Let E count extra perpendicular pairs and set

    M = m(a) + m(b) + m(d).

First we show **E+M ≥ 39**. By
[040d §3](../turn-count/040d-multiple-centre-mates.md), writing ℓ
for the number of centres with k ≤ 2,

    10⁷ ≤ 8699735 + 73990(E−33) + Σ_centres R + 5720 binom(ℓ,2).

We discarded the loss on private rays. Credit each low-k centre
with 5720 to cover the last term since ℓ ≤ 3. Here are all values
of R from 040d and [042c §3](../three-bowties/042c-marked-comparisons.md)
before this credit, and the maximum after credit and subtraction
of 73990 m per centre.

| Centre | m = 0 | m = 1 | m = 2 | m = 3 | Adjusted maximum |
|---|---:|---:|---:|---:|---:|
| a or d | 197149 | 313630 | 409810 | 413690 | 261830 |
| b | 307000 | 457130 | 468360 | — | 383140 |

At E+M ≤ 38 the right side is at most

    8699735 + 73990·5 + 2·261830 + 383140 = 9976485,

a contradiction.

The nine bases left after omitting B and D are disjoint, with no
triple assembled across three of them since each omitted triple
lost its private ray. By [057i](../frame-cliques/057i-nine-disjoint-bases.md)
they have at most 30 contacts. The omitted rays b,c,e have no
extra pairs among themselves. A pair ce would make a new triple
through b. All remaining contacts are extra pairs. Thus

    E ≤ 30 + m(b) + m(c) + m(e).                                 (1)

## 2. Choosing the frame

Use B for the coordinate axes in the order a,b,c. An interior
ray has nonzero coordinates. A side has two interiors and a
normal in the plane perpendicular to one axis. Among the eight
bases disjoint from B, write g for the number of interior triples
and sᵢ for the number of sides at axis i. Thus

    (s₁,s₂,s₃) = (m(a), m(b)+1, m(c)),     g = 7−m(a)−m(b)−m(c).

The extra contribution at b is S, whose normal d forms a plane
pair with e. No centre outside B gives an extra neighbour of
any axis. Indeed c perpendicular to d would complete a further
triple with b. For the other frame D the same argument gives
g′ = 7−m(d)−m(b)−m(e). Thus

    g + g′ = 14 − M − m(b) − m(c) − m(e) ≤ 44 − E − M ≤ 5.

Choose the orientation with g ≤ g′, so g ≤ 2.

Every private ray has at least one extra neighbour. Otherwise
meet the other ten bases by
[036](../frame-average/036-ten-bases-always-colour.md) and restore
that ray if needed. Also m(d) ≥ 1. Prescribe a at one, meeting
B and A. By [027c](../zero-arcs/027c-nine-required.md) hit the
seven loose bases. If m(d) were zero, erase e,u,v and select d
to meet D and S, as b is already zero. The same holds for a.
The k bounds of 056i give

    1 ≤ sᵢ ≤ 3,    1 ≤ m(d), m(e) ≤ 3,    m(d) + m(e) ≤ s₁+s₃,

where the last inequality uses g ≤ g′.

## 3. Finite check

Use [056 §3](056-six-after-deleting-a-basis.md). Encode each
residual base by the word of octants of its interiors. The first
base is S, the marked side. The other seven can be sorted in any
order. Try all words satisfying the sign test. Simultaneous xor
with a constant expresses coordinate sign changes. Keep the least
representative, leaving the marked word first.

The 16+g interiors are all distinct. Use the same blocker rows as
[056e](056e-seven-through-thirty.md) and signed log comparisons as
[056f](056f-thirty-rays-eleven-bases.md). The following are the
local checks.

* In plane 1 the only perpendicular pair is p,q. Its members
  must each have an extra neighbour, necessarily interior.
  Require a mixed-sign relation R₁ as in 056f.
* In plane 2 the only pair is d,e. The marked side has normal
  d. Each member of this pair must have a further interior
  neighbour. In its group of R₂ count all interiors except
  the two endpoints of S. Those having the same sign as the
  endpoints count towards m(d), the opposite sign towards m(e).
  Impose the upper bounds of §2 on these counts.
* All remaining side normals are unpaired and distinct.
  Each must have an interior neighbour outside its side.
  Indeed prescribe a shared axis different from the one
  perpendicular to the normal, meeting B and one further
  basis. Omit the side and meet the other eight bases by 027c.
  If unhit we could now restore the side using its normal unless
  there were such a neighbour.
* Use the group bounds of 056f §3 with 8−sᵢ untouched bases at
  the ith axis. Count one contact at most per pair of the eight
  residual bases. An extra neighbour of d also contacts D, as
  does any extra neighbour of e. Enforce uniqueness of these
  contacts to D as well.

For speed, in each row replace relations by representatives of
the initial Rᵢ classes. For mixed-sign literals R₂(x,y), both
endpoints must join the group of the marked side. Thus in one
copy of the row replace each such literal by the requirement that
its positive endpoint join. In a second copy do this for the
negative endpoints. If a replacement is already true drop that
copy. Every original row implies both projected rows. During
descent only revisit rows unsatisfied at the parent.

## 4. Verification

In this directory with Python 3 and a C++20 compiler using
libstdc++, run

    python3 -B thirty.py

[thirty.py](thirty.py) builds on the 056f search with
[thirty.hpp](thirty.hpp) and [thirty_search.hpp](thirty_search.hpp).

| g | Forms | Nodes | Surviving leaves |
|---:|---:|---:|---:|
| 0 | 6 | 583,290 | 0 |
| 1 | 12 | 10,128,155 | 0 |
| 2 | 19 | 98,084,354 | 0 |
| **Total** | **37** | **108,795,799** | **0** |

The nine forms with (s₁,s₂,s₃) = (2,2,2) account for
86,443,327 nodes.
