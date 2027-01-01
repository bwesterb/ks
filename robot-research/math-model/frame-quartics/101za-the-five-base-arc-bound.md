# The exact five-base bound for a prescribed arc

**Theorem, computer-assisted.** Prescribe a finite set S of real
rays in dimension three on one closed arc of angular width w < π/2
in a projective line. Given at most five orthogonal triples,
require an independent selection containing S and meeting every
listed triple. With p = cos w and p₅ as in
[101w](101w-sharp-five-base-overlap.md),

* If p > p₅, an extension always exists.
* If p = p₅, failure requires both endpoints in S. The endpoints
  and the five triples already form the unique obstruction of
  101w. Conversely that obstruction works with the two endpoints
  alone.

Here **0.6445796405805860 < p₅ < 0.6445796405805861**.
Thus prescribing a whole arc costs exactly the same angle as
prescribing just its endpoints through five bases. The preceding
bounds are [101s](101s-three-bases-and-a-prescribed-arc.md)
and [101t](101t-four-bases-and-a-prescribed-arc.md).

Consequently every arc of width less than arccos p₅, about
**49.866°**, misses at least six required bases of a real
Kochen–Specker system. Equivalently, if r(v) counts listed
bases through v, every such arc in every projective line has

    Σ r(v) ≤ T−6

over the rays of the system in that arc, where T counts all
listed bases. Indeed these rays are independent, so each hit
basis contributes once. At the threshold angle, equality with
five misses requires five disjoint missed bases.

## 1. Completing the arc

It suffices to study p ≥ p₅ and a putative failure. A singleton
arc can be enclosed in a slightly larger arc still satisfying
p > p₅. Write A,B for unit representatives of the endpoints
with A·B = p. For any unit ray X define

    q(X) = (A·X)(B·X).

Some member of the arc is perpendicular to X exactly when q(X) ≤ 0,
since arc members are nonnegative combinations of A,B up to
normalisation. Enlarge S by both endpoints, by any listed slot
in the arc, and by a blocking ray in the arc for each slot X
with q(X) ≤ 0. This is still finite and failure persists.

A failure needs five distinct triples by 101t.
No listed triple can be met by the enlarged prescription,
since [101t](101t-four-bases-and-a-prescribed-arc.md) would
finish the other four. If any triple now has at most one
available member, apply
[101y](101y-five-bases-forced-by-an-arc.md). It gives p = p₅
and the sharp configuration of 101w. In that configuration
every nonterminal slot has q > 0.15 except the six slots
perpendicular to one endpoint, by the interval enclosure in
[check_fifth_chain.py](check_fifth_chain.py). Each exception
is blocked only by that endpoint within the arc. Removing
even one of the six terminal contacts allows extension by
101w §5. Therefore failure for the original S needs both
endpoints, proving the claim in this case.

We prove the following separate statement for the remaining
case. It has a little slack.

**Lemma.** If p ≥ p₀ = 0.6445 and each of five distinct bases
has at least two slots with q > 0, those slots admit an
independent transversal.

This refers to marking exactly the slots with q > 0 available.
The argument below proves the lemma and completes the theorem.
In proving it, assume no listed basis has a member on the arc.
Otherwise, select one such member and the finite set of blockers
just used. The four-base theorem 101t then supplies a transversal
all of whose members have q > 0.

## 2. Pairs and light vertices

A context is either the pair of available rays of a triple or
its full three rays. Orient all available unit rays X so both
A·X and B·X are positive. Repeated available rays are identified.
For each pair U,V its omitted normal N has q(N) ≤ 0, so

    q(U)+q(V) ≥ p.

There is a source E = (1−t)A+t B for the pair with 0 ≤ t ≤ 1,
meaning a ray in its span. Indeed E can be chosen perpendicular
to N. The endpoints need not themselves be sources.

Call an available vertex X **light** if it is outside two
distinct pair contexts and it is perpendicular to a member of
each, with the two other members perpendicular to one another.
These contacts can include within-context edges of further
contexts. We claim

    q(X) < 0.315.                                             (1)

Let Y,Z be the two perpendicular choices. By projection in the
first pair, with its source E,

    (E·Y)(X·Y) = E·X.

By linearity at least one endpoint C gives
(C·Y)(X·Y) ≥ C·X. Thus Y is a weak step at pole X from C, as
in 101y §1. The same applies to Z. If the two steps start at
the same endpoint, say A, then x = A·X ≤ 1/3 by the bisector
bound of 101t §2. Decomposing B,X about A gives

    q(X) ≤ px²+x√((1−p²)(1−x²))
         ≤ (p+2√2 √(1−p²))/9 < 0.315,

using x ≤ 1/3 and p ≥ p₀. If the steps start at different
endpoints and w = q(X) ≥ 0.315, the three turns in 101y §3
give

    (2+p)w+p²/3+p³/(27w) ≤ 1.

The same proof applies with 0.315 in place of 0.32 since
the slope length product is at most 1/w < 8. The left side
increases in w ≥ 0.315 and p ≥ p₀ and exceeds 1.002 at their
lower endpoints. This proves (1).

In particular a pair cannot have both ends light.

## 3. The 24 patterns

Use the arbitrary-availability part of
[027g §2](../zero-arcs/027g-five-contexts.md#2-five-contexts-at-least-two-available-per-triple).
An obstruction has one of its 24 patterns, including the listed
further perpendicularities. Only these contacts will be needed.
We do not use the subsequent enumeration of two-valued source
assignments there.

| Method | Pattern numbers |
|---|---|
| A pair with both ends light | 0, 1, 2, 3, 4, 5, 14 |
| Projection certificates below | 6, 7, 8, 9, 10, 16, 17, 18, 19, 22, 23 |
| Four-variable test of [101zb](101zb-six-geometric-arc-cases.md) | 11, 12, 15, 20, 21 |
| Six-variable test of 101zb | 13 |

The [checker](check_arc_sources.py) regenerates the patterns
using [five_patterns.py](../zero-arcs/five_patterns.py). It
verifies the light witnesses in the first row and those needed
in 101zb, as well as all labelled contacts and context lists
assumed in 101zb. For the second row it verifies integer
certificates and coverage of the source domains.

## 4. Allowing an interval of sources

Use simultaneous projections of two or three test vectors as
in 027g §3. Take V₀ = A, V₁ = B and write Qᵢⱼ for the projection
of Vᵢ onto vertex j. For every triangle of required edges
the three projections sum to Vᵢ. In the three-vector cases put
V₂ = Q₀₀ and impose Q₂₀ = V₂ and Q₂ⱼ = 0 at each neighbour
of vertex 0.

For a pair u,v let Rᵢ = Vᵢ−Qᵢᵤ−Qᵢᵥ be its omitted projection,
and write R(t) = (1−t)R₀+t R₁. If a source parameter belongs
to [l,h], then R(t) vanishes there. Linearity gives

    R(l)·R(h) ≤ 0.                                            (2)

This handles arbitrary continuous source positions without
assuming they equal either endpoint. Narrower intervals can be
used if a whole interval estimate is insufficient.

Start with

    p₀(‖V₀‖²+‖V₁‖²) − 2 V₀·V₁,

add nonnegative multiples of (2) in pair order, then add
arbitrary multiples of the vanishing expressions

    (Qᵢⱼ−Vᵢ)·Qₖⱼ,      Qᵢᵤ·Qₖᵥ for edges u,v,
    ‖V₀‖²−‖V₁‖².

Every resulting form is positive definite on the solutions of
the vector equations above, by integer elimination applied
one coordinate at a time. This contradicts p ≥ p₀.

### Certificate format

Each row in [arc_sources.txt](arc_sources.txt) starts with
the pattern number, the interval word and the number of test
vectors. The word uses one character per pair.

| Code | Interval |
|---|---|
| `-` | [0,1] |
| `A`, `B` | lower and upper halves |
| `a`, `b`, `c`, `d` | consecutive closed quarters |

The remaining entries are integer multipliers in units 10⁻⁹.
First take the nonnegative multipliers of (2), then the
vanishing expressions in the order of 027g, namely for ordered
test-vector pairs i,k take the vertices in order followed by
within-context edges and then the extra edges. The final
coefficient multiplies the length difference.

The checker verifies every product of source quarters is
covered. It permits automorphisms preserving the contexts and
the extra edges, and simultaneous reversal t ↦ 1−t by exchanging
the endpoints. There are 41 two-vector and five three-vector
certificates. Floating point optimisation was used for discovery
only.

## 5. Replay

Use Python 3.10 or later and a C++20 compiler supporting signed
128-bit integers. Run in this directory with assertions enabled.

```
python3 -B check_arc_sources.py
g++ -std=c++20 -O3 check_arc_geometry.cpp -o check_geometry
./check_geometry
python3 -B check_fifth_chain.py
```

These commands check the new contributions. For the earlier
two-terminal theorem used in the forced case see the replay
instructions in [101w](101w-sharp-five-base-overlap.md) and
[101x](101x-the-other-five-base-cases.md).
