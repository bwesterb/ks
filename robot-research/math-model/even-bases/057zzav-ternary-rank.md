# The ternary and real incidence ranks agree through 31 rays

**Theorem, computer-assisted.** For any list of distinct
orthogonal triples of at most 31 distinct real rays in
dimension three, the basis-by-ray incidence matrix has

    rank over F₃ = rank over ℝ.

Thus any ternary row dependence is a multiple of the
difference between two partitions on either 27 or 30
rays, by [057zzau](057zzau-all-even-patterns.md).
In particular all KS systems through 31 rays have full
ternary row rank by [057zzaq](057zzaq-full-binary-rank.md).
Additional perpendicularities and unlisted bases are allowed.

## 1. An exceptional dependence needs at least four odd rays

By the minor criterion the ternary rank is at most the real
rank. If strict, take a real row basis and restrict to the
nonzero terms of a ternary dependence in it. All coefficients
lift to +1 or −1. Write n for the number of rays covered by
these t bases, r(x) for their multiplicities and Pₓ for the
orthogonal projector onto x.

Every r(x) is at least two. The two mates at x in each
of its r(x) bases are all distinct. For each mate y,
its r(y)−1 further bases give pairs of endpoints outside
x and its mates, all distinct by the unique common normal
argument of [057zzam §1](057zzam-minimum-even-bases.md).
Put s(x) = r(x)−2 and d(x) = Σ s(y) over mates. Thus

    n ≥ 1+6r(x)+2d(x),

so the multiplicities are two through five. At a twofold
ray the signs are opposite, at a threefold all equal, at a
fourfold evenly split, at a fivefold split four to one.
Consequently the integer signed sum of the incidence rows
equals 3f, with f equal to the majority sign at odd rays
and zero elsewhere. By the frame identity

    Σ f(x) Pₓ = (Σ f(x)/3) I.                              (1)

If f vanishes this is a real row dependence already.
With one, two or three terms a mix of signs is impossible.
Indeed, a positive right side needs at least three positive
terms by rank, likewise for negative terms after reversing
signs. Zero with both signs would require a pair of equal
rays. Thus at least three terms are necessary. Exactly three
would have the same sign and form a geometric basis by (1).

In that case subtract three times its signed incidence row,
adjoining it if missing. If present this contradicts real
independence. If missing this gives a real relation with
unequal absolute values of nonzero coefficients, excluded
by [057zzau §1](057zzau-all-even-patterns.md). Hence at
least four multiplicities are odd.

## 2. A density inequality

The next inequalities apply to **every** family with all
multiplicities at least two. Let E = Σ s(x) = 3t−2n and
let A be the sum of s(x)s(y) over unordered mate pairs.
Then

    6 (Σ s(x)² + A) ≤ (n−15) E.                            (2)

To see this put H = Σ s(x) Pₓ. At each unit ray x the
2r(x)+d(x) further pairs of §1 each contribute exactly
one to Σ (x·z)² over all rays z, since they span planes
containing x. Using t I = Σ r(z) P_z we get

    s(x) ≤ xᵀ H x ≤ t−2(1+2r(x)+d(x)).                    (3)

In particular t ≥ 5r(x)+2d(x). Equality forces all
remaining rays perpendicular to x. Such a remaining
ray can share no basis with any further endpoint since
that endpoint already has a common perpendicular with
x among the mates. No basis containing x or a mate has
room for a remaining ray, and the remaining rays cannot
themselves contain a basis. Thus equality requires
n = 1+6r(x)+2d(x).

Multiply (3) by s(x) and sum. Cauchy on the three
eigenvalues of H gives

    E²/3 ≤ tr(H²) ≤ E(t−10) − 4 Σ s(x)² − 4 A,

which is (2). The same proof with any positive integer
lower bound μ for all multiplicities, s = r−μ and the
corresponding E and A gives

    6 ((μ−1) Σ s(x)² + A) ≤ (n−3−6μ(μ−1)) E.

Indeed now the number of further pairs is 2(μ−1)r(x)+d(x)
and H = t I − μ Σ P_z.

Finally our chosen t rows are real independent, so

    t ≤ n−5.

The traceless projectors Pₓ−I/3 sum to zero on every
basis and span the five-dimensional traceless symmetric
space. Fix one basis as the coordinate axes. Their
traceless projectors span the diagonal part. Each axis
belongs to another basis giving a ray with both other
coordinates nonzero, supplying that off-diagonal entry
alone. Thus the real incidence kernel has dimension at
least five.

## 3. Generating the signed families

The [generator](ternary.cpp) and [shared utilities](frame_profile.hpp)
use m,h,k,l rays of multiplicities 2,3,4,5 respectively.
Thus n = m+h+k+l and 3t = 2m+W for W = 3h+4k+5l.
Call all but the twofold rays high. The sum A of (2)
is at least max(0,W−t,2W−3t). Indeed a basis containing
i high rays contributes at least binom(i,2), which
dominates both i−1 and 2i−3.

Let a and b count the positive majority signs among
the h and l rays. The number of positive bases is

    (m+2k+l)/3 + a + b,

by counting slots. Reversing all signs allows
(a+b,a) ≥ (h−a+l−b,h−a) lexicographically.

Use a vertex per basis with a fixed sign, installing a
clique for each high ray in decreasing multiplicity,
then joining ordinary twofold rays across signs. For
each clique choose its vertices with the prescribed
sign counts of §1, with no vertex used more than
three times. Before installation, any two chosen
vertices must have graph distance at least four, or
be disconnected. A repeated pair would give two bases
sharing two rays. A shortest path of length two or
three carries distinct intersection rays, since
a previously installed ray is present on a full
clique. Closing such a path would either give three
distinct mutually perpendicular intersection rays in
three distinct bases, impossible by unique completion,
or give a square of rays.

The partial A and d(x) only increase, so one can
apply (2) and the upper bounds on d(x) of §2 while
installing cliques. At each basis vertex the weight
already installed is its current graph degree minus
the number of rays installed there, since each ray
of multiplicity r adds r−1 edges at that vertex.
This suffices to update both quantities.

To complete the ordinary edges choose one deficient
vertex and fill all its slots in every way. At either
stage the still isolated vertices of one sign are
interchangeable, so for each next vertex choice use
only the first eligible isolated vertex of that sign.
The choices inside a single clique or at a single
deficient vertex are in increasing order. Any given
subset can use the first available isolated vertices
by permuting the isolates before sorting.

At recursion boundaries repeated graphs may be
discarded. Every key is a full relabelling of a
graph with loops recording positive vertices. Higher
cliques are recognizable since the only triangles lie
inside them, by the distance restriction above. Thus
the graph recovers the rays with their multiplicities
and the unused slots. Score ties, including any from
unsigned overflow in refinement, can only cause
duplicate work.

## 4. The last four graphs

Apply [057zzaj](../path-signs/057zzaj-signs-and-rank.md) to
the graphs on rays, joining pairs of rays whose basis
cliques meet. This leaves four entries, allowing
isomorphs and repeats. The [last test](ternary_finish.py)
exhibits three distinct rays x,y,z and three bases
(a,b,c) disjoint from x,y,z, each satisfying

    a ⟂ x,        b ⟂ y,        c ⟂ z,

with three different choices of a. This is impossible.
Indeed b and c are parallel to a×y and a×z respectively,
so in the plane x⊥

    (y·z)(a·a) − (y·a)(z·a) = 0.

This homogeneous quadratic is nonzero. If y·z is
nonzero, evaluate at a nonzero vector perpendicular
to x and y. Otherwise the product of two nonzero
linear forms on the plane is nonzero as a polynomial.
Thus there are at most two projective choices of a.

## 5. Reproduction

Run in this directory with assertions enabled.

```sh
g++ -std=c++20 -O3 ternary.cpp -o /tmp/ternary
g++ -std=c++20 -O3 ../path-signs/sign_rank.cpp -o /tmp/paths
set -o pipefail
/tmp/ternary | /tmp/paths | python3 ternary_finish.py
```

The check took about 78 CPU seconds with local optimisation.
There are 491 profiles, 10,186 starts for ordinary edges,
21,202,931 ordinary search nodes and 2,321,048 output graphs.
The path tests reject the following counts at each stage.

| n | Parity | Edge | Rank | Lift | Last test |
|---:|---:|---:|---:|---:|---:|
| 27 | 59 | 0 | 0 | 0 | 0 |
| 28 | 5,981 | 5 | 0 | 0 | 0 |
| 29 | 14,105 | 0 | 0 | 0 | 0 |
| 30 | 108,457 | 0 | 0 | 0 | 0 |
| 31 | 2,190,650 | 1,763 | 14 | 10 | 4 |

There are no outputs at lower orders. For the last four
entries the script prints the witnesses before `4 rejected`.
