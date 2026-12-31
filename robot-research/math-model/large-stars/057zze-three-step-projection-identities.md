# Three-step projection identities and seventeen parity contexts

**Theorem, computer-assisted.** Fix a direction Y in real
dimension three. On the active rays, namely distinct rays
other than Y nonorthogonal to it, use orthogonal triples
and perpendicular pairs spanning Y as contexts. If the equations requiring
an odd number of selected vertices in each context are
inconsistent modulo two,
there must be **at least 22 active rays and at least
17 contexts**.

Thus in a system of order N a proof of Y forced zero using
only active parity at a member Y requires its degree to be
at most N−23. On at most thirty rays, a vertex of degree
eight or more never has such a parity proof. These parity
statements concern the active requirements alone, with all
other perpendicular exclusions ignored.

## 1. A local quadratic identity

As in [057zzb](057zzb-active-projection-matrices.md), let
aᵢ be the projection of a nonzero representative of Y onto
the ith active ray. Put Bᵢⱼ = aᵢ·aⱼ and pᵢ = Bᵢᵢ.
Each pᵢ is positive. Write i,j,k for an orthogonal triple of
active rays. If u is perpendicular to i and v perpendicular
to j, then

    pₖ Bᵤᵥ = Bᵤₖ Bᵥₖ.                                        (1)

Indeed expand the scalar product of aᵤ and aᵥ in the
orthogonal basis aᵢ,aⱼ,aₖ. Only its last summand can be
nonzero. Thus every path u,i,j,v with its middle edge in
an active triple supplies a **quadratic** equation in the
Gram entries. This applies with or without a parity argument.

More generally, on any perpendicular edge i,j, even without
a known completion, the rectangular block of B with row
indices perpendicular to i and column indices perpendicular
to j has rank at most one. Choose a unit common perpendicular
h of i,j. Every entry of this block factors as
(aᵤ·h)(aᵥ·h). Equation (1) is one of its two by two minors.
Only (1) is used below.

The linear projection equations of 057zzb write the entries
as homogeneous linear forms in free Gram parameters. Each
context contributes the vector equation that its projections
sum to Y. Use also pᵢ = Y·aᵢ and the zero entries on
perpendicularities. Reject forced zero scale or diagonal,
and call the first free parameter z. The checker verifies
that the squared length of Y is a positive multiple of z.

Collect (1) on degree-two monomials. Apply row elimination
and the division step of [057zzc §3](057zzc-parity-at-a-pole.md).
Whenever a row is divisible by z, divide out z and multiply
by each other parameter. A row forcing z² zero is impossible.
On the remaining patterns multiply the quadratic rows by
each parameter and repeat in degree three.

There are seven further exclusions by the signs of the
diagonal entries. Multiply each positive
diagonal pᵢ by z² and reduce it using the cubic rows,
preserving signs by using only positive rescalings of the
expression being tested. A zero or negative multiple of
z³ is impossible.

## 2. Parity patterns

By [057zzc](057zzc-parity-at-a-pole.md) a parity contradiction
has at least 21 active vertices. Take a smallest contradictory
sublist as there. It has an odd number of contexts, with
positive even incidence at every vertex it uses, and an
odd number k of pairs. Use the same
[generator](active_parity.cpp) on 21 vertices. The tests of
§1 leave two patterns at this order. Adjoin the pole and the
formal completions of the pairs as in 057zzc. On both
patterns the [squared-cosine test](../squared_intervals.hpp)
gives an exclusion at depth 34.

An odd sublist with at most fifteen contexts has at most
45−k incidences. On at least 22 vertices it must therefore
have exactly 22 vertices and k = 1. The generator on this
last case gives 82 patterns. Adjoin the formal completion
of the pair and the pole as in 057zzc. At depths 1, 8 and
34 the same squared-cosine test
leaves 8, 4 and 0 respectively. This proves the claimed
context bound.

## 3. Reproduction

Run `python3 -B active_cubic.py` from this folder with a
C++20 compiler and assertions enabled. The
[checker](active_cubic.py) needs no enumeration logs.
The generator now accepts an optional final argument for k,
used for order 22. Orders through twenty use 057zzc
unchanged.

At order 21 the counts below report the first successful
exclusion. The scale and diagonal columns count linear
identities forcing the squared norm of Y or one of its
projections to vanish. Every other column uses the tests
above.

| k | Patterns | Scale | Diagonal | Quadratic | Cubic | Sign | Interval |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 3 | 777 | 37 | 81 | 36 | 614 | 7 | 2 |
| 5 | 257 | 255 | 2 | 0 | 0 | 0 | 0 |
| 7 | 3222 | 2335 | 598 | 289 | 0 | 0 | 0 |
| 9 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
