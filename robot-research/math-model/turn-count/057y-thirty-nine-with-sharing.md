# At least 39 contacts with sharing at eleven geometric bases

**Theorem, computer-assisted.** Suppose a family of distinct real
rays in dimension three has exactly eleven geometric bases. Impose
all perpendicular pairs and all eleven bases. Write n for the number
of rays in bases. An uncolourable family requires the following
numbers N of contacts.

| n | Centres | Relation between centres | N at least |
|---:|---:|---|---:|
| 33 | 0 | — | **37** |
| 32 | 1 | — | **39** |
| 31 | 2 | in a common base | **40** |
| 31 | 2 | in no common base | **41** |

Here centres are rays occurring twice. A contact is a pair of
disjoint bases containing a perpendicular pair across them. The
first row is [057x](057x-thirty-seven-without-sharing.md). This
note extends its method to shared rays, strengthening
[057w](057w-thirty-seven-with-sharing.md). No assumption of
ray-criticality is made. The angular calculation uses neither
graph nor colouring enumeration. The minimum order remains open.

The key is to **count a win at a centre only once**. This changes
the angular cost to a sum over gaps of consecutive blockers, which
we can maximise by a short recurrence. We also use the fact that
a centre supplies repeated contacts at a private extra neighbour.
This allows a different price for every contact involving a centre.

## 1. Parameters and score

Discard uncovered rays. By [027c](../zero-arcs/027c-nine-required.md)
at least nine bases miss every ray, so each ray is private
(occurring once) or a centre. Thus the number of centres is
w = 33−n. At a centre x put

* z equal to the number of centre mates, meaning other centres
  in a common base with x,
* e equal to its extra degree, the number of perpendicular
  neighbours in no common base with x,
* b equal to the number of centres among those e neighbours.

We use

    2 ≤ e+z ≤ e+b+z ≤ 4.                                       (1)

For the lower bound try selecting x. The nine bases missing x
then need at most e+z prescribed zeros. One zero is always
possible by [057c §2](../type-costs/057c-one-and-two-terminal-table.md).
For the upper bound use the first section of
[024d](../single-centre/024d-five-untouched.md). At least four
bases avoid all neighbours of x by the sector rule. Equality
would force at least three bases through x, impossible. This
part of that proof holds at every order. The other bases are
the two through x, one per centre mate and one per occurrence
of an extra neighbour. No outside base can contain two
neighbours of x since x would complete them.

Use §1 of 057x with T = 11 and μ = 385. At an occurrence with
m contacts compare the score to

    27850 + 5100(m−2).                                          (2)

The total savings against these allowances cannot exceed

    8178.75 N − 295264.375,                                     (3)

by (1) of 057x. Count the winner events at each centre in union
over its two occurrences. This preserves the required lower bound
of one on the sum of probabilities, since a simultaneous winner
clash is necessary for every generic pole. Take no turn rewards
at centres. Keep them at private occurrences as in 057x. They
are distinct even when the supplying bases contain centres.

## 2. A new price for contacts involving a centre

Write X = cos²(2α) at a contact end in the notation of 057x.
If either end is a centre, use the following price at each end
instead of M,

    j(X) = μ (−77+210X+35X²)/64.

Indeed j(X)+j(Y) ≥ μ J by 2XY ≤ X²+Y². Thus (3) still holds.
Also j(X) ≤ E(X) since d′ ≥ 1450 in 057x, and j(X) ≤ 1011.

At a private occurrence, each mark that is a centre occurs twice
among its contacts. Indeed a private ray cannot supply a contact
by a mate of its own base, and an extra neighbour supplies one
contact per occurrence. Hence the new price affects only the
duplicate cases of 057x §2, which used E throughout. In those
cases each duplicate now saves **3150** against (2).

To check this, write r for the number of distinct marks. A
duplicate adds at most 1011, below 5100−3150 = 1950. When r = 2
in opposite quarters and there is a duplicate, use the repeated
mark bound of 057x to get 14700+15100 = 29800, below the allowance
32950 at m = 3 by exactly 3150. At r = 3 with a duplicate use
18780+15100+1011 = 34891, below 38050 by 3159. All remaining
cases follow directly from the quarter bounds there.

For the calculation at x keep just one price per extra neighbour
per occurrence of x. Replacing the b omitted copies in each of
the two occurrences consumes at most 2·1011 b and restores
2·5100 b of allowance. This saves at least 8178 b. The e−b
private neighbours each save 3150 by the preceding paragraph.
Thus when counting a centre with e distinct extra neighbours
we may add **3150 e + 5028 b** to its saving, independently at
all centres.

## 3. Exact gap sum at a centre

In the projective circle of length π around x let the two pairs
of mate directions be A = {0,q}, B = {δ,q+δ} where q = π/2 and
0 ≤ δ ≤ q/2 by reflection. Take as blockers the e extra
neighbours and the z centre mates, forming a set U. A centre
mate can beat x only when x wins the other base. Thus to bound
the winner probability we may ignore all opposite wins, and ask
whether x wins at least once but some blocker beats x.

For a nonempty set S of directions write G(S) for the sum of
f over all cyclic gaps of S, with f as in 057x. The event just
described has probability

    P = G(U∪A) + G(U∪B) − G(U∪A∪B) + G(A∪B) − 4/3.                 (4)

Indeed the probability of winning against A and losing to U is
G(U∪A)−G(A), and G(A) = 2/3. Similarly use B. For their
intersection use G(U∪A∪B)−G(A∪B).

Deduct the sharing credit μ(21/4−J) once for this centre. With
X(t) = cos²(2t) and the extra neighbours at angles θᵢ, the score
after omitting the copies as in §2 is at most

    V = 10⁶ P + Σᵢ [j(X(θᵢ)) + j(X(θᵢ−δ))]
            + z j(X(δ)) − μ·35(1−X(δ))/8.                        (5)

The last term follows from J = (7+35X(δ))/8 on a sharing pair.
The z centre mates each supply one contact between the two bases
away from the common base of the mates, giving angle δ at x.

The table contains the upper bounds on V, then the lower bound

    R = 2·27850 + 5100(2e+z−4) + 3150 e − upper(V).

In fact x saves R + 5028 b including the private savings assigned
to it. At z = 2 the row marked ‘same’ is an improvement when
the two centre mates belong to a single base through x.

| z | e | Upper V | R |
|---:|---:|---:|---:|
| 0 | 2 | 45228 | 16772 |
| 0 | 3 | 55257 | 20093 |
| 0 | 4 | 62738 | 25962 |
| 1 | 1 | 36343 | 17407 |
| 1 | 2 | 53412 | 13688 |
| 1 | 3 | 61727 | 18723 |
| 2 | 0 | 28517 | 16983 |
| 2 | 1 | 51200 | 7650 |
| 2 | 2 | 60717 | 11483 |
| 2 same | 1 | 44617 | 14233 |
| 3 | 0 | 43606 | 6994 |
| 3 | 1 | 59706 | 4244 |
| 4 | 0 | 58695 | −2995 |

Thus, independently of order,

    Σ_centres (R + 5028 b) ≤ 8178.75 N − 295264.375.             (6)

For N = 38,39,40 the right sides are respectively 15528.125,
23706.875,31885.625. One isolated centre costs at least 16772.
Two adjacent centres cost at least 2·13688 and two isolated
centres at least 2·16772. This proves the claimed bounds.

## 4. Smaller orders

For comparison with the earlier eleven-base work, the same
estimate gives the following necessary conditions directly.
These orders have already been excluded by other arguments. Join
centres in a common base. The middle column lists degrees z in
this graph, with a star on a 2 whose centre mates are in the same
base. The graph has no square, and each triangle is a base since
the list is full. This exhausts the possibilities through four
centres.

| n | Centre degrees | N at least |
|---:|---|---:|
| 30 | 2\* 2\* 2\* | 41 |
| 30 | 1 2 1 | 41 |
| 30 | 1 1 0 | 42 |
| 30 | 0 0 0 | 43 |
| 29 | 3 2\* 2\* 1 | 42 |
| 29 | 2\* 2\* 2\* 0 | 43 |
| 29 | 1 2 2 1 | 42 |
| 29 | 1 2 1 0 | 43 |
| 29 | 1 1 1 1 | 43 |
| 29 | 1 1 0 0 | 44 |
| 29 | 0 0 0 0 | 45 |

Use (6) with R rounded down to 16700,13650,7600,4200 for
z = 0,1,2,3 respectively, or 11400 at a starred 2.

## 5. Checking (5) by a cyclic recurrence

Run from this directory after the checks of 057x.

```sh
g++ -std=c++17 -O3 center_dp.cpp -o /tmp/ks-center-dp
python3 -B centers_grid.py | /tmp/ks-center-dp
```

[centers_grid.py](centers_grid.py) generates directed enclosures
on a grid of pitch h = π/256 in units of 1/100 of a score unit.
It uses [enclosures.py](../enclosures.py) for f and the trigonometric
samples of 057v. [center_dp.cpp](center_dp.cpp) maximises (5)
on this grid.

Fix δ. For an oriented gap [u,v] between blockers, let F(S)
be the sum of f after splitting this gap at all internal
directions of S. Use the weight

    L(u,v) = 10⁶ [F(A)+F(B)−F(A∪B)].

Over the cyclic gaps these weights sum to the first three terms
of (4) scaled by 10⁶. Let p(t) = j(X(t))+j(X(t−δ)) be the
additional price of an extra mark. For a gap with k extra
marks to insert use the recurrence

    B₀(u,v) = L(u,v),
    Bₖ(u,v) = max_{u≤t≤v} ( L(u,t) + p(t) + Bₖ₋₁(t,v) ).

Angles can be unwrapped once, with ties allowed. With no fixed
blocker, choose a first extra mark u, add p(u), and take
Bₑ₋₁(u,u+π). Otherwise each choice of z fixed mates gives z
cyclic gaps. Maximise over the allocation of e marks among them,
using Bₖ for each. Only k ≤ 3 is needed by (1). Add the fixed
terms of (4)–(5) and take the maximum over δ ∈ [0,π/4] on the
grid.

To pass to arbitrary angles round each of δ and the extra
directions to adjacent grid points with their means preserved.
Use a **single** uniform random number for all roundings. This
preserves the cyclic order allowing ties, since q and π are grid
multiples. Each difference rounds to one of the two grid values
bracketing it, with mean preserved and variance at most h²/4.
This holds for every gap of each set in (4), including wraparound
and zero gaps after rounding.

The three positive gap sums in (4) have at most 16 terms by
e+z ≤ 4. Use f″ ≥ −1/15, with no error needed on the subtracted
sum by concavity. In (5) the 2e+z prices and the sharing term
each have second derivative at least −14000 in their angular
argument. For j this follows by convexity and j′ ≤ 385·280/64,
using X″ ≥ −8. Thus the correction added to the grid maximum is

    10⁶ h² (16/15 + 9·0.014)/8 ≤ 22.46.

This correction and all directed rounding are included in §3.
