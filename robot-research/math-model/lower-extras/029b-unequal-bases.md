# Unequal degrees in the graph of bases force more extra pairs

**Theorem.** Take distinct real rays in dimension three with a family
of T required orthogonal triples covering them. Suppose every ray is in
one or two required bases and the family is uncolourable with all
orthogonal pairs prohibited from simultaneous selection. Let E count
orthogonal pairs in no required base. Make a graph H on the bases,
one edge per shared ray. Write

    w = |E(H)| = 3T − n,
    q(B) = degree of B in H,
    W = Σ_B binomial(q(B),2),
    D = Σ_{BC in E(H)} |q(B) − q(C)|.

Then

    311048 E + 231628 W + 158840 w − 39710 D ≥ 10000000.

The last term improves [013](../flat/013-flat-pair-budget.md).
D is the [Albertson index](https://www.pmf.kg.ac.rs/KJS/en/images/volumes/vol38/kjs38gutman71.pdf#page=6)
of H. Two different orthogonal triples share at most one ray, so H is
simple. Neither criticality nor an enumeration of KS graphs enters
the proof.

## On 29 rays

The integer lower bound improves for **419 of the 479** twelve- and
thirteen-base [incidence patterns](../flat-data/README.md).

| Bases | Patterns | Unchanged | Gain 1 | Gain 2 | Smallest old bound | Smallest new bound |
|---|---:|---:|---:|---:|---:|---:|
| 11 | 7 | 4 | 3 | 0 | 28 | 28 |
| 12 | 53 | 14 | 37 | 2 | 22 | 23 |
| 13 | 426 | 46 | 289 | 91 | 16 | 17 |

This compares directly to 013. Some special cases have stronger
separate results and a pattern may already be excluded geometrically.
In particular, [flat12](../flat-data/flat12.txt) lines 49 and 52 have
W = 3 and D = 6, raising E ≥ 27 to **E ≥ 28**. Together with lines
45 and 53 this proves the [rule of 23](../../notebook/17-motions-and-left-field.md)
there, since the total pairs minus bases minus rays is E + 2T − n
when all bases are listed.

On **30 rays** the same argument gives the following counts. We use
the graph generator of [flat-data](../flat-data/check.py). The sole
gain of three occurs for three disjoint copies of the star K₁,₃ and
one isolated base. Here w = W = 9 and D = 18 give E ≥ 24, up from 21.

| Bases | Patterns | Unchanged | Gain 1 | Gain 2 | Gain 3 | Smallest old bound | Smallest new bound |
|---|---:|---:|---:|---:|---:|---:|---:|
| 11 | 4 | 2 | 2 | 0 | 0 | 29 | 30 |
| 12 | 28 | 10 | 16 | 2 | 0 | 24 | 25 |
| 13 | 218 | 35 | 148 | 34 | 1 | 18 | 19 |

## Local calculation

Use the winner rule of 013. For a uniform random unit direction,
strength is the absolute projection on a ray. Take the strongest ray
in each base as its winner, ignoring ties of measure zero. Select all
shared winners, then private winners in still unhit bases. Every base
is hit. A conflict in a base uses two shared rays. Every other
conflict uses an extra pair. Charge the weaker endpoint of a conflict.
Some charge is always possible.

Use units of 10⁻⁷ and put A = 155524, C = 39710. A ray with one base
and m extra neighbours costs at most mA. At a shared ray x let a ≤ b
be the two numbers of shared mates in its bases, and let m again count
its extra neighbours. We claim its charge probability is at most

    (m+a+b)A + 2(2−b)C.                                      (1)

The former C coefficient was 4−a−b. The saving is b−a, precisely the
absolute difference of the two base degrees. Summing m over all rays
gives 2E and summing a+b over shared rays gives 2W. This proves the
theorem from (1).

If a=b use 013. If b=2, first count the event of winning somewhere
but losing to a mate in the base with two shared mates. This requires
winning the other base, so costs at most 2A by the single-base
calculation of [011](../twelve-bases/011-bowtie-bound.md). In the
remaining event x wins the base with both shared mates and loses to
one of m+a other blockers. This costs at most (m+a)A.

Only (a,b) = (0,1) remains. Call the shared mate p. A loss to p
requires winning the other base and costs at most A. When m = 1
the extra blocker alone costs at most A+2C by 013. This proves (1)
for m = 0,1. When m ≥ 3 there are at least four blockers, so the
two-base estimate of 013 gives (m+1)A. The case m = 2 needs the
following bound.

## Three blockers including one mate

In the [circle calculation of 011](../twelve-bases/011-bowtie-bound.md#the-circle-seen-from-the-common-ray)
put x vertical and use azimuth modulo π in units of π/2. For

    G(u) = (4/π) asin(sin(πu/4)/√2)

the absolute vertical coordinate G′(u) parametrises the relevant
heights with 0 ≤ u ≤ 1. At that height every blocker covers an arc of
length u on a circle of circumference 2. A win in one base means
lying outside the two opposite arcs of its mates. Let L be the length
where x wins somewhere and is beaten by at least one of the three
blockers. The total blocking and winning lengths give L ≤ 3u and
L ≤ 4(1−u).

**Claim.** L ≤ 2−u.

Write P for the arc of p and Q for its opposite arc from p's mate
in the first base. The gaps between P and Q are J and K, each of
length c = 1−u. They are exactly where x wins the first base. In P
and Q a win requires winning the second base. By period one, the
winning pieces there have equal length h ≤ min(u,c). Each is an
interval up to endpoints, since the gaps between consecutive winning
intervals of the second base have length u. Call the piece in Q the
interval I.

The arc P contributes h. Outside P the two free blockers must cover
points of J, I or K. No length-u arc can meet the interiors of both
J and K, which are separated by gaps of length u on either side.
All intersections below ignore endpoints.

* If a free blocker misses I, it contributes at most c outside P.
  The other contributes at most u. Thus L ≤ h+c+u ≤ 2−u.
* If both meet I but one gap J or K is missed by both, then
  L ≤ 2h+c ≤ 2−u, since 2h ≤ 1.
* Otherwise each free blocker joins I to a different gap. To do so
  they must traverse the two portions of Q outside I, of total length
  u−h. The other route would cross P, already of length u. These
  portions cannot contribute to L. Hence L ≤ h+2u−(u−h) ≤ 2−u.

This proves the claim. Integrating by parts at 1/2 and 2/3 gives

    (1/2) ∫₀¹ min(3u, 2−u, 4−4u) (−G″(u)) du
      = (4G(1/2) + 3G(2/3) − 4G(1))/2
      ≤ 545985 · 10⁻⁷ < (3A+2C) · 10⁻⁷.

This is (1) for the last case. Run `python3 -B unequal.py` for the
directed constants, local case checks, census, and a finite stress test
of the continuous arc proof.
