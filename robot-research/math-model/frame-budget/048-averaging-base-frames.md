# Counting interior rays over the frames of the bases

**Theorem.** A real uncolourable set in dimension three takes at least
**23 rays**. If it has 23 rays, it has at least **12 bases**. For
ray-critical sets on 29 or 30 rays with 11, 12 or 13 bases, some
base frame has **at most n−10 interior rays**, even with unrestricted
multiplicities. Every frame has at least thirteen interior rays in
this range by [047b](../interior/047b-twelve-forces-conway-kochen-or-peres.md).

The point of the lower bound is the route through spherical averages,
matching and the classification at twelve interiors. There is no
appeal to a published lower bound or to the enumeration in 030c.
Several inputs, including 047b, are computer-assisted.

## 1. Two counts of the degree sum

Pass to a ray-critical uncolourable subset, taking all geometric
perpendicularities and triples. Let n ≤ 30 be its number of rays,
T the number of bases and E the number of extra perpendicular pairs,
those outside the bases. Every ray belongs to a base, since otherwise
we could restore it with value zero. At a ray write r for its number
of bases, m for its number of extra neighbours and d = 2r+m for its
degree. A private ray, r = 1, has m ≥ 1 since otherwise it can always
be restored by inspecting its two mates. In particular d ≥ 3.

For a base B write i(B) for the number of rays off all three coordinate
planes. The three neighbourhoods of its axes overlap pairwise in the
third axis alone. By 047b,

    i(B) = n+3 − Σ_{x in B} d(x) ≥ 13.                            (1)

Thus d ≤ n−16. Also the degrees of the ends of an extra pair sum to
at most n−13, by completing that pair to an orthogonal frame.

Call rays with r ≥ 2 shared. Define

    w = Σ(r−1) = 3T−n,    L = Σ(r−2)₊,    Z = Σ binom(r−1,2),
    M = Σ_shared m,       M′ = Σ(r−1)m,   S = Σ_B (i(B)−13).

The private count is p = 2n−3T+L. Expand the degree sum to get

    Σ_B (n−3−i(B)) = Σ r d − 6T = 2E + 4w + 4Z + M′.

In particular

    2E + 4w + 4Z + M′ + S = (n−16)T.                             (2)

Since 2E ≥ p+M, this gives

    (25−n)T + 4Z + L + M′ + M + S ≤ 2n.                          (3)

For a finer identity put p₁ = #{private m = 1} and
H = Σ_private (m−2)₊. Substituting 2E = 2p−p₁+H+M in (2) gives

    M′ + M + 4Z + 2L + S + H = (n−22)T + p₁.                    (4)

## 2. A short proof for n ≤ 22

Each base has degree sum at most twelve. Hence d ≤ 6. A ray in three
bases would have degree six with all six mates private. After deleting
this ray and its mates, restore it with value one and its mates with
value zero. No other base is affected. Thus the system is flat,
meaning r ≤ 2. We have L = Z = 0 and M′ = M.

Use **M ≥ 3** by [041e](../matching/041e-two-extra-ends.md),
[041f](../matching/041f-two-exceptional-edges.md) and
[041g](../matching/041g-one-exceptional-edge.md). An extra pair
between shared rays would have degree sum at least ten, impossible
by the extra-pair bound of nine. See the dependency check below.
Now (3) gives 3T ≤ 44−6, so T ≤ 12.

Call a base mixed if it has one or two shared rays. Let s count
mixed bases and q(B) count shared rays in B. In the flat case

    W = Σ_B binom(q(B),2) = 2w−s.

At least two shared rays have extra neighbours, since m ≤ 2 there.
Each such ray has degree at least five and occurs in two mixed
bases, since 5+4+4 > 12. Two such rays cannot occur together, since
5+5+3 > 12. Hence s ≥ 4. With A = 155524 the winner bound of
[013](../flat/013-flat-pair-budget.md) and (2) give

    10⁷ ≤ A(2E+4w) − 231628s
        ≤ A(6·12−3) − 231628·4 = 9804644.

This proves the first assertion.

**Dependency check.** Section 2 of 041f cites 037b to exclude an odd
exposed component with one boundary ray on fewer than 23 rays. To
avoid that input here, use the independent size bound d+q ≥ 14 from
041g §1, where d now denotes the order of the component and q its
boundary count. At q = 1 this requires d ≥ 13 and (3d+1)/2 ≥ 20
rays. At most two rays remain, insufficient for another exposed
component or a component of the perfect remainder. Strict expansion
then leaves no vertices in A of the matching decomposition. Thus
this is the entire graph, and both exceptional edges of 041f have
the sole boundary ray as their extra neighbour. The argument under
**The unique boundary** in 041f §2 applies directly and gives a
colouring. The order estimate for three-edge cuts there uses only
the eight-vertex obstruction of 045b. The proof in 041g uses just
the local list checks from 041f §1.

## 3. Allowing higher multiplicities

For general r put J = Σ_{r≥3} r. The mixed-base count now gives
W = 2w−L−s. Two useful inequalities are

    10⁷ ≤ A[(n−16)T − M′ − S − 4Z − 2L]
          − 231628s + 39710J − 129284H,                           (5)

    10⁷ ≤ 77762[(n−10)T − p₁ − (M′−M) − S − 4Z − 2L]
          − 231628s + 39710J − 51522H.                            (6)

For flat systems both right sides can be reduced by a further
71000p₁ by [046](../winner-backup/046-reflected-repairs.md).

Use units of 10⁻⁷. In the winner argument of 013, take the shared
winners first, then private winners in unmet bases. Charge the weaker
member of a conflict. For a shared ray x let z count its shared mates
in bases. A charge requires x to win somewhere but to lose to one of
k = m+z blockers. At r = 2 the local bound of 013 is

    Ak + C(2r−z),         C = 39710.

This works regardless of the multiplicities of its mates. At r ≥ 3
allow the same plus Cr. To see this, use the circle estimate of
[019](../four-bases/019-no-four.md), with G as in 013,

    10⁷ [(2r+k)G(2r/(2r+k)) − 2rG(1)] / 2 ≤ Ak + C(3r−min(k,2r)).

Here 3 ≤ r ≤ 7 and 0 ≤ k ≤ 14 because k ≤ d ≤ n−16. The inequality
on these integers follows by comparing squared sines with rational
Taylor bounds in [check.py](check.py). Run `python3 -B check.py`.
Since z ≤ min(k,2r), the claim follows.

At private rays the increments in
[011](../twelve-bases/011-bowtie-bound.md) give total cost at most
A Σ_private m − 129284H. Summing all charges, using Σ z = 2W and
Σ_shared r = 2w−L, gives

    10⁷ ≤ A(2E+4w−2L) − 231628s + 39710J − 129284H.              (7)

Apply (2) to get (5). Subtract half of (4), multiplied by A, from
the cost of M′+4Z+2L+S in (5), using A/2 = 77762. This gives (6).

## 4. At 23 rays

Every degree sum in a base is at most thirteen. Hence r ≤ 3. Put
h = #{r = 3}, so L = Z = h and J = 3h. Each of the 3h bases at these
rays is different, is mixed and contains a private ray of degree three.
Thus s,p₁ ≥ 3h. Since p = 46−3T+h ≥ 3h, we have 3T+2h ≤ 46.

Suppose T = 11. By (6),

    10⁷ ≤ 11119966 − 231628s − 347442h − 77762p₁.                 (8)

This already fails for h ≥ 1 and for h = 0 with s ≥ 5. In the
remaining flat case the graph of bases has w = 10 edges. It is
simple, subcubic and of girth at least five. Its v nonisolated
vertices number at least nine by the eight-vertex obstruction of
[046b §3](../winner-backup/046b-sinks-and-candidates.md). Then

    20 ≥ 3v−2s ≥ 27−2s.

Thus s = 4, v = 9 and the counts of vertices of degrees one, two and
three are 3,1,5. The five cubic vertices induce at least five edges,
necessarily a pentagon. All five remaining incidences on the pentagon
must go to the four mixed bases. This puts the degree-two vertex next
to two vertices of a pentagon, violating girth. Since
[036](../frame-average/036-ten-bases-always-colour.md) gives T ≥ 11,
we have proved 12 ≤ T ≤ 15. At T = 12 equation (6) also gives h ≤ 1.

## 5. A base with at most n−10 interior rays

Write R = Σ_B (n−3−i(B)). It suffices to show R > 6T. From (5),

    AR ≥ 10⁷ + 231628s + AM′ + (6A−3C)L,                         (9)

since Z ≥ L and J ≤ 3L. There are w−L shared rays. The graph on
them with edges for mates has W edges and no four-cycle. Write f(j)
for the following upper bounds on its edge count on j vertices from
[034b](../skeleton-general/034b-six-starting-rays.md).

| j | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| f(j) | 0 | 1 | 3 | 4 | 6 | 7 | 9 | 11 | 13 | 16 |

Hence s ≥ 2w−L−f(w−L), nondecreasing in L on 0 ≤ L < w.
For n = 29 or 30 we obtain the following bounds.

| T | w | min s in flat case | min s for L ≥ 1 | min R for L ≥ 1 |
|---:|---|---:|---:|---:|
| 11 | 3,4 | 3 | 4 | 76 |
| 12 | 6,7 | 5 | 5 | 77 |
| 13 | 9,10 | 4 | 6 | 79 |

The last column uses (9) with M′ ≥ 0. For flat systems
[041h](../matching/041h-shared-pair.md) gives M′ = M ≥ 3. The first
two rows follow again by (9). For the third, 046b gives E ≥ 19 on
29 rays and E ≥ 21 on 30 rays. Thus R = 2E+4w+M ≥ 81 in both cases.
This proves the claim without choosing any particular base in advance.
