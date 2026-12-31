# Four active ordinary rays at a threefold ray

**Theorem, computer-assisted.** Consider a ray-critical uncolourable
family of 29 or 30 distinct real rays in dimension three with
exactly twelve geometric bases. Impose every perpendicular pair
and geometric basis. If a ray X occurs three times, at least
**two** of its six mates occur twice at n = 29, and at least
**one** at n = 30.

## 1. The common problem

By [056v](056v-two-nonorthogonal-high-stars.md) and
[056z](056z-an-extra-pair-of-three-and-two.md), every ray
other than X occurs once or twice, and every neighbour of X
outside its bases occurs once. A ray occurring twice is called
ordinary. There are 34−n ordinary rays. Write H for the number
among the six mates, and put b equal to H plus the number
of neighbours of X outside its bases.

At n = 29 the case H = 0 is impossible by
[056bd](056bd-an-ordinary-mate-is-needed.md). Assume n = 29
and H = 1, or n = 30 and H = 0. In both cases

    34−n−H = 4,           2 ≤ b ≤ 3.

The lower bound follows from 056v §1. The upper bound for
H = 0 is [056y §5](056y-the-cost-of-a-common-mate.md), and
that for H = 1 is [056bf](056bf-four-pair-contexts.md).

Prescribe X at one and consider the remaining nine bases.
They contain the four ordinary rays nonorthogonal to X twice
each. Every other slot occurs only once among these bases.
This includes the b inactive slots, the neighbours of X.
No two are in a common one of the nine bases, since such a
basis would contain X.

Join two of the nine bases when they share a ray. This graph
is simple and subcubic with four edges and girth at least five,
hence a forest. If the four edges belong to the same component
we have a path or a fork, excluded by
[056bc §§3–4](056bc-active-supports.md) for both orders.

## 2. Remaining shapes

For the five remaining forests use the split into five and
four bases of 056bd §2. Its left and right identifiers give
the shapes in the table below. The active problem is identical
at the two orders. The possible ordinary mate of X occurs just
once here and is prescribed zero, so it has the same role as
an inactive private slot. The proof of (1) and (2) in 056bd
§1 explicitly covers this case, using 056bc §4. In particular
one must subtract the lost occurrence of the ordinary mate of
X before using the active weighted count. No information about
which inactive slot was this mate is needed.

Apply the enumeration, crossing bounds, minimality and symmetry
tests of 056bd §§2–3 unchanged. Every terminal graph is refuted
by the interval tests there. Here the argument `30` identifies
the four-edge shape family for **both** orders.

    g++ -std=c++17 -O3 -march=native active_split.cpp -o /tmp/active-split
    python3 -B active_split.py /tmp/active-split 30

The [driver](active_split.py) verifies the list of forests.
Use assertions and the counting conventions in 056bd §4.

| Left | Right | b | Roots | Nodes | Minimal | Terminal |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 7 | 2 | 41756 | 91477097 | 2913248 | 203386 |
| 5 | 7 | 3 | 44307 | 324111234 | 18975745 | 1925638 |
| 0 | 9 | 2 | 45432 | 359402774 | 9236261 | 1401922 |
| 0 | 9 | 3 | 57846 | 1409759831 | 60983661 | 9357514 |
| 1 | 9 | 2 | 6768 | 324135457 | 4701576 | 388110 |
| 1 | 9 | 3 | 9922 | 1094363866 | 26820327 | 2300347 |
| 2 | 9 | 2 | 47730 | 622274853 | 19228466 | 3502096 |
| 2 | 9 | 3 | 62326 | 2229976736 | 94993365 | 18334398 |
| 6 | 8 | 2 | 58169 | 1428164850 | 18440102 | 3865822 |
| 6 | 8 | 3 | 80939 | 3826311149 | 95903097 | 19715562 |
| | | Total | 455195 | 11709977847 | 352195848 | 60994795 |
