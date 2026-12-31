# Four pair contexts with one ordinary mate at order 29

**Theorem, computer-assisted.** Consider a ray-critical KS family of
29 distinct real rays in dimension three with exactly twelve geometric
bases. Impose all perpendicular pairs and all geometric bases.
If a threefold ray X has exactly one ordinary mate Y, it has at
most two extra neighbours. Equivalently k(X) ≤ 3, with k as in
[056y](056y-the-cost-of-a-common-mate.md).

## 1. Four pair contexts

All rays other than X occur once or twice and the extra neighbours
of X are private, by [056v](056v-two-nonorthogonal-high-stars.md)
and [056z](056z-an-extra-pair-of-three-and-two.md). Write R for
full multiplicity. Suppose k(X) = 4, the maximum by
[024d](../single-centre/024d-five-untouched.md). The nine bases
away from X have four pair contexts, meaning bases (h,u,v) with
inactive h perpendicular to X and active u,v. One h is Y. The
other three h are the private extra neighbours of X. The other
five bases, called full, are untouched at X.

Four ordinary rays are active. For each of the four inactive
slots h write q(h) for the number of active ordinary mates in
its context. No active ray can be a mate of two inactive slots.
The following are all the possibilities, up to permuting the
three private h.

| q(Y) | Other three q | Repeating among the full bases |
|---:|:---|---:|
| 1 | 1,0,0 | 2 |
| 2 | 0,0,0 | 2 |
| 2 | 1,0,0 | 1 |

Indeed at most two rays repeat in the full bases by
[051l §3](../connectivity/051l-quadrant-switches.md). Thus the
sum of the four q is at least two. For a private inactive h,

    3+q(h) ≤ k(h) ≤ 8−k(X) = 4,

using [056n §4](056n-two-threefold-rays.md) on the extra pair
hX. Equality on the left when q(h) = 1 leaves h with sole extra
neighbour X. At most one private h can have this property. In
[058 §4](../neighbourhood-types/058-deleting-a-closed-neighbourhood.md),
each such h is an unpaired horizontal qualifying for deletion.
The surviving neighbour Y has R(Y) = 2, permitting at most
12−9−2 = 1 deleted basis. This proves the table.

## 2. Two local cuts

Retain a minimal set F of active extra pairs preventing a choice
with X selected, and use the notation and constraints of
[056bd §1](056bd-an-ordinary-mate-is-needed.md). Thus

    k_F(u) = number of active ordinary mates of u + Σ_{uv in F} R(v).

For every ordinary active u occurring in two full bases,

    k_F(u) ≤ 2.                                                     (1)

Indeed at X and u the common perpendicular must be present
with correction a ≥ 1 by [056y (1)](056y-the-cost-of-a-common-mate.md).
It cannot be a mate of u, so it is a mate of X and an extra
neighbour of u, with a = 1. Equality holds at X. Simultaneous
equality is impossible by 056y (2), hence k(u) ≤ 3. The extra
neighbour just found is discarded in k_F.

In particular no base among the nine can consist of three active
ordinary rays. Each of the three already has two active ordinary
mates. If its other base is full, (1) leaves no active extra
neighbour and no other ordinary mate. This contradicts the
omission argument in 056bd §1. Thus all three would have to
occur in pair contexts, necessarily three different ones.
The table allows at most two such contexts.

Second, if a private inactive h has q(h) = 1, then at **both**
active endpoints u of its context

    R(u)+k_F(u) ≤ 5.                                                (2)

The correction at u against X is one, with common mate h. The
only alternative in 056bd (1) is equality R(u)+k_F(u) = 6.
This would imply equality with the full count k(u) as well.
By 056y §2 there must then be one more contribution at h besides
X and the two mates in the context. This contradicts k(h) = 4
already accounted for by these rays.

## 3. Reduction and computation

On the nine bases the sharing graph is a subcubic forest with
four edges. At least two of the pair contexts have q = 0, giving
at least two isolated vertices. This excludes the four-edge
matching. Use [active_split.py](active_split.py) to verify the
remaining six shapes against [flat-data](../flat-data/check.py).
The identifiers are those of 056bd §2, with 10 denoting four
isolated vertices.

The calculation is the same as in 056bd, with four inactive
slots and two local changes.

* In [active_parts.hpp](active_parts.hpp) impose (1). When the
  right side consists of four isolated vertices it has exactly
  two or three of the four inactive slots. Indeed the left side
  then has no isolated vertex and either one or two of the
  contexts with an inactive slot contain ordinary rays.
* In [active_split.cpp](active_split.cpp) check the table by
  counting inactive slots with q = 1 and q = 2. If a pair has
  q = 2 its inactive slot is Y, so impose (2) on every q = 1
  pair. Otherwise there are two q = 1 pairs. In a terminal graph
  at most one of them can violate (2), as the violator requires Y.

The inactive slot Y occurs only once among the nine. In
particular the omission and degree arguments still apply by
[056bc §4](056bc-active-supports.md), which do not use the
upper bound of three on b. The two shapes with a degree-three
vertex are included as checks of the local rules.

## 4. Reproduction

Run in this directory with assertions enabled.

    g++ -std=c++17 -O3 -march=native active_split.cpp -o /tmp/active-split
    python3 -B active_split.py /tmp/active-split four

The columns are as in 056bd §4, with minimal counted after the
last test of (2). Every terminal graph is refuted.

| Left | Right | b | Roots | Nodes | Minimal | Terminal |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 10 | 4 | 2652 | 884 | 0 | 0 |
| 3 | 10 | 4 | 5525 | 211651034 | 6223615 | 1272803 |
| 1 | 9 | 4 | 7734 | 3243 | 0 | 0 |
| 0 | 9 | 4 | 40942 | 496830352 | 20157125 | 3461928 |
| 2 | 9 | 4 | 44004 | 891073292 | 34456345 | 7852194 |
| 6 | 8 | 4 | 65855 | 1313333729 | 32070125 | 7505732 |
