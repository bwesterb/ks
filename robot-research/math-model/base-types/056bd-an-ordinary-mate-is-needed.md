# A threefold ray needs an ordinary mate on 29 rays

**Theorem, computer-assisted.** Consider a ray-critical KS family of
29 distinct real rays in dimension three with exactly twelve geometric
bases. Impose all perpendicular pairs and all geometric bases.
If X occurs in three bases, at least one of its six mates occurs
twice. Thus an isolated threefold ray is impossible, irrespective
of the number of extra perpendicular pairs.

By [056v](056v-two-nonorthogonal-high-stars.md) at most one ray can
occur three times and all others occur at most twice. By
[056z](056z-an-extra-pair-of-three-and-two.md) each neighbour of X
outside its three bases occurs once. If no mate is ordinary, all
neighbours are therefore private.

The connected case was excluded in
[056bb](056bb-disconnected-ordinary-rays.md). We finish the proof
by dividing the remaining nine bases into groups of five and four.
Each contains an ordinary ray and none is shared between the two
groups. The two sides can be enumerated separately. There is a
useful cost bound for the extra pairs between the groups, in §3.

## 1. The active problem

Prescribe X at one. Use the reduction of
[056ba §1](056ba-isolated-threefold.md), including the observation
that b = 2 or 3 of the nine bases have an inactive slot, a ray
perpendicular to X. The other slots are active. A choice meets
each of the nine bases exactly once using active rays. Retain an
inclusion-minimal set F of extra pairs between active rays such
that every choice contains an edge of F. Every private active ray
needs an edge of F. So does every ordinary ray having two private
mates in one of its bases, allowing inactive slots among them.

Write r for the multiplicity in the nine bases, k_F for the number
of ordinary mates plus the sum of r over neighbours in F. Use

    k_F(v)+k_F(u) ≤ 8       on vu in F,
    r(v)+k_F(v) ≤ 5 + [v has an inactive mate].                    (1)

These are (1) of 056ba. We record an additional condition that
also works in the variant in [056bc §4](056bc-active-supports.md),
where one inactive slot may be an ordinary mate of X. Let
(h,v,w) be a base with inactive h and active v,w. Then

    r(v)+k_F(v) = 6    implies    k_F(w) ≤ r(v)+1.                 (2)

Indeed write R for multiplicity in all twelve bases. For active
rays R = r. In [056y (1)](056y-the-cost-of-a-common-mate.md)
at v with z = X the correction a is R(h), either one or two.
The full weighted count k(v) includes at least R(h)−1 beyond
k_F(v). Hence

    6 = r(v)+k_F(v) ≤ r(v)+k(v)−R(h)+1 ≤ 6.

Equality at v requires exactly two further contributions to
k(w) outside this base. Thus k(w) = r(v)+R(h) and subtracting
the contribution of h gives (2).

## 2. Two groups of bases

Join bases sharing a ray. This graph has nine vertices, five
edges, maximum degree three and girth at least five. For at
least two components containing edges the possibilities in the
table below are exhaustive. The component names Pj denote paths
on j vertices including a single vertex P1. S is the star on
four vertices and D the tree on five vertices with arm lengths
2,1,1. The identifiers also include the parts used for four
ordinary rays.

| Left | Components | Right | Components |
|---:|:---|---:|:---|
| 0 | P3 P2 | 7 | P2 P2 |
| 1 | S P1 | 8 | P3 P1 |
| 2 | P4 P1 | 9 | P2 P1 P1 |
| 3 | P5 | | |
| 4 | D | | |
| 5 | P2 P2 P1 | | |
| 6 | P3 P1 P1 | | |

[active_split.py](active_split.py) checks the pairs of identifiers
in §4 against all subcubic graphs of the indicated girth from
[flat-data](../flat-data/check.py). A component specifies all
triples up to renaming by using one ordinary ray per edge and
filling the remaining slots with private rays.

[active_parts.hpp](active_parts.hpp) works separately on each side.

* Enumerate the automorphisms preserving ordinary rays and
  adjacency in the graph consisting of the basis triangles.
  These triangles are exactly the bases, by the girth condition.
  Choose inactive private slots up to these automorphisms.
  They cannot be adjacent or share a mate by uniqueness of the
  common perpendicular with X.
* Rank possible extra pairs of active rays. Add pairs in increasing
  order, never forming a new triangle or four-cycle. Check (1)
  after each addition. Retain the lexicographically least list
  of ranks under the automorphisms preserving the inactive slots.
  Its prefixes must also be least. Indeed an image improving a
  prefix improves the entire list since the first entries of the
  sorted image can only decrease on adding pairs. A small rank
  uses a more significant bit in the implementation.
* At every prefix record the choices meeting all bases on the
  side without conflict. At least one must remain, since X can
  be prescribed for at most five bases by
  [027c](../zero-arcs/027c-nine-required.md). For each internal
  extra pair record choices meeting all bases and having it as
  their only conflict. These are also necessary by minimality of
  F. Stop if any required record is empty. Keep the automorphisms
  of the resulting side for the last symmetry test.

## 3. Covering the product of the choices

[active_split.cpp](active_split.cpp) combines sides with b inactive
slots in total. Add X and its edges to those slots. Let S and T
denote conflict-free choices in the left and right sides. For
each S the right rays already joined to S form a set Y. We must
hit every T, potentially by extending Y.

Precompute the right choices avoiding each Y. Also compute the
minimum additional weight c(Y) of rays needed to hit every such
choice. This is zero if there is none. For **any** missed choice T,

    c(Y) = min over j in T of r(j)+c(Y ∪ {j}).

Indeed every completion hits T at some ray j. This lower bound
is exact for the relaxed problem of hitting sets on the right
with no geometric restrictions.

At a node write k for the current k_F. A bound on the further
increase at ray i is the minimum of

* 5−r(i)+[i has an inactive mate]−k(i),
* 8−k(i)−k(u) over existing extra neighbours u.

Allow a prospective crossing ij only if these capacities suffice
to receive r(j),r(i), respectively, and k(i)+r(i)+k(j)+r(j) ≤ 8.
Also exclude distance at most three in the current graph, and
any previously forbidden crossing. Check (2) at the root and
after each addition.

A required endpoint still lacking an extra pair needs at least
one possible crossing. For each S the sum of the capacities in S
must reach c(Y). The possible new targets together with Y must
hit every T. For a missed pair S,T branch on its first new
crossing, prohibiting earlier candidates in later branches.
The implementation favours pairs with few options and may branch
as soon as only one option is found.

When every pair S,T has been hit, minimality precludes further
crossings. Check the required endpoints and require that removing
each edge of F separately enables a choice of all nine bases.
Use the internal records from §2 for internal edges. Keep the
lexicographically least vector of left neighbour masks in right
ray order under the two sides' remaining automorphisms. Finally
apply [056bc](056bc-active-supports.md) with depth 64, followed
if needed by [squared_intervals.hpp](../squared_intervals.hpp)
at depth 64. Every terminal graph is refuted.

## 4. Reproduction

Run in this directory with assertions enabled.

    g++ -std=c++17 -O3 -march=native active_split.cpp -o /tmp/active-split
    python3 -B active_split.py /tmp/active-split 29

Roots count pairs of side records before (2). Minimal and terminal
give the counts before and after the last symmetry test. An
unresolved terminal graph prints its masks and aborts the run.

| Left | Right | b | Roots | Nodes | Minimal | Terminal |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 7 | 2 | 6694 | 4743914 | 123331 | 8802 |
| 0 | 7 | 3 | 7147 | 15838768 | 1027449 | 126652 |
| 1 | 7 | 2 | 1018 | 4365616 | 53867 | 2686 |
| 1 | 7 | 3 | 1307 | 13524657 | 522047 | 35448 |
| 2 | 7 | 2 | 7067 | 9705863 | 363331 | 31404 |
| 2 | 7 | 3 | 7785 | 27125429 | 1872177 | 268263 |
| 0 | 8 | 2 | 10246 | 23775377 | 359863 | 73975 |
| 0 | 8 | 3 | 13175 | 72522726 | 2981363 | 627772 |
| 3 | 9 | 2 | 5358 | 18458486 | 560260 | 104557 |
| 3 | 9 | 3 | 6940 | 60802302 | 3142343 | 682918 |
| 4 | 9 | 2 | 2592 | 9250906 | 164583 | 26182 |
| 4 | 9 | 3 | 3488 | 32355387 | 1351051 | 220010 |
| 1 | 8 | 2 | 1520 | 19759517 | 160479 | 18148 |
| 1 | 8 | 3 | 2244 | 52373299 | 1142066 | 140477 |
| 2 | 8 | 2 | 10755 | 39349934 | 822149 | 205941 |
| 2 | 8 | 3 | 14185 | 113918187 | 4734500 | 1260454 |
| | | Total | 101521 | 517870368 | 19380859 | 3833689 |
