# Minimum supports give intervals for the heights of active rays

**Theorem, computer-assisted.** The conclusion of
[056bb](056bb-disconnected-ordinary-rays.md) also holds at **30**
rays. In a ray-critical KS system with twelve geometric bases,
if the threefold ray X has only private neighbours, then the four
ordinary rays do not form a connected graph under sharing bases.
Consequently at most **three** bases are loose. Together the
two results exclude these seven ordinary code multisets for any
number of extra pairs.

| Order | Excluded codes |
|---:|:---|
| 29 | 11 11 11 11 11, 20 20 20 20 22, 10 11 20 20 21, 10 10 20 21 21, 10 10 11 11 11 |
| 30 | 10 10 11 11, 10 20 20 21 |

The height bounds below also apply to prescribed choices in lists
of bases. They extend the use of complementary subfamilies from
[027h](../zero-arcs/027h-nine-context-cuts.md) by finding supports
for all rays simultaneously. They can be used after discarding
perpendicularities in an obstruction.

## 1. Two kinds of support

Consider a finite list of real orthogonal triples in dimension
three and a ray X. Call members of the triples nonorthogonal to X
active. Consider independent sets of active rays under some
specified perpendicular pairs, including all pairs in each
triple. A set meets a subfamily if it meets every triple there.
Allow selecting active rays outside that subfamily. Write
c(v) = |X·v|² for unit representatives.

For an active v distinct from X consider two numbers.

* i(v) is the smallest size of a subfamily that cannot be met
  with v selected.
* j(v) is the smallest size of a subfamily that cannot be met
  with v omitted.

Use infinity if there is no such subfamily. The subfamilies may
overlap. They are supports for prohibiting and requiring v,
respectively. Define B by the table of 027h §2.

| Cost k | B(k) |
|---:|---:|
| 0,1 | 0 |
| 2 | 1/9 |
| 3 | 1/5 |
| 4 | (279/500)² |
| 5 | (69/100)² |
| 6 | (7/8)² |
| 7 | (31/33)² |
| 8 | (1599/1600)² |
| ≥ 9, infinity | 1 |

**Support interval.** In any realisation,

    1−B(j(v)) ≤ c(v) ≤ B(i(v)).                                    (1)

Indeed a support of the first kind forbids X and v being selected
together. For the other direction use

    w = (X−(X·v)v)/√(1−c(v)).

This ray is perpendicular to v. A support of the second kind
forbids X and w being selected together, giving 1−c(v) ≤ B(j(v)).
In each application a selection with the two prescriptions and
all true perpendicularities would restrict to a selection with
the specified pairs. This justifies using supports computed from
a weakened graph.

More generally if a subfamily of size k requires selecting some
member of a set D, the squared norm of the orthogonal projection
of X onto span(D) is at least 1−B(k). Use the normalised component
of X perpendicular to that span as the second prescription. The
claim is automatic if that component is zero. For perpendicular
u,v this gives a lower bound on c(u)+c(v) whenever D = {u,v}.
The calculation here needs only (1).

## 2. Computing all supports

Use the graph of specified pairs on active rays. Let S range over
its maximal independent sets. Let M(S) be the mask of bases met.
For each mask M record the unions of S and of their active
complements over all sets with M(S) = M. Propagate both records
downward to every submask. This computes, for each subfamily,
the two unions over maximal independent sets meeting it.

The first union gives exactly the rays that can be selected,
since any independent set extends to a maximal one. For omission,
a ray v outside the subfamily can always be omitted if the
subfamily can be met. If v occurs in the subfamily, any independent
set omitting it and meeting the subfamily already contains a mate
of v. Thus extension to a maximal independent set cannot add v.
The second union therefore gives the exact omission test on
the rays occurring in the subfamily. In the application every
subfamily of at most eight bases can be met by
[027c](../zero-arcs/027c-nine-required.md), so this gives all
bounds in (1) with k ≤ 8.

The routine `Domains::visit` in
[active_support.hpp](active_support.hpp) enumerates maximal sets.
The vertices still compatible with the selection are partitioned
into available and previously tried vertices. A maximal set must
contain a vertex of the closed neighbourhood of any one such
pivot. Branch on the first available such vertex, transferring it
to the previously tried set for subsequent branches. Upon inclusion,
discard its closed neighbourhood from both sets. A leaf without
available vertices is maximal exactly when the previously tried
set is empty.

## 3. Geometry and the two shapes

Use the active reduction and the entire combinatorial search of
056bb §1–2. The only difference in the list of shapes comes from
having four ordinary rays, giving a tree on five bases with four
loose bases. There are two possibilities, a path and a fork.

At a terminal graph first use (1) on X and the nine bases. Apply
the following interval operations to the squared inner products
d(p,q), initially in [0,1], with zero on graph edges and the
bounds (1) on pairs with X.

* For each fixed ray the three entries to a basis sum to one.
  For an orthogonal pair their sum is at most one.
* A path p,a,b,q of perpendicular pairs gives

      d(p,q) = (1−d(p,b))(1−d(a,q)).

  Indeed in the frame of a,b and their common perpendicular,
  p and q have only the last coordinate contributing to their
  scalar product.

Use the same outward rounding and product routine as
[squared_intervals.hpp](../squared_intervals.hpp), with scale 2²³.
For each sum use the other upper and lower bounds to narrow the
remaining interval. Repeat for at most 24 passes or until the total
width is unchanged. For harder graphs try bisections including
the midpoint on both sides. If both boxes survive, keep their
coordinatewise interval hull. Repeat for up to three sweeps.
A further recursive split uses an interval chosen by the reduction
of the two widths. Stop at depth 64 or when the split budget is
reached, counting any inconclusive test as a survivor. In that case
use the original two tests from 056bb as well.

## 4. Moving one ordinary ray into the neighbourhood of X

The same two exclusions also apply on 29 rays when X has exactly
one ordinary neighbour Y, this neighbour is a mate, and **b = 2 or 3**
bases away from X contain neighbours of X. These b neighbours are
the inactive slots, with Y one of them. In particular b now counts
one more than the extra degree of X.

Indeed after deleting the three bases through X there remain four
ordinary active rays. Y occurs only once among the nine bases.
The active reduction of [056ba §1](056ba-isolated-threefold.md)
still applies. In the proof about omitting one base and restoring
an ordinary ray, a mate Y in the base left behind is already zero.

The only local inequality needing a check is at an active v with
common perpendicular Y to X. Write k(v) for the full weighted count
of [056y](056y-the-cost-of-a-common-mate.md), and k_F(v) for the
count on the reduced active graph. If Y is a mate of v, the
correction in 056y (1) is two but k_F(v) ≤ k(v)−1, because Y has
lost one occurrence. Thus r(v)+k_F(v) ≤ 6 as for every other
active ray with a mate in the inactive slots. If Y is an extra
neighbour of v, it disappears from the count altogether. This
gives r(v)+k_F(v) ≤ 5. All remaining arguments and the data for
the search on 30 rays are unchanged.

## 5. Reproduction

Run in this directory with assertions enabled. Both shapes use
the same binary. One may run them independently.

    g++ -std=c++17 -O3 -march=native -DKS_ACTIVE_SUPPORT active_components.cpp -o /tmp/active-30
    python3 -B active_components.py /tmp/active-30 30 5
    python3 -B active_components.py /tmp/active-30 30 6

The columns use the counting convention of 056bb. Type 5 is the
path and 6 the fork.

| Type | b | Core inputs | Loose graphs | Nodes | Interval checks |
|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 59 | 5369 | 233341612 | 832434 |
| 5 | 3 | 65 | 7650 | 639390401 | 3406063 |
| 6 | 2 | 29 | 2627 | 108251882 | 242155 |
| 6 | 3 | 36 | 3956 | 342289929 | 1122319 |
