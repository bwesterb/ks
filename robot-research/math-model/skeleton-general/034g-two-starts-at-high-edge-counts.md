# A basis and two more rays in the dense cases

Use all perpendicular pairs of n distinct real rays in dimension
three. Given a set of known vertices, **close** it by adjoining
any vertex with two known neighbours, as often as possible. Its
ray is their unique common perpendicular. The operation uses only
vertices of the graph.

**KS consequence.** Suppose a ray-critical KS system on **29 rays
has at least 69 perpendicular pairs**, or one on **30 rays has
at least 72**. Then some basis and **two more rays** generate
every ray. Both extra rays can be taken interior to the basis.
This leaves at most four scalar parameters once a basis has
been fixed, with the discrete instructions still to be found.

In fact one can prescribe **any** end basis of any path of three
successive bases sharing two different rays. One extra ray can
be either new member of the far basis. From an arbitrary basis
three extra rays suffice. At 75 pairs on 30 rays **two suffice
from every basis**. Compare [034b](034b-six-starting-rays.md)
and [034d](034d-forts-and-counterexamples.md).

## 1. The underlying graph theorem

Assume only minimum degree three. Suppose there are at least
m perpendicular pairs. In each row of the table, **any s₀ rays
and at most one suitably chosen further ray generate all n**.
Moreover any h+1 rays suffice without a further choice.

| Method | n | m | s₀ | h | k₀ | L | D |
|---|---:|---:|---:|---:|---:|---:|---:|
| By hand | 29 | 70 | 7 | 15 | 10 | 0 | −26 |
| By hand | 30 | 72 | 8 | 16 | 10 | 0 | −26 |
| By hand | 30 | 73 | 7 | 16 | 11 | 1 | −12 |
| By hand | 31 | 76 | 8 | 16 | 10 | 0 | −42 |
| Using 104f | 29 | 69 | 7 | 14 | 11 | 0 | 4 |
| Using 104f | 30 | 72 | 7 | 14 | 12 | 1 | 20 |
| Using 104f | 30 | 75 | 6 | 12 | 11 | 1 | −28 |
| Using 104f | 31 | 75 | 8 | 15 | 11 | 0 | −12 |

The last three columns are intermediate checks defined below.
The first four rows only use [104d](../projective-incidences/104d-seventy-five-on-thirty.md)
and short counts. For the last four use the exact maxima of
[104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md)
on small sets. The rest of the proof is by hand in either case.

For an arbitrary set of j rays use the following upper bounds
U(j) on its number of edges. For the first four rows take

    j        0  1  2  3  4  5  6  7  8  9
    U(j)     0  0  1  3  4  6  7  9 11 13

    U(j) = floor((11j² + 469j − 250)/312)      for j ≥ 10.

The formula follows by bounding the correction at degree d in
104d below by 12(5−d) for d ≥ 3. If some vertex has degree
at most two, delete it for induction. The bound increases by
at least two per step. In the last four rows replace the values
at 10 through 18 by

    16  18  21  24  26  28  31  33  36.

Here is a quick check through nine. The graph has no four-cycle.
At order four at most four edges are possible, with equality
only for a triangle with a leaf. At five at most six are possible
by deleting a vertex of least degree from any seven-edge example.
At equality a vertex of degree two must have been added to the
four-edge graph. Only the leaf and its neighbour have no common
neighbour, giving two triangles sharing a vertex. There is now
no pair with no common neighbour. Thus at six one cannot have
eight edges, as this would again require a degree-two addition.
Ten edges on seven vertices would require minimum degree three.

Twelve edges on eight vertices would give a cubic graph. Each
vertex reaches six distinct vertices by paths of length two,
so at least two of its three neighbours are among those six.
Each vertex therefore lies in a unique triangle, impossible
since three does not divide eight. Fourteen edges on nine
vertices would give one vertex of degree four and eight of
degree three. The first reaches all eight by paths of length
two. Its four neighbours are paired off and have one edge each
to the remaining four vertices. These last four are each hit once
and would have to form a four-cycle.

## 2. A closed set and the cost of one more ray

Close the prescribed rays to S, of size s. Suppose S is proper
and no single further ray suffices. Put N = n−s. Each outside
vertex has at most one neighbour in S. Denote the ones with a
neighbour there by R and the others by K, of sizes r and k.
The minimum degree gives N ≥ 3. Counting edges gives

    k ≤ k(s) = U(s)+U(N)+N−m.                                      (1)

The last s ≤ n−3 with k(s) ≥ 0 is h in the table. This proves
the h+1 assertion. The column k₀ is k(s₀).

Each connected component C of the graph induced by R has a
neighbour in K. Indeed otherwise its complement is closed, so
|C| ≥ n−h. Starting any vertex of C fills C because every member
already has a neighbour in S. This gives s+|C| > h and hence
the whole graph, contrary to assumption. In fact S ∪ C is
itself closed since C has no other neighbours. This case is
possible only if k = 0 and C is the entire remainder. From
now on k > 0 and we only need to assume that no start **in K**
suffices.

For v in K let B be all the vertices added on starting v,
including v itself, and t = |B|. Then t ≤ h−s. Each vertex of
B except v sends at most one edge to S, and each remaining
vertex sends at most one to S ∪ B. Hence

    m ≤ U(s)+e(B)+U(N−t)+N−1.                                      (2)

Use e(B) ≤ U(t). For s₀ ≤ s ≤ h and 5 ≤ t ≤ h−s the right
side is below m except at s = s₀, t = 5, where it is m+L.
Thus **t ≤ 5**, and t = 5 requires s = s₀ and **e(B) ≥ 5**.
For example at 30 rays and 72 pairs with 104f, (2) at s = 7
gives upper bounds 73, 71, 71 for t = 5, 6, 7.

## 3. Counting the components met by a start

For each component C of R write

* c for its size and f for its number of edges,
* l for the number of vertices of K touching C,
* x for the number of edges between K and C,
* P for the sum over vertices of C of the number of unordered
  pairs of their neighbours in K.

Starting v in K fills every component it touches. Consequently
the sum of their sizes at v is at most four, and c ≤ 4.
For c = 1, 2, 3, 4 the possible values of f are respectively
0, 1, 2 or 3, 3 or 4. We first claim

    4(f+x) ≤ 4c + 2cl + P.                                          (3)

* At c = 1 we have x = l and P = l(l−1)/2. Even 3c suffices.
* At c = 2 at most one vertex of K can touch both ends, so
  x ≤ l+1.
* For a three-vertex path, x ≤ min(2l,l+2). Its ends have
  a common neighbour already and each edge allows at most
  one common neighbour. For a triangle x = l.
* At c = 4 a connected graph is a star, a path or a triangle
  with a leaf. In each case any three vertices contain two
  with a common neighbour. Thus x ≤ 2l.

Summing cl gives at most 4k. For v in K write dᵥ for its degree
within K. A pair of vertices of K has at most one common
neighbour. Hence

    Σ_C P ≤ binom(k,2) − Σᵥ binom(dᵥ,2),
    4 e(K) + Σ_C P ≤ binom(k,2) + 3k,                              (4)

since 2d−binom(d,2) ≤ 3. Count all edges as e(S)+r+e(K)+Σ(f+x).
Equations (3) and (4) yield

    m ≤ U(s)+2N+k(k+5)/8.                                          (5)

When s > s₀, the sum of component sizes at each v is at most
three by (2). In this case replace k(k+5) by k(k+1) in (5).
Putting k = k(s) from (1) contradicts m in every such case.
For s = s₀ even (5) as written excludes k ≤ 9 in all eight rows.

## 4. What a start filling four boundary vertices would require

We are left with s = s₀ and 10 ≤ k ≤ k₀. Deleting each component
C from the outside graph gives

    f+x ≥ m−U(s)−r−U(N−c).                                         (6)

For c = 2, 3, 4 the right hand side is at least 4, 7, 10
respectively, by substitution. Thus a component with c ≥ 2
touches at least two vertices of K, as one could give at most
3, 4, 6 edges respectively including its internal edges.

Suppose v in K touches components of total size four. Then B
in §2 is exactly v and those four vertices. If v touched two
vertices of one of these components, start a different vertex
of K touching that component. It fills the component, then v
and hence the whole of B, adding at least six vertices.
Thus v touches **each component just once**.

We need e(B) ≥ 5. If all its components in R were trees
we would have only four edges. Hence one contains a cycle.
Charge each such component at its size less one, putting
q = c−1 when f = c and q = c otherwise. We now have

    Σ_C ql ≤ 3k,                4(f+x) ≤ 4c + 2ql + P.             (7)

For the second inequality only the cyclic cases need checking.
A triangle has x = l. A component of size four has x = l
by the preceding argument, since each vertex touching it
already fills four boundary vertices.

As a result, (5) holds with k(k+1) in place of k(k+5).
The column D is

    D = 8(U(s₀)+2N−m) + k₀(k₀+1).

It must be nonnegative. Only two rows remain, and in both we
need k = k₀ since D < 2k₀.

## 5. The final quarter per boundary vertex

In these two rows (6) at k = k₀ gives f+x ≥ 3c in all four
sizes. We can replace 4c by **3c** in (7).

* At size one this was already observed.
* At size two x ≥ 5 gives P ≥ 4, more than the two needed.
* For a three-vertex path f+x ≥ 9 and x ≤ l+2 give l ≥ 5.
  Thus 4(f+x) ≤ 4l+16 ≤ 6l+9. For a triangle l ≥ 6 gives
  P ≥ 3 by spreading six contacts as evenly as possible.
* At size four a tree is impossible by §4, and in the cyclic
  case l ≥ 8 suffices.

This saves 2r from D. Both rows have r = 11, and even the
larger D is only 20. This finishes the proof. The optional
[arithmetic check](dense_closure.py) uses `python3 -B dense_closure.py`
and also checks the component inequalities at all the indicated
integer values.

## 6. Finding a starting basis

In a ray-critical KS system the graph is connected, every ray
lies in a basis and each has degree at least three. Otherwise
combine component colourings, restore an uncovered ray at zero,
or give a degree-two ray the value needed by its unique basis.

At orders 29 and 30 some basis F contains two different shared
rays. Indeed there are T ≥ 12 bases by
[056x](../base-types/056x-twelve-through-thirty.md), and each
ray belongs to at most T−10 by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
If each basis has at most one shared ray, there are at most
30−2T shared rays. For T ≥ 13 these cannot account for
3T−30 or more excess occurrences. At T = 12 we need six
twice-used rays, exactly one per basis. At order 29 this many
are already impossible. At order 30 they are independent by
[066k](../flat-cycles/066k-no-ordinary-extra-through-thirty.md)
and would colour the system.

Write B,F,G for the resulting path of bases, with z shared
between B and F and w between F and G. The end bases are
disjoint by uniqueness of the common perpendicular of z,w.
Start with B and either ray of G other than w. This recovers
w using z, then the third members of F and G. Thus we have
seven rays. The chosen ray is interior in B, since it is in
the plane perpendicular to w and is neither z nor the third
member of F. The table now supplies the other start if needed.
In the proof, whenever K is nonempty a successful start can
be taken in K. If K is empty the remaining connected component
fills from any vertex. Some remaining vertex is interior to B,
since at least fifteen are interior by
[047f](../interior/047f-fourteen-interiors.md) and the proper
closure has size at most fourteen.

From an arbitrary basis each further start can be chosen to
add at least three vertices by [034 §1](034-seven-starting-rays.md),
with interior choices as in [034b](034b-six-starting-rays.md).
Thus two starts reach at least nine and one reaches at least
six, giving the other claims.
