# Six rays generated beyond the Yu–Oh positions

Let X be a family of at most 31 distinct real rays in dimension
three. Suppose X contains the thirteen Yu–Oh rays Y. Let C be
the twelve terminal completions from [049zd](049zd-fourteen-rays.md).
Write \(Z=Y\cup C\) and \(P=X\cap Z\). Assume

\[
                       |X\setminus P|\le14 .
\]

This holds whenever X contains at least four members of C,
in particular for every covered 17-ray obstruction of
[073](../three-colours/073-seventeen-to-need-four.md).

Begin with P and repeatedly adjoin any ray in X which is a
common perpendicular to two rays already obtained. Call the
result Q. Put \(K=Q\setminus P\).

**Theorem, computer-assisted.** If X is uncolourable then
\(|K|\ge6\).

Thus for each indicated 17-ray obstruction in an uncolourable
system through 31 rays, **at least 23 rays** have rational
coordinates in its frame and at most eight lie outside Q.
In particular Q already carries an obstruction to simultaneous
omission of at most two rays, by
[049zf](049zf-eight-outsiders.md).

## 1. Generated rays

We prove the theorem by excluding \(k=|K|\le5\). Retain P
and delete outsiders until none can be removed preserving
uncolourability. Recompute Q in the smaller system. It can
only shrink. Every remaining ray outside P is now on a basis
and has degree at least three. By
[049zg](049zg-two-new-bases.md) at least two bases of Q meet K
and \(k\ge3\).

Call a neighbour in P a support. An old pair of perpendicular
positions in P cannot be completed by a ray of K, by the
description of C. Therefore bases of Q meeting K are either
triangles of its graph on K, or edges in K together with a
common support. Record the latter edges as M. Here M need
not be a matching. It is disjoint from all triangle edges.
At each vertex its degree in M is at most the number of
supports, since a fixed support has a unique mate for that
vertex.

### Enumerating K

Enumerate the graphs on k vertices without four-cycles.
Use [047](../interior/047-twelve-interior-rays.md) to generate
those of minimum degree one or more on orders up to k, padding
with isolated vertices. The empty graph cannot supply two
bases meeting K. For each graph try every subset M of the
eligible edges with at least two new bases in total. Assign
each vertex a type from \(0,1,2\), the number of supports
truncated at two. Require at least its M degree truncated
at two.

Starting with no placed vertices, choose an unplaced vertex
whenever the sum of its type and its number of placed neighbours
is at least two. If this gets stuck, the types cannot realise
a generated K. Indeed, the first vertex in a genuine construction
not yet placed would be eligible. Conversely the chosen order
need not be the original one. Every actual position is determined
from earlier positions in any such order.

At a placement step try the following possibilities.

* With at least two placed neighbours in K, take their common
  perpendicular.
* With exactly one, type one takes the common perpendicular of
  that neighbour and its guessed support in Z. Membership of
  this edge in M specifies whether that support must occur at
  the placed neighbour.
* In the other cases the type is two. Try every position in
  the 72-element set D of [049zg](049zg-two-new-bases.md),
  the common perpendiculars of two members of Z outside Z.
  For the first vertex of K the four representatives up to
  signed permutations of coordinates suffice.

Always use primitive integer representatives with first nonzero
entry positive. Require distinct positions outside Z and exactly
the specified edges to previously placed members of K. Choose
an exact support set of the given type. Include every neighbour
in Y and try each subset of the neighbours in C. Require an
edge to a placed vertex to have a shared support exactly when
it belongs to M.

A chosen neighbour in C is now required in P. An omitted one
is forbidden. Enforce consistency throughout. The final set
of required positions is denoted by R, the forbidden ones by
D₀. They partition the set of members of C with a neighbour
in K. Deduplicate by the set of positions of K and the set R,
up to common signed coordinate permutations.

As in 049zg §2, exclude the case of two positions
\((1,-2,0),(2,1,0)\) together with all four of their
C neighbours, allowing signed coordinate permutations.
By [049q](049q-nineteen-fixed-vertices.md) this forces
Conway–Kochen with ten generated outsiders.

## 2. Stopping at the generated positions

Use the full set of possible old positions
\(Q^+=(Z\setminus D_0)\cup K\).
Every colouring of it restricts to a colouring of Q.
Enumerate them by extending each of the 24 choices of 049zd
by independent selections of K. Require that a selected
vertex has no selected support and all new bases are met.
Every case considered here admits some colouring of \(Q^+\).

Write H for the remaining outside graph on \(X\setminus Q\)
and h for its order. It satisfies

\[
                 h\le\min(14-k,18-k-|R|).
\]

By construction each vertex of H has at most one neighbour
in Q. Use the omissions test of 049zf.

* Through eight outside vertices, if every set of size at most
  \(\lfloor h/3\rfloor\) in \(Q^+\) can be omitted, the
  colouring extends. Apply this also when only an upper
  bound on h is known, using the bound instead.
* Through nine outside vertices there is a further shortcut.
  Suppose some vertices in K occur in no new basis of Q.
  Try the subfamily of colourings setting all such vertices
  to zero. If any two positions can still be omitted together
  then either some colouring extends, or by 049zf §6 **every
  vertex of H has a neighbour in Q selected in some member of
  that subfamily**. In the latter case no vertex of H can
  be adjacent to any of the specified zeros. Each of those
  zeros then lies in no basis of X, contradicting minimality
  outside P.

The table first counts distinct cases after the nineteen-ray
exclusion, by number of bases of Q meeting K. Then come counts
removed at the two shortcuts and the remaining number of cases.

| k | Two bases | Three bases | Four bases | First shortcut | Second shortcut | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 13 | 0 | 0 | 0 | 0 | 13 |
| 4 | 4,115 | 6 | 0 | 4 | 66 | 4,051 |
| 5 | 554,047 | 4,981 | 1 | 94,950 | 431,309 | 32,770 |

## 3. Extending by at most eleven vertices

Use the support assignment search of
[049zd](049zd-fourteen-rays.md) with \(Q^+\) as the palette.
Generate H without four-cycles and with minimum degree two.
For each graph enumerate the matching of edges sharing a support
in Q. As before these edges avoid triangles of H, and cover
every vertex outside the triangles. They and the singleton
vertices give the roles. Use the signed rows of 049zd §2
with masks of up to 128 colourings.

The label on a role is its support in \(Q^+\), or a blank
if none. Permit blanks only at unmatched vertices of degree
at least three. When h is nine and all pairs in \(Q^+\) can
be omitted, use 049zf §6 to forbid blanks completely. When
a new C position is used as a label it must be counted
along with R. Their total number is at most \(18-k-h\).

Retain the distance tests and one- and two-role propagation
of 049zd §4. In place of the supported-triangle table, use
this necessary test on labels p,q,r assigned around a triangle
of H. They must be distinct, pairwise nonperpendicular, and

\[
    \det(p,q,r)^2\ \ge\
        4(p\cdot q)(q\cdot r)(r\cdot p).
\]

Indeed the first outside ray x is perpendicular to p and
satisfies
\((x\cdot q)(x\cdot r)=(x\cdot x)(q\cdot r)\).
For unit p take \(p=(0,0,1)\), \(q=(a,0,b)\), \(r=(c,d,e)\).
The binary quadratic in the first two coordinates of x has
discriminant \(a^2d^2-4be(ac+be)\), giving the stated
homogeneous test after rescaling p.

At each complete labelling check the graph of Y, R, K,
all other used C positions and H by
[squared-cosine intervals](../squared_intervals.hpp) at
depth one. Keeping fewer than the actual C positions can
only weaken this test.

## 4. Reproduction

In this directory run

```sh
python3 -B yu_generated.py
```

The [driver](yu_generated.py) supplies the common label
and graph data, compiles both checkers with assertions and
signed-overflow checks enabled and runs them. To repeat only
part of the search pass the desired values of k as arguments.
The [first checker](yu_generated.cpp) and [shared generator](yu_positions.hpp) implement §§1–2 and
the [second](yu_labels.cpp) implements §3. Every colouring
used in a remaining case is checked for independence and
coverage of all triangles in \(Q^+\) by the second checker.

| k | Assignment nodes | Interval tests | Unresolved |
|---:|---:|---:|---:|
| 3 | 6,993,254 | 3,062 | 0 |
| 4 | 74,050,129 | 4,684 | 0 |
| 5 | 40,839,166 | 0 | 0 |

No case survives. This proves the claimed generation bound.
