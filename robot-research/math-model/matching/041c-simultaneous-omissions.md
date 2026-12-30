# A simultaneous choice for the remaining bases

**Computer-assisted theorem.** Under the independent-exposed-set
hypothesis in [041b](041b-one-exceptional-ray.md), any remaining
uncolourable case has exactly 30 real rays, t = 3 and l = 5. Thus
the exceptional shared ray h belongs to three bases, and five bases
are loose. The shape of the rest is determined in §2 below.

The key is to test every omission in §4 of 041b together. One
part of the argument works in greater generality.

**Two alternatives.** Let h, q₁, q₂ be three distinct real rays,
each qᵢ nonorthogonal to h. If

    |h·q₁|² + |h·q₂|² ≥ 1,

then for any four disjoint bases avoiding all three rays there
is a colouring of these bases selecting h and at least one of
q₁,q₂. Here and below a unit representative is used in each dot
product. We need only the four listed base constraints and all
perpendicular pairs.

## 1. Labelling the loose bases

Use c = 8, 3 ≤ t ≤ 5, 3 ≤ l ≤ 8−t and the sets X,Y,P,Q of 041b.
The symbol l counts loose bases. Put R = |Q| = t−1. For the
two-alternatives result take R = 2 and the given bases as loose
bases, with no other bases needed. Call h,q₁,...,q_R the terminals.
Set

    w(x) = |h·x|²,       dᵢ = 1−w(qᵢ) > 0,       Σᵢ dᵢ ≤ 1.

The inequality follows from (5) in 041b, or by assumption for
two alternatives. Every qᵢ is active, meaning w(qᵢ) > 0.

A label of a loose ray is the set of terminals perpendicular to
it. A selection of one ray per loose base works if the selected
rays are independent and the union of their labels is empty or
a singleton other than h. Indeed select h and all but one of Q,
omitting the indicated qᵢ if any. When R ≥ 3 the qᵢ are pairwise
nonorthogonal since each pair of their weights sums to more than
one. With R = 2 only one is required. In the 041b setting the
remaining bases are covered by the matching there.

In a loose base each terminal hits at most one ray. A ray x hit
by h has w(x) = 0. A ray hit by qᵢ satisfies w(x) ≤ dᵢ. We have
an additional strictness property for the 041b cases with R ≥ 3.
Here t ≥ 4, so b = 0 by the end of 041b. At least t vertices of
Y touch marked vertices. Since y = 8−l ≤ 5 and R ≥ 3 members of Y
carry the qᵢ, some qᵢ lies in a base with a mate perpendicular to h.
Its other mate is then the projection of h onto the plane
perpendicular to qᵢ. Equality w(x) = dᵢ requires exactly this ray.
It cannot occur in a loose base. Thus for **at least one label
i** every loose slot hit by qᵢ satisfies w(x) < dᵢ.

Every loose base has a slot with empty label. Otherwise summing
the bounds on the slots, charging each nonhorizontal one to a
terminal hitting it, would give a sum below one. Indeed a skipped
qᵢ leaves positive slack, and the preceding strictness suffices
if R ≥ 3. In the remaining possibility R = 2 the three terminals
hit three different slots with equality. Then h lies in the span
of the two active slots x,y, with x hit by q₁. Equality implies
h lies in the span of x,q₁ as well. Since h is distinct from x
and q₁ is perpendicular to x, this gives q₁ = y, impossible.

## 2. Attaching the other bases when R+l = 7

We test R = 2 at l ≤ 4 directly. With R = 3 or 4 and R+l = 7,
use also the following bases forced by the equality description
of 041b. The same description at R = 2, l = 5 gives the shape
left over by the theorem.

In these cases y = t, b = 0, and x = y−(t−2) = 2 in the notation
of 041b. Indeed b = 1 would give l ≤ 10−2t, too small. Each of
the t marked vertices must be adjacent to a different vertex of
Y, so every marked vertex has degree one. Call the two unmarked
vertices of X the left and right vertices.

Each vertex of Y has its edge to a marked vertex. R further slots
are private, one each at different vertices. These R vertices
have one other edge each, to the left or right vertex. The last
vertex of Y has edges to both. The left and right vertices have
degrees two or three. Their numbers of neighbours among the R
vertices must therefore split as follows.

| t | R | l | Split |
|---:|---:|---:|---:|
| 3 | 2 | 5 | 1 + 1 |
| 4 | 3 | 4 | 2 + 1 |
| 5 | 4 | 3 | 2 + 2 |

In the last two rows the checker tries all three ways to split
the labelled Q up to interchanging the two sides. Each arrangement
gives 30 rays with the required triples, one ray for each shared
edge and a different ray for each private slot. These are necessary
orthogonalities in the original problem. Other contacts can be
ignored when refuting the geometry.

## 3. Checking the small cases

The enumeration in [omissions.cpp](omissions.cpp) uses K for l.
For each R it starts at two loose bases. One base always has
an empty label to use. It proves all the rows in §4 by increasing
the number of loose bases. Rows with R+K < 7 require only the
conditions of §1, including the existence of the strict bound
when R ≥ 3. Those conditions pass to any subfamily. In particular
the row with R = 2 and K = 4 proves the two-alternatives result.

Sort the labels in each base, with one empty label first. List
the two remaining disjoint masks in increasing order allowing
equality, then take all multisets of K such base types. Build
the graph with the edges in the loose bases and the indicated
terminal hits. No four-cycle is possible since two distinct rays
have a unique common perpendicular.

For each choice of labels, take any allowed independent selection
if one exists. In a counterexample some pair of this selection
must be perpendicular. Branch on adding the first such edge in a
fixed ordering, banning all earlier possibilities in later
siblings. Reject edges creating a four-cycle. When no selection
remains, it suffices to treat the cases minimal in the added
edges. Indeed a counterexample contains such a minimal subset,
which has its own branch of the search. If deleting a base
preserves failure the previous rows already exclude it.

Two quick tests use just the dᵢ. The checker uses them even on
graphs with some edges discarded. All the upper bounds involve
only retained edges.

* For each slot x record sets S of indices such that w(x) is
  bounded above by Σ_{i in S} dᵢ. Initialise with the empty set
  at horizontal slots, and each individual hitting index at other
  slots. Combine disjoint bounds on two slots of one base to give
  an upper bound on every exterior neighbour of the third slot.
  Indeed for a neighbour v of the third slot z,
  w(v) ≤ 1−w(z). If the three slots have pairwise disjoint bounds
  covering a proper subset of the indices, this contradicts the
  weight sum one in that base. For R ≥ 3 even a full union is
  impossible, since every bound using the strict index of §1 is
  strict by induction. We need not know which index is strict.
* For R ≥ 3 take any triangle with slots in three different loose
  bases. Their six remaining slots have total weight two. Reject
  if their nonhorizontal slots can each be assigned to a hitting
  index, using each index at most twice. The sum is below two by
  the same strictness argument.

Identify equivalent remaining graphs by permuting Q and the loose
bases. For each ordering, encode each slot by the terminals and
the loose bases in which it has neighbours. Sort the three encodings
within each base and minimise the resulting string over the
orderings. Equality of keys gives a relabelling of the whole graph.
Indeed there is at most one contact between two disjoint bases,
since two contacts would give a four-cycle. Thus for each such
contact its two slots are determined from the encodings alone.

After attaching the other bases when required and checking for
squares, use the [squared-cosine interval test](../squared_intervals.hpp)
of [028](../active-rays/028-fifteen-active-rays.md). Add the
constraint Σ dᵢ ≤ 1. Explicitly if Hᵢ is the current upper bound
on w(qᵢ), reject when Σ(1−Hᵢ) > 1, and increase the lower bound
on w(qⱼ) to at least Σ_{i≠j}(1−Hᵢ). This is the only change
to the interval checker. Failure to refute a case stops the run.

## 4. Reproduction

Run [run_omissions.py](run_omissions.py) with Python 3 and a C++17
compiler. It builds a temporary copy of the interval header with
the extra contraction.

```sh
python3 -B run_omissions.py
```

| R | K | Label multisets after square test | Nodes | Minimal failures | Representatives after bounds | Interval checks | Need depth 3 | Need depth 35 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 89 | 178 | 0 | 0 | 0 | 0 | 0 |
| 2 | 3 | 372 | 3369 | 52 | 17 | 17 | 0 | 0 |
| 2 | 4 | 1190 | 192828 | 6826 | 804 | 804 | 0 | 0 |
| 3 | 2 | 642 | 1284 | 12 | 0 | 0 | 0 | 0 |
| 3 | 3 | 5909 | 50761 | 2408 | 3 | 3 | 0 | 0 |
| 3 | 4 | 37906 | 5060860 | 413988 | 2560 | 2358 | 252 | 64 |
| 4 | 2 | 4722 | 9444 | 294 | 0 | 0 | 0 | 0 |
| 4 | 3 | 98607 | 816566 | 72210 | 16 | 24 | 10 | 3 |

The last three columns count calls starting at depth one, those
retried at depth three and those retried at depth 35. Attaching
the other bases can give multiple checks per representative or
none if all splits create squares. All checks succeed.
