# Omitting one or two of the golden poles

Let \(P\) be the thirteen rays of
[105b](../local-freedom/105b-first-irrational-angle.md).
A supported outsider is a ray outside \(P\) perpendicular to
some member of \(P\). All systems below are real, in dimension
three, with all geometric bases and perpendicularities imposed.

**Theorem, computer-assisted.** Extend \(P\) by supported
outsiders.

* With at most **fourteen** outsiders any specified pole in
  \(P\) can be assigned zero.
* With at most **twelve** outsiders any two specified poles
  in \(P\) can simultaneously be assigned zero.

The omitted poles in the second assertion can be perpendicular
or nonperpendicular. The conclusions concern the original poles.
They do not require the new positions to have any prescribed
coordinate field.

## 1. A cut in an arbitrary extension

Suppose \(X\) is uncolourable, contains \(P\), and has at most
30 rays. In the graph on the outsiders take any union \(A\)
of components containing all unsupported rays, allowing a choice
of further components. If every member of \(A\) has at most one
neighbour in \(P\), then

\[
                           |A|\ge9.
\]

Indeed put \(R=X\setminus(P\cup A)\). All members of \(R\)
are supported, and none has a contact in \(A\). Apply
[049zf](../fields/049zf-eight-outsiders.md) to \(P\cup A\).
Through two vertices of \(A\) no omission is needed, through
five at most one, through eight at most two. The required
omissions are in \(P\). For \(|A|\le2\) take any colouring of
\(P\cup R\) from [106b](106b-the-thirteen-golden-planes.md).
For \(3\le |A|\le5\) we have \(|R|\le14\), and for
\(6\le |A|\le8\) we have \(|R|\le11\). Use the theorem above
in those cases and extend over \(A\).

Equivalently, if the components containing unsupported rays
use fewer than nine outsiders altogether, some such component
also contains a ray fixed as the common perpendicular of two
golden poles.

## 2. Completion test

Use the groups and induction of 106b. The initial known set
\(L\) contains all outside bases and all overlaps of mixed
pairs. Here we must try **all** unions of those groups,
including the empty one. Colourings subject to omissions
need not satisfy the nonreal-basis test of 106.

We can now handle six active whole pairs. Indeed the endpoints
of the remaining pairs induce no triangle, since every outside
basis has already been included in \(L\). After forced
selections and in the absence of a conflict, apply
[106c](106c-six-independent-pairs.md) to the remaining pairs
with both endpoints available. Consequently the same path
argument as 106b works with paths of length at most six.

In the two-omission test there are at most twelve outsiders,
so no further argument is needed. In the one-omission test the
only other case is \(L\) empty with seven whole pairs. Let
\(p\) be the omitted pole. The checker finds colourings
omitting \(p\) that between them cover every other pole.
If some pair is away from \(p\), one of these choices leaves
at most six pairs active. Try the union of their option lists.

If all seven pairs are at \(p\), they use the entire budget.
No pair has both endpoints with two supports. This follows by
checking the mates of the eighteen double-support positions
of 106b, also tested in the code. Thus in each pair one can
select a ray supported only at \(p\). There are no contacts
between different pairs in the same plane. This completes
that case directly.

## 3. Verification

The [checker](omissions.cpp) shares [projection.hpp](projection.hpp)
with 106b. It tries all thirteen individual omissions and all
78 pairs, clearing the memoised sets each time. The program
checks that every visited state admits a required colouring
on its known positions and that the covering step succeeds.
Counts include repeated initial unions.

| Omit | Initial visits | Search nodes | Options before group test |
|---|---:|---:|---:|
| One | 2,815,371 | 3,309,614 | 498,327 |
| Two | 10,670,868 | 10,996,316 | 333,245 |

With assertions enabled, run

    work="$HOME/tmp"
    export TMPDIR="$work"
    g++ -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
        -fno-sanitize-recover=all omissions.cpp -o "$work/golden-omissions"
    python3 -B domination.py > "$work/golden-data"
    "$work/golden-omissions" one < "$work/golden-data"
    "$work/golden-omissions" two < "$work/golden-data"
