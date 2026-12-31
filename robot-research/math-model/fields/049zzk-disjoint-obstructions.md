# Two disjoint failures of proper three-colouring through 31 rays

Take distinct real rays in dimension three with all geometric
perpendicularities and bases. Call a family covered if each ray
belongs to a basis. An obstruction is a subfamily whose
perpendicularity graph has no proper three-colouring. The
subfamily itself need not be covered.

**Theorem, partly computer-assisted.** Suppose a covered family
of at most 31 rays contains two disjoint obstructions. Each of
the two contains a Yu–Oh copy. There are at least 30 rays in
the family and at least three rays of degree two.

In particular **no covered KS-uncolourable family through
31 rays contains two disjoint obstructions**. This follows by
[049zze](049zze-two-yu-oh.md), or by
[049zzf](049zzf-unique-yu-oh.md). The degree conclusion
alone suffices for ray-critical KS families. The order and
degree bounds are sharp by [049zzj](049zzj-thirty-rays-two-copies.md),
which classifies equality at order 30.

Thus in a covered KS-uncolourable family through 31 the
complement of every obstruction has a proper three-colouring.
If no single deletion gives a proper three-colouring, the
minimal obstructions must be pairwise intersecting with
empty total intersection. In particular there are at least
three of them.

## 1. Four crossings

Minimise both obstructions separately by vertex deletion.
By [049zzd](049zzd-uncovered-fifteen.md),
[049zzg](049zzg-disjoint-fifteens.md),
[049zzh](049zzh-twenty-four-sixteens.md) and
[049zzi](049zzi-seventeen-critical.md), the only remaining
case beyond two copies of Yu–Oh consists of Yu–Oh, denoted
by Y, and an obstruction D of size eighteen. The entire
family is now \(Y\cup D\). We prove this case impossible.

Use coordinates in which Y consists of all rays represented
by nonzero triples in \(\{-1,0,1\}^3\). A terminal of a
family means a missing common normal of one of its
perpendicular pairs. The twelve terminals C of Y are the
rays obtained from a body diagonal by multiplying one
coordinate by \(-2\). Each meets exactly two rays of Y
at right angles, one body and one face diagonal.

A crossing basis contains either a singleton from D, which
must be in C, or a pair from D, whose terminal must be in Y.
**Distinct crossing bases use disjoint subsets of D.**
In fact each D member with two neighbours in Y must be
in C. This follows by taking the cross product of two Y
members, giving a position in Y or C. At either neighbour
of that C member its basis partner is also in Y. For a D
member with only one neighbour in Y there is at most one
basis through that pair anyway.

The four body diagonals of Y are uncovered within Y and
are pairwise nonorthogonal. Choose one crossing basis per
body. They are distinct. On the D side these specify four
positions, each either a ray of D or a terminal of D. On
the Y side the corresponding positions are chosen from the
four menus
\[
  \{b,C_{b,1},C_{b,2},C_{b,3}\},\qquad b\text{ a body},
\]
where the C members have the indicated body as neighbour.
The menu positions are all distinct. A D member maps to
a C member and a D terminal maps to b itself.

## 2. Interval check

Generate all potential graphs of D by
[049zzi §1](049zzi-seventeen-critical.md), now with
\(9\le |R|\le13\), keeping the full perpendicularity graph
at a faithful placement. After the ordinary interval test
and removal of isomorphic copies, run
[critical_alignment.cpp](critical_alignment.cpp).

Continue using boxes of squared cosines c on D as in
[049zzd](049zzd-uncovered-fifteen.md). For each perpendicular
pair i,j of D outside triangles introduce a formal position
t for its terminal. Different such positions may coincide in
a placement. Set \(c(t,t)=1\) and for every previous position
u use
\[
 c(t,u)=1-c(i,u)-c(j,u).
\]
Intersect with \([0,1]\). This covers all comparisons
including those between two formal positions.

To find four positions as in §1 first test the following
necessary values of \(36c\) between positions from distinct
menus. They follow by direct dot products.

| D positions | Values |
|---|---|
| Two members | 1, 4, 16, 25 |
| Member and terminal | 8, 32 |
| Two terminals | 4 |

Enumerate four mutually compatible positions
in decreasing index order. Assign them to the four bodies
in fixed order, possible because signed coordinate
permutations induce all permutations of the bodies. Try
the three menu choices for each singleton. Check that the
D subsets are disjoint and every pair's interval contains
the exact squared cosine of its assigned positions.

Every D member uncovered in D and still unused needs a
further crossing. For the first such member try all
possible singletons and incident pairs with their possible
images, using all twelve C members or all thirteen Y members
respectively. Keep the same disjointness and angle tests.
Two distinct singletons cannot map to the same C member.
If two distinct images have a common perpendicular in Y,
their source positions cannot have one among members of D.
Otherwise the two families would meet in that common normal.
For a formal position use just the two defining neighbours
in this last test.

The checker retains a box on reaching 5,000 recursive
assignment calls in a test. It contracts by the same
triples, pairs and three-edge identities as the first
interval pass. It can split a coordinate, contract the
two halves and intersect the current box with the
coordinatewise hull of the survivors. It tests the
assignments before and after this refinement, then
recurses on smaller boxes. Depth and work limits always
retain unresolved graphs.

## 3. Last graphs

| Stage | Count |
|---|---:|
| Inputs R | 226,812 |
| Groupings before pairing | 3,022,760,469 |
| Completed graphs | 1,655,825,065 |
| Need exact colouring test | 45,968,896 |
| No proper three-colouring | 10,546,605 |
| Critical | 3,408,250 |
| Survive depth 12 | 4,589 |
| Survive depth 40 | 4,589 |
| Distinct survivors | 2,402 |
| Angular boxes | 4,649 |
| Graphs left | 6 |

The last graphs are in
[critical_alignment.txt](critical_alignment.txt).
Each row gives the order, then eighteen adjacency masks,
then four or five initial labels as in 049zzi. Use
[critical_alignment.py](critical_alignment.py) with
the same coordinate charts, polynomial reductions and
positive metric as there. For each graph the reduced
ideal either contains 1 or forces a perpendicularity
absent from the graph. The latter is checked by reducing
the dot product modulo a Gröbner basis. This is decisive
because we generated the actual graph on D. All row and
label numbers start at zero.

| Row | Obstruction |
|---:|---|
| 0 | Unit ideal |
| 1 | Edge 1–12 |
| 2 | Edge 1–8 |
| 3 | Edge 0–9 |
| 4 | Edge 0–2 |
| 5 | Edge 0–17 |

This avoids classifying the placements of all eighteen-ray
graphs, which can include flexible examples as in
[049zzl](049zzl-flexible-at-eighteen.md).

## Reproduction

Use geng, C++20 with assertions and Python with SymPy in
this directory.

    c++ -O3 -std=c++20 critical_roots.cpp -o /tmp/roots
    c++ -O3 -std=c++20 critical_alignment.cpp -o /tmp/align
    for r in 9 10 11 12 13
    do
        geng -qfd2 "$r"
    done | /tmp/roots 18 | python3 -B critical_seventeen.py --distinct \
         | /tmp/align | python3 -B critical_alignment.py

The final Python stage checks its input against the archived
representatives in both directions. To repeat only the
algebra run

    python3 -B critical_alignment.py < critical_alignment.txt
