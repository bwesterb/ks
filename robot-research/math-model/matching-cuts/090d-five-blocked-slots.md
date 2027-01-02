# Five forbidden slots leave a repair through eight bases

Take distinct real rays in dimension three with all geometric
bases. Start with **any** independent selection S. Mark the rays
of unhit bases perpendicular to a choice in S. Count a mark
once per unhit basis containing that ray, regardless of the
number of blockers.

**Theorem, computer-assisted.** If at most eight bases remain
and there are at most five marked slots, S can be extended
to meet all but at most one basis.

More generally the marks may be prescribed arbitrarily on the
union of at most eight bases provided **all geometric bases on
that union are included**. We can meet all but at most one basis
by an independent selection avoiding all marked rays. This proves
the application to S because every basis contained in the union
of the unhit ones is unhit.

The conclusion for seven bases follows instead from the sharp
[weighted theorem](../three-colours/073d-six-among-sixteen.md).
The accounting at the end of that note now holds through eight,
including **Σ k(x) ≥ 6+2b** for a matching with b other edges
between matched vertices if no extension misses just one or
fewer bases.

## 1. Reduction to nineteen occurrences

Pad to eight bases with generic disjoint triples if needed.
They can be chosen to avoid all unintended perpendicularities.
If one basis is fully marked, leave it out. At most two marks
remain. Choose a common perpendicular to them and prescribe it
at one. By [027c](../zero-arcs/027c-nine-required.md) an
independent selection meeting every remaining basis with this
prescription exists. The same argument works with at most
three marks in total, by omitting a basis with a mark if one
is needed.

List the available rays at each basis, meaning its unmarked
members. The weight of an available ray is the number of lists
in which it occurs. There are at least 19 occurrences. We seek
independent weight at least seven. This is equivalent to hitting
at least seven bases since no two choices meet a common basis.

**Small support.** With at most thirteen distinct available rays,
a proper three-colouring suffices by taking a heaviest class.
By [049zzd](../fields/049zzd-uncovered-fifteen.md), the only
exception to proper three-colouring is the thirteen Yu–Oh rays Y.
All four bases in Y occur, so each axis has weight at least two.
Every face and body diagonal has weight at least one. These
minimum weights sum to sixteen.

* Any extra weight at an axis or a body gives seven by taking
  all four bodies and an axis.
* Otherwise at least three extra units are on faces. A face of
  weight three or more works with an axis in its plane and the
  two bodies nonorthogonal to it.
* In the remaining case two faces of weight at least two are in
  different planes. Take both, the axis common to their planes
  and the one body nonorthogonal to both.

Thus we may assume at least fourteen distinct rays. With four
marks there are twenty available occurrences. At least one ray
occurs just once. Mark that ray too and repeat the empty-list
and small-support tests. We are left with nineteen occurrences,
fourteen to nineteen distinct rays and three possible lists of
sizes in sorted order.

## 2. Overlaps before perpendicularities

Record each available ray by the nonempty set of bases in which
it occurs. Sets of size at least two are called shared. A shared
set Q costs |Q|−1 from a budget of five, since this counts
occurrences beyond the first. Two sets meet in at most one
basis. Intersecting sets force perpendicularity. No four-cycle
is possible, and every triangle of available rays must have a
common basis in the list. This last assertion uses the hypothesis
on all geometric bases.

Add shared sets successively. Do not exceed any list size. Reject
an intersection of size two or more, a forced four-cycle or a
triangle without a common basis. Identify equivalent partial
collections under permutations preserving the list sizes.
At every stage, including the start, fill the remaining slots by
distinct rays with singleton sets. These are all the cases, since
one can add the actual shared sets in any order. The columns count
the excess of occurrences over distinct rays.

| Sizes | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| 11233333 | 1 | 5 | 23 | 86 | 306 | 899 |
| 12223333 | 1 | 5 | 28 | 127 | 505 | 1,663 |
| 22222333 | 1 | 3 | 15 | 55 | 200 | 613 |

## 3. Testing all 4,536 cases

Use a Boolean variable for perpendicularity between every two
rays with disjoint supports. Forbid all triangles without a
common listed basis and all four-cycles. For any collection of
rays with disjoint supports meeting at least seven bases, require
some pair to be perpendicular. Inclusion-minimal collections
suffice. Their supports have union of size seven, or size eight
with no singleton. This specifies the search independently of
any geometry pruning.

Order the variables by the pair of ray indices. Keep a
lexicographic minimum under swaps of rays with equal supports
and exchanges of two equal-size lists consisting entirely of
private rays. Each permutation used here is an involution. Check
the lesser index of each moved variable pair, requiring the
original bit to be at most its image while all previous pairs
are equal.

Check each Boolean solution by the
[determinant signs](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md)
and [squared-cosine intervals](../squared_intervals.hpp) at
depths 6 and 24. A refutation uses only positive contacts.
Try removing them in order, discarding a contact if the
remaining graph is still refuted by the signs or a shorter
interval run. Forbid the resulting conjunction. This is valid
even though the graph with contacts removed need no longer
block all choices. Every instance ends in unsatisfiability.

**Replay.** From this directory use Python 3 and a C++20
compiler. Set P to a CaDiCaL installation prefix with
include/cadical.hpp and lib/libcadical.a. The code is in
[vacancies.py](vacancies.py) and [vacancies.cpp](vacancies.cpp).

    set -eo pipefail
    work=$(mktemp -d "$HOME/tmp/vacancies.XXXXXX")
    c++ -O3 -std=c++20 -I.. -I"$P/include" vacancies.cpp "$P/lib/libcadical.a" -o "$work/check"
    python3 -B vacancies.py | "$work/check" > "$work/log"
    python3 -B vacancies.py "$work/log"

The last command checks the instance counts and status 20 on
every line. The final two columns on each summary row count
geometry cuts by signs and then by intervals. They depend on
solver order.

## 4. Sharpness with a choice left at every basis

Six marks can prevent a repair even when no list is empty.
Start with three singleton lists, at x,y,z respectively, and
two full bases C,D, using the following representatives.

    x = (1,1,1),      y = (1,1,−1),      z = (1,−1,0),
    C = {(1,0,0), (0,1,1), (0,1,−1)},
    D = {(0,1,0), (1,0,1), (1,0,−1)}.

Complete each singleton to a generic basis and mark both
added axes. Taking z rules out x,y. Without z, meeting four
bases would require x,y and one member of both C,D. Only
the first members remain, and they clash. This uses the
same product equality as [090c](090c-few-vacancies.md).

There are no unintended triples. On the displayed rays this
follows by dot products. The completions can avoid all
additional contacts, since at each step only finitely many
angles are excluded. To realise the marks by S, take one
generic perpendicular to each marked ray, again avoiding all
other contacts. This is sharp for a fixed selection, without
an uncolourability claim about the example.
