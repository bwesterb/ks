# Generation from one missed basis without a bound on the basis count

Consider any ray-critical uncolourable family X of at most thirty
distinct real rays in dimension three. Impose every perpendicular
pair and every geometric basis.

**Theorem, partly computer-assisted.** Let S be any independent
selection meeting all bases except one, F. Adjoin any ray of X
perpendicular to two rays already present, and repeat to closure.
Exactly one of the following holds.

* S generates X.
* The three rays of F each occur only in F and have degree
  three. S generates exactly X−F and the three external
  neighbours of F are forced to one in X−F.

In particular **one shared axis in F or one of degree at least
four suffices for generation**, for every basis count. In the first
case the squared cosines among the members of S generate the field
of all squared cosines in X, by
[107r](107r-the-field-of-any-generating-choice.md).

The new case is T ≥ 16 geometric bases, extending
[107zzf](107zzf-generation-at-fifteen.md). The argument reuses the
repair on the unrecovered component of
[107i](107i-two-generating-classes.md). There is no assumption
that S fits inside a cap.

## 1. Density of the recovered part

Write R for the closure, O for the rest and m for the size of O.
Suppose S fails to generate, outside the stated exception.
By 107i §§2–3, m ≥ 10. The set O is connected, has minimum
internal degree at least two, and has F as its only triangle.
Each of its vertices has exactly one neighbour in R, called its
blocker, belonging to S.

The q other bases meeting O come from disjoint pairs in O
together with their common blockers. They cover every vertex
of O outside F and e of its axes. The remaining k bases lie
in R. Thus

    2q = m−3+e,      0 ≤ e ≤ 3,      k+q = T−1 ≥ 15.

The three axis blockers are distinct, each in a basis in R.
Let J be the union of the k bases of R, n = |J|. Every
member of R outside J belongs to S and is the blocker of a
matched pair outside F. Let p count these members. We have

    n+p ≤ 30−m,           3k ≤ M(n),

using the pair bounds of
[104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md)
and [104g](../projective-incidences/104g-perpendicular-pairs-through-twenty-three.md).
In particular m ≥ 15 gives k ≤ 9. On the other hand at small
m the density forces J into particularly short lists.

## 2. Words on the blockers

Use a bit per distinct blocker, the three axis bits first. A
bit at one forbids its vertices in O. A bit at zero activates
its pairs, requiring a selection on each. A failure means no
independent selection meeting F and every active pair avoids
the forbidden vertices. Only record words with the axis bits
other than 111.

As in 107i §3, the all-zero word must fail. Every colouring
of R omitting some axis blocker must yield a failure word.
If k ≤ 9, every blocker occurs at one in a failure word.
If k = 10, this still holds for every blocker in J. Indeed
apply [091m](../cubic-zero/091m-forced-zero-through-twenty-three.md)
to R ∪ F with k+1 bases on at most 23 rays. At k ≤ 9 the
only possible obstruction requires order 23 and ten bases,
whereas k ≤ 9 and k+q ≥ 15 require m ≥ 12. At k = 10 a
blocker in J has at most ten bases missing it and occurs in
a basis, ruling out that obstruction.

At m ≤ 12 allow *any* missing bits at first. At m = 13,14
we can require every bit to occur. In fact J has at most
seventeen rays and k ≤ 11. Section 3 finds no signed
possibility for k = 11 on seventeen or fewer rays or k = 10
on sixteen or fewer. Thus if k = 10 we have m = 13 and
n = 17, leaving p = 0.

Generate O and its possible blocker identifications by 107i §3.
The last column counts partitions after the indicated bit tests
and real determinant signs on O with its blockers.

| m | Graphs | Unique triangle | Matchings | All zero fails | Partitions |
|---:|---:|---:|---:|---:|---:|
| 10 | 533 | 127 | 346 | 12 | 20 |
| 11 | 3,126 | 641 | 1,928 | 196 | 540 |
| 12 | 22,707 | 3,849 | 13,749 | 1,795 | 6,408 |
| 13 | 199,507 | 27,332 | 113,055 | 27,267 | 664 |
| 14 | 2,090,509 | 226,668 | 1,124,024 | 306,227 | 12,470 |

There are two useful consequences when k = 10. At m = 10
one would need q = 5, where every record consists of the
all-zero word alone, impossible since the three axis bits
must each occur. At m = 11 one would again need q = 5,
and the only record with each axis bit occurring lacks two
other bits. Both must be outside J. Thus at k = 10 it is
enough to generate J through order eighteen in all cases.

## 3. Generating J

Use [covered_labels.cpp](covered_labels.cpp). Form graphs by
inserting triangles, their vertices pairwise at distance at least
four before insertion. Each time some vertex is uncovered we
can next insert a triangle covering the first such vertex. Every
completion covers it, and we can insert that triangle first.
Deduplicate by the graph as in
[028b](../active-audit/classify.cpp). Once k triangles cover the
vertices, add further permissible edges in increasing order,
again requiring distance at least four. Use the
[determinant signs](../large-stars/real_path_signs.hpp) on
the bare graph and after each such edge.

Only at n = 20 make an additional test. Here m = 10 and R = J.
For q = 4 there are six blockers and the failure words are
precisely 0,1,2,3 in binary with the third axis in the fours
position. Thus in any colouring of J, selecting the third axis
blocker implies both other axis blockers, and each of the
three further blockers implies the third axis blocker. For
q = 5 there are four or five blockers and the only failure
word is zero. Any axis blocker implies both others, and each
other blocker implies it.

So in both cases some vertex implies at least two others and
is implied by at least three others. Test by listing colourings
of J. Also at most six vertices have degree two in J and
they are independent. Indeed each needs a neighbour in O
by criticality, so must be a blocker.

The entries below count presentations, retaining repeats
during edge insertion. Orders too small by M are left blank
or counted as zero.

| k | Maximum n generated | Signed counts at increasing n ending at that maximum | After the additional test at n = 20 |
|---:|---:|:---|---:|
| 8 | 16 | 0 through 14, then 240 and 69,520 | |
| 9 | 18 | 0 through 15, then 61, 33,264 and 10,678,295 | |
| 10 | 18 | 0 through 16, then 29 and 17,823 | |
| 11 | 20 | 0 through 17, then 34, 11,589 and 6,994,840 | 1,152 |
| 12 | 20 | 0 through 18, then 16 and 11,067 | 227 |
| 13 | 20 | 0 through 19, then 9 | 7 |
| 14 | 20 | 0 | 0 |

## 4. Comparing the two sides

For each J use 107i §5 to choose S on J, the three axis
blockers, the p extra blockers and their neighbourhoods.
Use |S| ≥ 6 by [064zzh](../island-skeleton/064zzh-six-for-one-miss.md).
Impose the degree and three-loss conditions there. A colouring
of J missing some axis blocker retains every compatible new
blocker in the comparison. When k ≤ 10 impose individual
selection as in §2. Try all sets of blockers consistent with
the degree conditions and require the supplied words to lie
in one record for O.

Before joining directly, test the graph on R ∪ F alone using
[squared-cosine intervals](../squared_intervals.hpp) at depth
twelve. This graph has the three edges of F and one edge per
axis to its prescribed blocker in R. It depends only on the
choice of R and axis blockers among the data being tested.
Cache this result within each choice. At m = 10 and 11 the
interval test removes every match, even though the determinant
signs alone can leave survivors.

| m | k used | Graphs J | After degree and loss tests | Matches | Interval calls | Matches left |
|---:|:---|---:|---:|---:|---:|---:|
| 10 | 11–14 | 13,025 | 47,002,201 | 3,057 | 2,653 | 0 |
| 11 | 10–13 | 29,491 | 33,472,287 | 1,898 | 1,277 | 0 |
| 12 | 9–12 | 10,729,506 | 81,386,015 | 30 | 30 | 0 |
| 13 | 9–10 | 33,354 | 240,292 | 0 | 0 | 0 |
| 14 | 8–9 | 69,821 | 141,046 | 58 | 58 | 48 |

At m = 14 the signs on R ∪ F keep 36 of the 48. Try all
joins as in 107i §5. There are 200, none passing full signs.

## 5. At least fifteen rays left over

Use 107i §6 with k ≤ 9 and k+q ≥ 15, allowing each ray
multiplicity up to k+q+1−10 by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
Here J has at most fifteen rays. There are 63,061 graphs J
and 742,163 choices after degree and loss tests. At m = 15
the 48,344 pair allocations leave 966 tests and 8,581 search
nodes. At m = 16 the 4,101 allocations leave 469 tests and
3,296 nodes. There is no terminal. There are no allocations
for larger m. This finishes the proof.

## 6. Replay

Use Python 3.10 or later with assertions enabled, nauty geng
and a C++20 compiler. The [driver](generate_unrestricted.py)
uses scratch under `~/tmp`, including around one GB for the
largest intermediate file.

    nice -n18 python3 -B generate_unrestricted.py --geng /path/to/geng

Use `--part small` for §§2–4 or `--part large` for §5. The
latter can reuse the `--cores FILE` of 107i.
