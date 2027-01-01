# Exact pair counts from nineteen to twenty-three real rays

**Theorem, computer-assisted.** The maximum M(n) of the number
of perpendicular pairs on n distinct real rays in three dimensions is

    M(n) = 3n−18     for 18 ≤ n ≤ 23.

The six maxima are 36, 39, 42, 45, 48, 51. The value for 18
and the integer examples attaining the other five are in
[104f](104f-perpendicular-pairs-through-eighteen.md).
No assumption on bases, colours or minimum degree is needed.
The line continues to give a lower bound through 26.

In particular, on 19 through 23 rays the equality cases are
built by adding a ray with **three** neighbours to an equality
case at the preceding order, or else have minimum degree at
least four. To test a three-neighbour extension of an actual
placement, two neighbours prescribe the ray and the third
must lie in their span.

## 1. Reduction

Use induction starting at 18. Suppose there are at least
m = 3n−17 pairs. Keep exactly m of them. The minimum degree
is at least four, since deleting a vertex of degree three or
less would contradict the preceding upper bound. This holds
even though some pairs may have been discarded.

As in 104f take a vertex of maximum degree d, call its neighbours
labels, and let H consist of the remaining r = n−1−d vertices.
By the degree sum and the absence of four-cycles,

    ceil(2m/n) ≤ d ≤ floor((n−1)/3).

There are a disjoint pairs among the labels. Each vertex of
H meets at most one label. If b of them meet one, the number
e of edges in H must satisfy

    e = m−d−a−b,          3d−2a ≤ b ≤ min(r, d(d−1)−2a),
    4r−b ≤ 2e ≤ dr−b,    e ≤ M(r).

Here 2e+b counts the total degree at vertices of H. In particular
at 22 rays d = 7 is excluded because b ≥ 15 > r. Minimum degree
in H is at least three. These bounds give the following ranges.
The H column counts generated inputs, sometimes using slightly
wider ranges of e to share inputs. The last column counts full
extensions before testing the determinant signs on the full graph.

| n | d | r | Necessary e | H | Extensions |
|---:|---:|---:|---:|---:|---:|
| 19 | 5 | 13 | 20–22 | 476 | 2,909 |
| 19 | 6 | 12 | 19 | 57 | 170 |
| 20 | 5 | 14 | 22–25 | 6,003 | 40,228 |
| 20 | 6 | 13 | 21–22 | 476 | 3,047 |
| 21 | 5 | 15 | 24–28 | 90,736 | 552,928 |
| 21 | 6 | 14 | 23–25 | 6,003 | 64,302 |
| 22 | 5 | 16 | 26–31 | 1,637,997 | 7,604,398 |
| 22 | 6 | 15 | 25–28 | 90,736 | 1,569,077 |
| 23 | 5 | 17 | 29–33 | 30,732,447 | 26,101,301 |
| 23 | 6 | 16 | 27–31 | 1,637,997 | 49,112,782 |
| 23 | 7 | 15 | 27 | 8,280 | 110,902 |

**Every extension fails the sign test.** The test is the linear
system over two elements from 104f §2. It needs only the indicated
pairs. In the largest input bucket r = 17 we first test the signs
on H itself, before attempting any extensions.

## 2. Checking the extension search

Generate H by nauty geng. For each matching size a, assign at most
one label per vertex of H as in 104f §3. The lower and upper
bounds on the number of occurrences of a label are 3 and d−1,
both decreased by one for a matched label. Vertices of degree
three in H must use a label, those of degree d cannot use one.
An assignment which would leave insufficient occurrences for
the outstanding lower bounds is discarded.

A vertex cannot reuse a label of another vertex with which it
shares a neighbour in H. It cannot take the mate of a label
assigned to an adjacent vertex. The program orders vertices by
the number of remaining choices, counting unused labels before
applying symmetry. This order is invariant under permuting and
flipping unused matched pairs and permuting unused single labels.
Thus first occurrences can again be taken in order, within each
of these classes. The code checks degree bounds, absence of
four-cycles and the edge count again at each full extension.

The [driver](through_23.py) checks ranges and lower bounds by
default. For the upper bounds supply nauty geng (tested with
2.9.3) and compile [the extension program](extend_star.cpp)
using C++20 with assertions enabled. It reuses the
[sign test](../large-stars/real_path_signs.hpp). From this directory,

    python3 -B through_23.py
    g++ -std=c++20 -O3 -march=native extend_star.cpp -o "$HOME/tmp/extend_star"
    python3 -B through_23.py --extend "$HOME/tmp/extend_star" --geng geng

Add `--through 21` for the six smallest rows. A full replay
checks both count columns and that no sign solution is found.
There is no need to store the generated graphs.
