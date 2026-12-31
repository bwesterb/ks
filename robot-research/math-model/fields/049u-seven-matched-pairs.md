# Seven pairs on the thirteen planes

Take the thirteen Yu–Oh poles Y and the pairs of
[049r](049r-six-independent-pairs.md). Let A be a subset of Y
omitting at least one body diagonal. Consider at most seven
disjoint pairs at poles of A, with distinct endpoints outside Y.
Suppose the orthogonality graph of the endpoints is triangle-free.

**Theorem, computer-assisted.** There is an independent choice
of one endpoint per pair unless A contains one of an explicit
list of 103 subsets of Y. In particular at most **five** distinct
poles suffice to guarantee an independent choice.

The list uses all signed coordinate images. Its three five-element
subsets each use all four bodies, so are inapplicable here.
There are 28 subsets of size six and 72 of size seven.
Only containment of an entry is asserted necessary for failure.

## 1. Reduction

Six or fewer pairs work by 049r. Thus if seven fail, the
failure is minimal in the number of pairs. Again the graph H
of endpoints is connected with minimum degree two, has no
independent set of size seven, and has an independent set of
size six on deleting the endpoints of any matched edge.
There are no squares and by hypothesis no triangles.

Use the generator of [047](../interior/047-twelve-interior-rays.md)
at order fourteen, now forbidding a triangle when inserting a
vertex as well as a square. The completeness proof by deletion
of a minimum-degree vertex is unchanged. At an intermediate
order n discard a graph if any already existing vertex has
degree below \(2-(14-n)\). Even making that vertex adjacent
to every future insertion could not bring it up to degree two.

On the generated graphs use exactly the matching, pole and
quadratic tests of 049r §§2–3. One first pole per symmetry
class suffices. For every solution record the set of its
distinct assigned poles. Finally take all signed coordinate
images of these sets. Thus the symmetry reduction at the first
pole loses no necessary entry.

## 2. Verification

With a writable directory `$work`, run in this directory

```sh
python3 -B yu_seven.py > "$work/seven"
```

The [driver](yu_seven.py) builds the two C++ programs, both
with signed-overflow checks. Its `--generator` and `--source`
options print the adapted programs. They reuse
[047](../interior/generate.cpp) and [049r](yu_pairs.cpp).
The output uses the same lexicographic pole order as
[049t](yu_quadrants.py).

| Stage | Count |
|:---|---:|
| Generated order-fourteen graphs without isolates | 99,855 |
| H after the graph tests | 14,551 |
| Perfect matchings after deletion tests | 4,515 |
| Pole assignments after the elementary filters | 130,308,508 |
| After discriminant and conic | 14,466 |
| Among those, rank one | 838 |
| After exact geometric tests | 558 |
| Distinct sets after restoring signed coordinate images | 103 |

There are no rank-zero cases. The run takes about half a CPU
minute. The distinction between 558 and 103 reflects repetitions
of the same pole sets across different orientations and graphs,
as well as the restoration of symmetries.
