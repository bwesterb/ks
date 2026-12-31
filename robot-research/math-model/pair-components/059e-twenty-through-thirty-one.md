# A set meeting all bases leaves at least twenty or generates everything

**Theorem, computer-assisted.** Let X be a ray-critical uncolourable
system on at most 31 distinct real rays in dimension three. Keep all
geometric bases and perpendicular pairs. Start with any set meeting
every basis. Repeatedly include any ray of X perpendicular to two
already present. If some rays remain outside, there are **at least
twenty**, forming one connected component.

Thus at order 31 **any twelve rays meeting every basis generate X**.
The same is true of eleven at order 30 and ten at order 29.
In particular, when a known part meets all bases and is fixed
in a motion, any genuine change needs at least twenty moving rays.

## The last case

By [059d](059d-eighteen-through-thirty-one.md) the outside part,
if nonempty, is connected, with at least nine pairs. As in
[059c §1](059c-nine-pairs.md), each outside ray is in a unique basis
with one other outside ray and a recovered normal. It remains to
exclude nine outside pairs with **thirteen** recovered rays.
Each recovered ray can be selected in some colouring of the recovered
part by [051e](../connectivity/051e-integer-forced-zero.md).

Use the outside graphs, matchings and partitions of 059c §§1–2.
There are 4,844,120 graphs, 122,847,522 matchings and 569,943,328
partitions including repetitions. The vertices of L are the distinct
normals. An edge of L requires nonperpendicular normals that cannot
be selected together. This occurs when two classes of pairs have
a contact and selecting their two normals would suffice to solve
the outside.

On the inside generate the 1,658 graphs covered by bases through
thirteen rays as in 059c §3. Keep the 1,657 with at least two bases
and the individual selection property. As before, append descriptions
of the new vertices needed by edges of L. A description specifies
the neighbours in the covered part. This gives **7,060** supports
passing the tests of 059c §3.

For each support construct the graph of nonadjacent pairs with
disjoint records of compatible colourings of the covered part.
Each edge of L must map to an edge of this graph. Its number of
edges is at most seven. For five to seven edges, use the following
additional filter before placing the normals.

* List all edge subsets of size at least five using every appended
  vertex. Record the histogram of positive degrees of each subset.
* If L has five or more edges its histogram must be on the list.
  Indeed the support need only include the new vertices used by
  edges of L. New vertices for isolated normals are assigned later.

The program encodes a histogram with four bits per degree. There
are at most thirteen vertices so the counts fit. The numbers of
partitions kept for each number of edges are

| Edges | Partitions |
|---:|---:|
| 0 | 4,465 |
| 1 | 45,273 |
| 2 | 333,796 |
| 3 | 1,700,050 |
| 4 | 6,684,936 |
| 5 | 18,762,197 |
| 6 | 20,590,496 |
| 7 | 4,098,072 |

## Joining the graphs

Apply 059c §§4–5 with room for thirteen vertices inside. Check
the colourings of the covered part, all remaining adjacencies,
minimum degree and the two-term sign equations. Use the
[squared-cosine interval test](../squared_intervals.hpp) at
depth one on the sign survivors. The 222,148,449 placements
give these counts with multiplicity.

| Order | Candidates | Sign refutations | Interval refutations |
|---:|---:|---:|---:|
| 27–30 | 844,352 | 844,304 | 48 |
| 31 | 19,754,892 | 19,754,251 | 641 |
| Total | 20,599,244 | 20,598,555 | 689 |

The counts through thirty agree with the separate smaller join
in 059c. No placement remains. This proof is independent of the
classification of eighteen active rays.

## Reproduction

Run in this directory with a C++20 compiler and Python assertions.

    python3 -B nine.py --through31

[The driver](nine.py) generates the two families and compiles
[eight.cpp](eight.cpp) with KS_NINE and KS_ORDER31. It checks all
stage totals. As in 059c the outside graph6 file can be reused
with `--graphs`. The join took about 195 CPU minutes across
batches of 80,000 graphs on the test machine.
