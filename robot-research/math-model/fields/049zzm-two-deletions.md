# One or two deletions in the recorded graphs

For an orthogonality graph write d for the minimum number of
vertex deletions needed for a proper three-colouring. An
obstruction is a vertex set whose induced graph has no such
colouring. Write w for the minimum *weight* of the deleted set,
giving each vertex the number of geometric bases through it
in the original graph. On any KS-uncolourable graph \(w\ge3\).
Indeed each surviving colour class misses at least one basis
and the sum of the three miss counts is the deleted weight.

**Result on the collection.** Every one of the 21,153 graphs of
[069e](../valuations/069e-finiteness-on-the-controls.md) admits
a proper three-colouring after at most two deletions. The first
order at which d is two is **37**, attained just once there.
Among all 1,937 graphs needing two deletions, only **three**
have two disjoint obstructions. These first appear at **42**.
There are 176 graphs with \(w=4\), starting at 40, and all
others have \(w=3\). On 5,960 graphs no deletion set
attains both minima simultaneously.

This answers [076, question 6](../handoff/076-forty-pointed-problems.md)
on the recorded data. These are exact graph tests on a selected
sample, without a claim about all real systems of these orders.
We also give exact integer coordinates for five particular
graphs, including **ray-critical KS families on 37 and 42 rays**
showing the two distinct ways to need two deletions.

## 1. Counts

The last two columns count graphs satisfying those conditions,
without regard to d.

| Rays | d = 1 | d = 2 | w = 4 | Disjoint obstructions |
|---:|---:|---:|---:|---:|
| 31 | 1 | 0 | 0 | 0 |
| 33 | 7 | 0 | 0 | 0 |
| 34 | 9 | 0 | 0 | 0 |
| 35 | 43 | 0 | 0 | 0 |
| 36 | 120 | 0 | 0 | 0 |
| 37 | 372 | 1 | 0 | 0 |
| 38 | 682 | 4 | 0 | 0 |
| 39 | 1,152 | 15 | 0 | 0 |
| 40 | 1,612 | 30 | 5 | 0 |
| 41 | 2,075 | 60 | 4 | 0 |
| 42 | 2,236 | 138 | 11 | 1 |
| 43 | 2,548 | 239 | 23 | 0 |
| 44 | 2,696 | 314 | 29 | 2 |
| 45 | 2,792 | 492 | 47 | 0 |
| 46 | 2,871 | 644 | 57 | 0 |
| Total | 19,216 | 1,937 | 176 | 3 |

Through order 36 the counts by number T of bases are all
in the d = 1, w = 3 column. The table entries count graphs.

| Rays | T = 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 31 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| 33 | 1 | 1 | 4 | 0 | 1 | 0 | 0 |
| 34 | 0 | 2 | 3 | 4 | 0 | 0 | 0 |
| 35 | 0 | 2 | 9 | 26 | 5 | 1 | 0 |
| 36 | 0 | 1 | 11 | 54 | 46 | 6 | 2 |

## 2. A packing test

For \(d=2\), form a graph H on the same vertices, joining
x and y when deleting that pair permits a proper
three-colouring. **Every obstruction is a vertex cover of H.**
Thus two disjoint obstructions force H to be bipartite. Every
nontrivial connected component then prescribes which vertices
belong to which obstruction, up to exchanging its two sides.

The test leaves 169 of the 1,937 graphs. Start the two sets
A and B with the sides of a largest nontrivial component of H.
The other vertices are free. We seek a partition into two
obstructions. Such a partition exists whenever disjoint
obstructions exist, by monotonicity.

* If the complement of A or of B admits three colours, stop
  this branch. Otherwise we succeed as soon as either fixed
  side is an obstruction.
* If A is still three-colourable, greedily add free vertices
  while preserving that condition. Any obstruction completing
  A must use at least one excluded free vertex. Make a branch
  per excluded vertex, assigning it to A and putting all
  earlier excluded vertices into B.
* Use the smallest such list from either side in either of
  two vertex orders. This affects speed only.

This takes 464 recursive calls over the 169 graphs.

## 3. Integer realizations

[critical_witnesses.txt](critical_witnesses.txt) gives the
one-based line number in
[real46.g6.xz](../valuations/real46.g6.xz), then one integer
triple per vertex in original order. Vertex labels start at
zero. These coordinates were found by trying bases as axes,
dividing each ray by its largest coordinate in absolute value
and looking for small rational ratios. The checks use just
the listed integers.

| Line | Rays | Bases | d | w | Two disjoint critical obstructions exhibited |
|---:|---:|---:|---:|---:|---|
| 798 | 37 | 20 | 2 | 3 | Impossible |
| 3365 | 42 | 22 | 2 | 3 | 16 and 16 |
| 12061 | 40 | 23 | 1 | 4 | Impossible |
| 14734 | 44 | 23 | 2 | 3 | 20 and 22 |
| 19899 | 44 | 23 | 2 | 3 | 17 and 19 |

All five are KS-uncolourable and become KS-colourable after
any one ray is removed. Criticality in the last column refers
to proper three-colouring within each indicated subset.

On line 798 the graph H of §2 has a triangle on **0, 1, 12**.
Every obstruction contains at least two of these three labels,
so they are pairwise intersecting. There is no common vertex
of all the obstructions, since no single deletion suffices.
This gives a concrete limitation of the pairwise intersection
result in [049zzk](049zzk-disjoint-obstructions.md).

## 4. Reproduction

Run in this directory with assertions enabled.

    c++ -O3 -std=c++20 critical_holes.cpp -o /tmp/holes
    xzcat ../valuations/real46.g6.xz | /tmp/holes > /tmp/holes.txt
    python3 -B critical_witnesses.py

[critical_holes.cpp](critical_holes.cpp) tests proper
three-colourability by branching on an uncoloured vertex
with the fewest available colours. It allows a deletion as a
fourth option within the cardinality and weight budgets.
Colour labels open in order of first use. All weights are
positive on these graphs.

The checker outputs line number, n, T, d, w and an indicator
that the two minima can be attained together. At \(d=2\) it
continues with the edge and nontrivial component counts of H,
the bipartiteness indicator and the number of isolates. For
bipartite H it adds the partition success bit, recursive calls
and a mask of one side in original labels in case of success.

[critical_witnesses.py](critical_witnesses.py) checks each
coordinate list for distinct rays and exact agreement with
the recorded graph. It verifies KS criticality by branching
on a missed basis and checks the pair triangle or the
displayed disjoint obstruction sizes by a separate proper
three-colouring search.
