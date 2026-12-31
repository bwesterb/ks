# The sharp contact count for nine listed bases

Use any nine distinct orthonormal bases of real rays in
dimension three. Allow shared rays and all additional
unlisted triples. Keep the two counts of
[056bp29](056bp29-two-extreme-eights.md).

* J counts pairs of disjoint bases in contact.
* E counts distinct perpendicular ray pairs witnessed
  across disjoint bases.

**Theorem, computer-assisted.** The exact maxima are

    E ≤ 31,        J ≤ 32.

Both are attained. The bound on E improves the bound 32
from 056bp29. For comparison, when all geometric bases
are listed [056bp21](056bp21-thirty-contacts.md) gives
the smaller sharp bound of 30.

A consequence is that even for arbitrary lists the number
of **distinct** retained active contacts in the prescribed
pole problem is at most 31. This is a count of ray pairs.
It does not bound the number of copies of a constraint
in a formulation using separate occurrences.

## 1. Four replacements

Suppose E = 32. By 056bp29 this is the only case to exclude.
There are four missing pairs forming a matching, and no
contact has two witnesses. Choose a transversal consisting
of the ninth basis and one endpoint of each missing pair.
All five bases are disjoint and in contact in every pair.

There are sixteen such transversals. Take as our source
one whose **canonical unsigned slot code is lexicographically
greatest**. The code at a transversal is the least string
over orders of its bases, scanning rows in order and numbering
slots by first use as in
[056bp23](056bp23-seven-with-all-contacts.md). Order the
source to attain this code. Each basis omitted from the
source is a replacement for its partner in the source.
Any subset of the four replacements gives another transversal,
so its canonical code cannot be greater.

The proof enumerates replacements by exactly the tests of
056bp29 §2 on a smaller source. For each fixed signed
source form a graph.

* A vertex is a replacement at a position x with **all five**
  incoming sign matrices chosen. The transition from x
  is exceptional. It describes a common ray or a disjoint
  pair without contact. All four other transitions have
  a single zero.
* An edge joins replacements at different positions. Its
  label is a possible transition sign matrix between them,
  having a single zero. Keep parallel edges with different
  labels.

The four replacements must form a clique with a consistent
choice of signs. An edge always goes from the smaller
replaced position to the larger one for storage.

## 2. Source, vertices and edges

Use [complete_seven.cpp](complete_seven.cpp) with argument
5. It gives 238 unsigned codes and 539 signed sources. As
in 056bp29 orient each added basis by making the first
nonzero in each column positive in its matrix from its
first contacting old basis. All other matrices are now in
this same orientation.

Take the complete unsigned sources in all 120 orders.
Index each by its first four bases and the contact slots
to and from the last. Labels are assigned by first use,
just as in 056bp29. There are 161 first-four keys and
24,090 key-value pairs. Each key-value pair determines
the canonical code since it specifies the full five-base
pattern. Use the table to look up all possible extensions
of a four-base face, and also to recognize admissible
transversals after several replacements.

Try each position x and its extensions with canonical code
at most that of the source. When a row of the face uses
only one old slot, a new label in that row has two possible
old slot numbers. Use all such choices. Apply the sign
triangle, square and sharing tests of 056bp29 §2. Apply
its logarithm tests on the source and the source with
one addition.

For each pair of vertices try all contact slots and signs
between them, checking sign triangles with each old basis.
Apply the unsigned transversal test replacing both partners.
In both the one- and two-replacement calculations, if x
and its partner share a ray, neither may use that ray for
a contact with a third basis. Such a contact would have
two witnesses. They cannot hit the same slot of any third
basis either. Unless both hits use the shared ray, the
two contacting slots would have two common perpendiculars.

## 3. Cliques and exclusions

Try all ordered cliques of size four by increasing replaced
position. With positions numbered 0 to 4, the position of
member k is at most k+1, counting k from zero. At each new
vertex try all edge labels from the earlier vertices. Require
the sign triangle tests between new vertices too. Check the
canonical code at the remaining five transversals, replacing
three or four positions.

Finally require the logarithm tests of
[replacement_logs.hpp](replacement_logs.hpp) on the source
with any two or three additions. These are precisely the
tests of 056bp29 §2. Check triples of additions in order
012,013,023,123, checking the constituent pairs just before
each triple and caching the pair results.

| Stage | Count |
|---|---:|
| Signed source passing logarithm tests | 519 |
| Vertices over all sources | 84,312 |
| Labelled edges | 2,049,686 |
| Signed quartets after sign triangles | 1,233,630 |
| After remaining transversal codes | 871,180 |
| Passing pair and triple tests through 012 | 546 |
| Passing all tests | **0** |

For reproduction here are the counts passing initial
elimination, complement closure and strict comparisons
in the logarithm tests. These count calls, including any
retests at size eight.

| Bases | Initial | Closure | Comparisons |
|---:|---:|---:|---:|
| 5 | 535 | 535 | 519 |
| 6 | 90188 | 89134 | 84312 |
| 7 | 155916 | 115657 | 79763 |
| 8 | 44758 | 1739 | 549 |

This excludes E = 32.

## 4. Examples

Use pattern B of 056bp29, given by
`eight_extreme.geometry(1)`. In its diagonal metric (2,2,1)
a ninth basis with no old slots is

    (0,1,−1),       (1,−1,−2),       (3,1,2).

Number the old rays from 0 to 23 in that file's order.
The new slots are perpendicular respectively to the old
rays {3}, {1,7,9}, {21}. This gives E = J = 26+5.

Instead use

    (1,−1,−2),      (1,0,1),         (1,3,−2).

Its middle slot is old ray 7. Counting only contacts to
disjoint bases, the slots now see {1,9}, {4,13,16}, {18}
respectively, giving J = 26+6.

## 5. Reproduction

Run in this directory with assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 -march=native complete_seven.cpp -o /tmp/ks-complete-five
    g++ -std=c++17 -O3 -march=native nine_replacements.cpp -o /tmp/ks-nine
    /tmp/ks-complete-five 5 | /tmp/ks-nine

The calculation took about one CPU minute.
[The driver](nine_replacements.cpp) and the earlier
[eight-base driver](eight_replacements.cpp) share the
[replacement generation](replacement_sources.hpp).
The output of the earlier calculation is unchanged.

As a cross-check, choose the lexicographically **least**
transversal code instead. Reverse the comparison with
`current` in both `Engine::extend` and `Nine::permitted`.
This second run kept 1,947,300 edges and 1,041,439 signed
quartets, 800,495 after all code tests and 200 through
triple 012. Again none survived.
