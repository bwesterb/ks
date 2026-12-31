# Forbidding 0000 at four independent terminals

Take four pairwise nonorthogonal terminals among distinct real
rays in dimension three. Impose every perpendicular pair and
a list of orthogonal triples. The type is the set of bit strings
on the four terminals extending to a colouring, with exactly
one selected ray in each listed basis. Count extra pairs as
those in no listed basis.

**Theorem, partly computer-assisted.** Forbidding 0000 requires
at least **twelve rays and five listed bases**. At the minimum
the marked graph is unique, with four extra pairs and omitted
strings

    0000   0110   1110

up to reordering the marks. In particular it forces the fourth
bit to one when the second and third are one.

If all eight strings are possible on each triple of terminals,
the minimum increases to **thirteen rays**. This minimum holds
also if 0000 must be the *only* missing string. In this last
case at thirteen rays there are precisely three marked graphs,
with counts

| Listed bases | Extra pairs | Example |
|---:|---:|:---|
| 5 | 5 | B |
| 5 | 6 | C |
| 6 | 3 | F |

All these minima have integer realisations, with the displayed
bases the complete lists of geometric bases. The result extends
the three-terminal calculations of [054](../small-cuts/054-three-terminal-costs.md)
and [056bt](056bt-three-zeros.md).

The distinction matters in a cut. If an independent boundary
of four rays cannot all receive zero on one side, that side
needs at least eight further rays. At equality the two further
omissions are compulsory, even if the other side only needs
to know that 0000 is impossible.

## 1. The ten possibilities through thirteen covered rays

One may first delete all rays in no listed basis. No terminal
is lost when there are at most thirteen covered rays and 0000
is forbidden. Indeed there are at most seven bases on thirteen
rays by the enumeration in §3. If three marks remained, apply
[056bt](056bt-three-zeros.md) on the covered rays. With at most
two use [027c](../zero-arcs/027c-nine-required.md) to select
their common perpendicular, adjoining such a ray when needed.
Discard an adjoined perpendicular and give all uncovered rays
zero. Either way 0000 would be possible.

There are at least five listed bases in every case. Deleting
the terminals leaves at least two eligible rays in each basis,
so the four-basis lemma of
[027e](../zero-arcs/027e-propagating-margins.md) applies.

Here is the classification on the union of the listed bases
when it has at most thirteen rays. The bounds above concern
this union alone and still hold with uncovered rays present.

| Graph | Rays | Bases | Extras | Omitted strings besides 0000 |
|:---|---:|---:|---:|:---|
| A | 12 | 5 | 4 | 0110, 1110 |
| B | 13 | 5 | 5 | none |
| B′ | 13 | 5 | 6 | 1010 |
| C | 13 | 5 | 6 | none |
| D | 13 | 6 | 3 | 1010, 1110 |
| E | 13 | 6 | 3 | 0110, 1110 |
| E′ | 13 | 6 | 4 | 0110, 1101, 1110 |
| F | 13 | 6 | 3 | none |
| F′ | 13 | 6 | 4 | 0101, 1100, 1101 |
| G | 13 | 6 | 3 | 0011, 0111, 1001, 1100, 1110 |

All strings use the mark order in the coordinate lists of
[four_zero.py](four_zero.py). Primes indicate one additional
extra pair. Distinct rows are nonisomorphic even if the four
marks can be permuted. Only B, B′, C and F give full projections
on triples. In B′ the two omissions are at Hamming distance two.

Every geometric basis on the covered rays must be listed.
There is no freedom to delete a basis while keeping all the
rays covered and 0000 excluded.

## 2. Two small integer constructions

In A use

    0 = (1,1,1)     1 = (−1,2,−1)     2 = (−1,0,1)
    3 = (1,0,0)     4 = (0,2,−1)      5 = (0,−1,−2)
    6 = (0,1,0)     7 = (2,0,−1)      8 = (1,0,2)
    9 = (0,1,−1)   10 = (2,−1,−1)    11 = (0,0,1)

with marks 0,4,7,11. The bases are the first three rows
and (0,9,10), (3,6,11). The extras are 1–5, 2–6, 3–9, 8–10.
When the marks vanish, selecting 3 forces 8 and 10 together,
while selecting 6 forces 1 and 5 together. These exhaust
the choices in (3,6,11). Also setting 4 and 7 to one
immediately forces 11 to one.

For B use

    0 = (0,0,1)     1 = (−2,1,0)       2 = (−1,−2,0)
    3 = (1,0,1)     4 = (0,1,0)        5 = (−1,0,1)
    6 = (1,−1,−2)   7 = (1,1,0)        8 = (1,−1,1)
    9 = (−1,−4,0)  10 = (4,−1,0)      11 = (−2,1,2)
   12 = (−1,−4,1)

with marks 1,3,6,9. The bases are the first three rows
and (0,9,10), (3,11,12). The extras are 0–4, 0–7, 2–11,
5–8, 10–12. When the marks vanish, selecting 0 forces 5
and 8 together. Setting 0 to zero instead forces 2 and 10,
which forbid both remaining choices in the last basis.

## 3. Checking completeness

First add all geometric bases on the covered rays. Every
failure persists. Use the incidence enumeration of
[056bt §3](056bt-three-zeros.md). A new basis may contain
old vertices only at pairwise distance at least four in the
current union of basis edges. Keep one representative under
basis permutations for each multiset of nontrivial incidence
masks, the rays occurring at least twice. The singletons
are then recoverable by completing each triple.

For each incidence list mark every independent set of four
rays in the basis graph. Try to destroy all independent
transversals of the bases avoiding the marks. For each
transversal the list of possible additional contacts inside
it has to be hit. Pick a shortest outstanding list and
branch on the first additional contact present, removing
earlier options in sibling branches. Disallow squares and
new triangles. At coverage, insert any further contacts
that obey these two tests and keep the marks independent.
This last step is needed to classify *types* even if an
added contact has no role in excluding 0000.

| Geometric bases | Incidence lists | Markings | Coverage leaves | Cumulative marked graphs |
|---:|---:|---:|---:|---:|
| 5 | 18 | 1250 | 992 | 4 |
| 6 | 23 | 2816 | 80 | 12 |
| 7 | 2 | 154 | 0 | 12 |
| 8 | 0 | 0 | 0 | 12 |

For isomorphism start with terminal and nonterminal as two
colours. Repeatedly split colours according to multisets of
neighbour colours, keeping the old colour in the sort key.
Take the least marked adjacency list over all permutations
inside the resulting cells. The 12 representatives consist
of the ten coordinate graphs and the two impossible cases
in §4. On every six-basis graph, delete each basis in turn.
Whenever all rays remain covered, 0000 becomes possible.
This checks the claim about arbitrary lists.

## 4. Two impossible graphs

Both use the bases

    (0,1,2)   (3,4,5)    (6,7,8)
    (0,9,10)  (1,3,11)   (4,6,12).

Take 0,1,2 as the coordinate axes. With a,b nonzero, we
may write

    3 = (1,0,a)      4 = (a,b,−1)      11 = (a,0,−1).

Indeed 3 avoids the other two coordinate axes, and 4 cannot
be ray 1 or 11. Both graphs require 4 ⊥ 9, so
10 = (0,b,−1). Put S = a²+b².

In the first graph the remaining extras are 2–12, 1–7 and
8–10. Successive cross products give

    12 = (−b,a,0)    6 = (a,b,S)       7 = (S,0,−a)
     8 = (−ab,S²+a²,−bS).

Then 8·10 = b(S²+a²+S) cannot vanish.

In the second graph the remaining extras are 2–6, 8–10
and 7–11. This time

     6 = (−b,a,0)    8 = (−a,−b,−b²)   7 = (−ab²,−b³,S).

Now 7·11 = −a²b²−S cannot vanish.

## 5. All five-base costs

For five listed bases the least number of extra pairs also
depends on coverage. All the following bounds are sharp.

| Covered rays | Restriction | Minimum extras | Example |
|---:|:---|---:|:---|
| 12 | any | 4 | A |
| 13 | any | 5 | B |
| 14 | repeated terminal | 6 | H |
| 14 | repeated nonterminal | 7 | I |
| 15 | any | 8 | J |

In each case except the first the indicated example misses
only 0000. Assume all four terminals are covered for the
remaining checks. With one uncovered, use the three-terminal
table of [056bt](056bt-three-zeros.md) directly on the covered
rays. Its lower bounds are stronger. With at most two covered
marks, 027c applies as in §1.

For the last three rows run the same contact search up to
one below the given bound, allowing triangles. With one
repeated terminal the other three marks must lie in the
three remaining bases. With a repeated nonterminal its two
bases contain either one or two of the marks. These choices
give all placements up to symmetry. The disjoint case has
only one placement.

Run `python3 -B four_zero.py` here with assertions enabled.
The checker uses [three_zero.py](three_zero.py) and the
Python standard library. The coordinate lists are integral
except for F′, which uses pairs representing a + b√5.
