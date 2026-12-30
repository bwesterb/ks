# The 486 flat patterns on 29 rays with 11 to 13 bases

Each line gives an unordered family of unordered triples on 0 through
28. Cite by file and **one-based** line number. For example, line 7 of
[flat11.txt](flat11.txt) consists of four disjoint bow-ties and three
loose bases. The order follows the earlier search lists
`short/AVOID/s29_T.txt` under the local results archive, retaining only
families where no ray is used three times. The check is independent
of that archive. These are incidence patterns. Further orthogonalities
and realisability are separate questions.

| Bases | Shared rays | Patterns | Of which at least three loose bases |
|---:|---:|---:|---:|
| [11](flat11.txt) | 4 | 7 | 7 |
| [12](flat12.txt) | 7 | 53 | 34 |
| [13](flat13.txt) | 10 | 426 | 93 |

Run `python3 -B check.py` in this directory with assertions enabled.
It regenerates the patterns independently, compares up to isomorphism,
and counts loose bases as a check against the
[notebook team's table](../../for-math-model/004-flat-structures.md).

## Completeness

The graph H has bases for vertices and one edge per shared ray.
Assume distinct triples meet in at most one ray, that every ray is
covered and has multiplicity at most two, and that the graph of pairs
in the triples has no square. These are necessary incidence conditions
for a flat real system. H is simple with maximum degree three and
3T−29 edges. The family is recoverable by adding 3−d private rays at
each vertex of degree d. Isolated vertices correspond to loose bases.

A triangle in H gives three pairwise orthogonal shared rays, with
one more mate in each of the three bases, hence a square in the
pair graph. A 4-cycle in H gives a square directly. Conversely, in
a square in the pair graph, consecutive edges from the same triple
can be shortened to a single edge. Two such shortenings would require
two bases sharing two rays. With one shortening the bases give a
triangle in H. Without one they give a 4-cycle, since opposite edges
use four different rays. Thus we need precisely the graphs of girth
at least five, allowing forests.

Every connected graph with at least one edge is obtained from a
smaller connected graph by attaching a leaf or adding an edge whose
endpoints were at distance at least four. Delete a leaf if there
is one, and otherwise delete an edge on a cycle. The checker uses
both constructions, respects the degree bound, and takes unordered
multisets of connected components. For isomorphism it refines an
ordered partition by counts of neighbours in the current cells,
then branches on **every** way to single out a vertex in the first
nonsingleton cell. Isomorphisms preserve the whole branching tree
up to reordering the branches. Its minimum leaf is a complete key
because it is itself a relabelling of the graph.
