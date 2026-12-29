Data
====

Graphs are in graph6 format, one per line, unless noted.  Every candidate
listed here is refuted, so none is a Kochen-Specker system.

![An 8-vertex graph with its graph6 string and its library line, and the sizes of the 1655 graphs in libE.txt](../writeup/img/graph-files.svg)

| file | contents |
|------|----------|
| `order25/candidates.g6` | the 31 candidates of order 25 up to isomorphism (37 as printed) |
| `order25/unemb.txt` | 11 unembeddable graphs found there, added to the library for order 26 |
| `order26/candidates.g6` | the 1067 candidates of order 26: 1065 of the main run and 2 with 11 bases |
| `order26/candidates-sparse-part.g6` | first 6 graphs printed by the part that was abandoned and redone; the 2 with 11 bases are also in `candidates.g6`, the 4 with 9 and 10 bases are excluded by the bound on bases |
| `order26/last-candidate-*` | Singular output for the one candidate z3 could not decide |
| `order27/candidates.g6` | the 524 candidates of order 27 |
| `order27/candidate-passing-sign-test.g6` | the one of them that the sign test does not refute (Singular and z3 do) |
| `order28/candidates.g6.gz` | the 153,991 candidates of order 28 |
| `symmetric/u.28.2.g6`, `symmetric/big30.g6` | open sets of the symmetric search at an intermediate stage: 4193 graphs on 28 vertices (p = 2), 2798 on 30 (p = 3); closed later |
| `symmetric/open_all.g6`, `symmetric/open_all.res` | the 64 graphs z3 left open, and their refutation by Singular; graph 57 is the near miss of [constructive.md](../writeup/constructive.md) |
| `symmetric/unemb-z3.txt` | unembeddable graphs from the symmetric search, by z3 |
| `library/libE.txt` | 1655 unembeddable graphs, each with a z3 proof on exactly that graph; origin in `libE.how` |
| `library/libE_lazyonly.txt` | 144 from the lazy oracle only; Singular confirms 139 (`libE_lazyonly.singular.res`) |
| `library/libx.txt` | 14 further unembeddable graphs |

Library files have one graph per line: number of vertices, number of
edges, edge list.  The searches also use the library of Li and Ganesh,
which is not copied here; see [../README.md](../README.md#caveats).

Counts and refutations: [lower-bound.md](../writeup/lower-bound.md) and
[symmetric.md](../writeup/symmetric.md).
