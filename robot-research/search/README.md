Structure-first search
======================

An independent implementation of the *structure-first* search of Li and
Ganesh ([arXiv:2611.35799](https://arxiv.org/abs/2611.35799)), who used it to
show that a Kochen-Specker system has at least 25 vectors.

The graph G of a minimal Kochen-Specker system is squarefree, has minimal
vertex degree three, every vertex is in a triangle, it is not
010-colourable and it is embeddable.  Write G = G_B + X, where G_B is the
union of the triangles (*bases*) of G and X are the remaining edges.

 1. **Stage 1** (`ks -e`) enumerates the possible G_B up to isomorphism:
    linear 3-uniform hypergraphs covering all n vertices, whose
    collinearity graph is squarefree.  This is done by canonical augmentation
    with nauty.
 2. **Stage 2** runs one SAT problem (CaDiCaL) per structure with a variable
    for every possible edge of X.  The 010-colourings of G are exactly the
    sets that contain one vertex of each basis and no edge of X, so
    non-colourability is a list of positive clauses known up front.  The
    automorphisms of the structure are broken with lex-leader constraints.
    Whenever the solver finds a graph, it is searched for a known
    unembeddable subgraph, which is then forbidden.  Graphs without known
    unembeddable subgraph are printed as `CAND`.
 3. `embed.py` decides embeddability of the candidates exactly with z3,
    and can reduce an unembeddable graph to a small unembeddable subgraph
    to extend the library.

Building and running
--------------------

Requires nauty (`libnauty-dev`), CaDiCaL (`libcadical-dev`) and for
`embed.py` the z3 Python bindings (`python3-z3`).

    make
    ./ks 22 -l library.txt             # single core, a few seconds
    ./run.sh 25 library.txt out/       # all cores

The library of unembeddable graphs used is `data/obstructions/libstarstar.txt`
of [Li and Ganesh's KS24 repository](https://github.com/BrianLi009/KS24),
extended with `../data/order25/unemb.txt` for order 26.

    sed 's/^CAND //' out/candidates.txt | ./embed.py

Validation
----------

 * The number of basis structures agrees with those reported by Li and
   Ganesh for every order up to 24 (310, 650, 1905, 5423, 19620, 76192,
   347189 and 1748733 for orders 17 to 24).
 * Without library, the search finds every graph on at most 21 vertices
   of `../../graphs/candidates.g6` in which every vertex is in a triangle
   (`ks n -a` prints all solutions).
 * Orders up to 24 yield no candidates, reproducing the bound of 25.
   Order 24 takes about 20 CPU-minutes.

Results
-------

| order | basis structures | candidates | CPU time |
|------:|-----------------:|-----------:|---------:|
| 23    |          347,189 |          0 |   2 min. |
| 24    |        1,748,733 |          0 |  20 min. |
| 25    |        9,897,405 |         37 |  4 hours |

The 37 candidates of order 25 (31 up to isomorphism, see
`../data/order25/candidates.g6`) are all shown to be unembeddable by z3.
**So there is no Kochen-Specker system with 25 vectors: a
Kochen-Specker system has at least 26 vectors.**

Order 26 is not finished.  4799 of the 4800 parts are done (61.8 million
structures in total, about 95 CPU-hours); they gave 1067 candidates
(`../data/order26/candidates-partial.g6`), of which z3 shows 1066 to be
unembeddable and Singular the last one
(`../data/order26/last-candidate-certificate`).  The remaining part
contains the structures with fewer than 12 bases and was still running
after 13 hours.

Caveats: this is a computer-assisted result that has not been certified.
It relies on the correctness of this code, nauty, CaDiCaL (no proofs were
checked), z3 (for the unembeddability of the candidates) and the library of
Li and Ganesh (which they certified in Lean).
