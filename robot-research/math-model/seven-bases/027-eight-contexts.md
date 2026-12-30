# Forcing a state to zero needs eight contexts, also over the complex numbers

**Theorem (computer-assisted).** In real or complex dimension three, fix
a ray v. Any family of at most seven orthogonal contexts spanning v
has an independent transversal. A context is a set of pairwise
orthogonal rays whose span contains v. Independence uses all
orthogonalities among the rays. Thus any family of bases that rules
out choosing v must have **at least eight bases not containing v**.

For the consequence, delete rays perpendicular to v from every base
missing v. Its remaining rays still span v. A transversal of the
reduced family, together with v, hits every original base. The
consequence holds when v is prescribed even outside the listed family.
In a KS system with T required bases each ray therefore belongs to at
most T−8 of them.

[025b](../cap-cover/025b-seven-cannot-cover.md) has a different proof
over ℝ using a 45° cap, without an enumeration of orthogonality graphs.
Here the input is the small active-ray classification of
[028](../active-rays/028-fifteen-active-rays.md) or
[028b](../active-audit/028b-context-search-and-rigidity.md). We do
not exhibit an example with eight contexts.

## Reduction to 57 families

Suppose there is a counterexample and take one with as few contexts
as possible, say m ≤ 7, allowing any state. As in 028, delete v
and the contexts through it, delete the rays perpendicular to v
and discard unused rays. Every remaining ray is active, meaning
different from v and nonorthogonal to it. We have t pairs and m−t
triples. Repeated contexts are unnecessary.

There must be at least two pairs. Otherwise choose a ray x in the
only pair, or any ray occurring if there are no pairs. Remove contexts
through x. Every other context is a triple, so it spans x. Delete
the rays perpendicular to x from each such triple. The remaining
contexts still span x and there are fewer of them. By minimality
they admit an independent transversal. Adding x gives the desired
transversal for the original family.

By 028 there must be at least 15 active rays. Equality in that
classification requires eleven distinct contexts. Thus here

    16 ≤ n ≤ 3m − t,      6 ≤ m ≤ 7,      2 ≤ t ≤ 3m − 16.

Regard the m contexts as numbered, pairs first. Each shared ray is
described by the subset of context numbers in which it occurs.
A subset of size s costs s−1 units from the budget 3m−t−16. It
contains at most one pair index since the mate of x in a pair
spanning v is the nonzero projection of v onto the perpendicular
plane of x, up to scale. Two subsets cannot share two indices.
Indeed two contexts with two common rays would have to be identical
or a pair inside a triple, and the third ray would then be inactive.

[patterns.py](patterns.py) lists the subsets in increasing order,
respects the context capacities and fills the remaining slots with
separate private rays. It rejects a square of mandatory edges and
an active common neighbour of a pair. It removes duplicates at
output by all permutations of the t pair indices and the m−t
triple indices. This gives the first three columns below.

## Searching for the other orthogonalities

[search.cpp](search.cpp) starts each family with the graph of all
pairs within its contexts. Other active edges can only be at
distance at least four, including infinite distance. An edge at
distance three creates a square. At distance two it creates a
triangle on an existing context edge. The completion of such an
edge is either inactive or already specified by its triple.

Use a Boolean variable for each remaining potential edge. Require
the following clauses.

* For every independent transversal of the starting graph, some
  pair in it must be made an edge. Branching on the first unhit
  context enumerates all needed choices.
* Every private ray needs an extra neighbour. Otherwise remove its
  context. The smaller problem has a transversal, to which one
  can add the private ray if the removed context is still unhit.
* Forbid every square, and any outside vertex adjacent to two
  members of a context. Triangles consisting wholly of extra edges
  are allowed. There is no assumption that the m contexts exhaust
  the orthogonal triples.

For speed, some permutations preserving the context family are
tested for lexicographic minimality of the edge string. The program
checks each permutation on the whole family. A lexicographically
least representative passes all tests. The auxiliary prefix flags
can be set to the actual equalities of prefixes.

For each satisfying assignment, remove dispensable edges while
retaining all transversal clauses. Add a formal label for each
pair completion, adjacent to the pair and to v. These new labels
**may coincide** with one another. Apply the
[squared-cosine interval exclusion](../active-rays/028-fifteen-active-rays.md#the-geometric-exclusion)
from 028. Each test uses only required edges, so a refutation of
the smaller graph also excludes every superset, independently of
any of the Boolean clauses or symmetry tests. Only then add the
clause blocking all such supersets. An unresolved graph stops the
program with status 2. Every family ended with unsatisfiability.

| m | t | Families | Models checked | Excluded at depth 1 | Further excluded at depth 64 |
|---:|---:|---:|---:|---:|---:|
| 6 | 2 | 1 | 0 | 0 | 0 |
| 7 | 2 | 40 | 3,982 | 3,982 | 0 |
| 7 | 3 | 12 | 124,979 | 124,343 | 636 |
| 7 | 4 | 3 | 325,120 | 316,360 | 8,760 |
| 7 | 5 | 1 | 225,347 | 220,108 | 5,239 |
| All | | 57 | 679,428 | 664,793 | 14,635 |

## Reproduction

From this directory use Python 3 and a C++17 compiler. Set PREFIX to
the installation prefix for CaDiCaL, here version 2.1.3.

    g++ -std=c++17 -O3 -march=native -I"$PREFIX/include" search.cpp "$PREFIX/lib/libcadical.a" -o /tmp/ks-seven
    python3 -B patterns.py > /tmp/ks-families
    /tmp/ks-seven < /tmp/ks-families > /tmp/ks-seven.log

The 57 output rows give family number, m, t, n, transversal clauses,
models tested and the two exclusion counts. The numbers of models
depend on the SAT solver and the order in which dispensable edges are
removed. The proof uses the final UNSAT answers, with CaDiCaL and
the checker as trusted code. This is not a formal proof certificate.
