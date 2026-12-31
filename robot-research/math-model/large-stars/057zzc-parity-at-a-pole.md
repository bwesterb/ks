# An active parity contradiction needs at least 21 rays

**Theorem, computer-assisted.** Fix any direction Y in real
dimension three. Take at most twenty active rays, meaning distinct
directions other than Y nonorthogonal to Y. Use any orthogonal
triples among them and any perpendicular pairs spanning Y as
contexts. There is a subset meeting each context in an **odd**
number of rays.

Thus any proof against Y = 1 using only parity on these contexts
needs **at least 21 active rays and at least 15 contexts**. In a
KS family of order N such a proof at a member Y is impossible
if its perpendicularity degree exceeds N−22. This allows
imposing every geometric pair spanning Y, even when its horizontal
completion is absent.

The theorem concerns a weaker requirement than an ordinary
colouring. The subset may contain all three members of a triple
or two perpendicular rays appearing in different contexts. Its
advantage is to identify where arguments using only incidence
parity stop working.

## 1. Parity and graph generation

The required equations over the two-element field have one
variable per ray and right-hand side one for every context.
By row elimination, inconsistency is equivalent to an odd
collection of contexts using each vertex an even number of
times. Take a smallest such collection and count only the n
vertices it uses. Necessarily the number of triples is even,
by summing all incidences. The number k of pairs is odd.

Distinct pairs spanning Y are disjoint, since a given active
ray determines its only possible mate by projecting Y onto the
perpendicular plane of the ray. Start with k edges on 2k of n
vertices and add the three edges of each triple. Every edge
belongs to exactly one context, since a pair spanning Y has
a horizontal completion and every perpendicular pair has just
one completion.

Write pᵢ = 1 at the initial paired vertices and zero elsewhere.
At every stage the graph degree dᵢ gives current context
multiplicity (dᵢ+pᵢ)/2. The final multiplicity must be positive
and even. Thus the least possible final degree is

    lᵢ = 4 max(1, ceil((dᵢ+pᵢ)/4)) − pᵢ.

A vertex with lᵢ > dᵢ must be in a further triple. Choose one
such vertex, then try all pairs of other vertices for that triple.
If none is deficient, stop and test the graph. Every vertex is
then covered evenly. As k is odd, this is already a parity
contradiction, so minimality forbids further triples.

## 2. Conditions at each step

* Vertices in a new triple have pairwise current distance at
  least four, allowing infinite distance. An existing edge has
  already been used. At distance two, the common neighbour
  would be their completion, requiring an already used edge.
  At distance three, a new edge makes a square, impossible by
  uniqueness of a common perpendicular.
* In the final graph the endpoints of all two-step walks from i
  without backtracking are distinct, again by absence of squares.
  They exclude i and any mate of i in a pair spanning Y. Hence

      1 + pᵢ + Σ (dⱼ−1) ≤ n,

  with final degrees and the sum over final neighbours j.
  Use lⱼ at current neighbours, and charge two for each of the
  lᵢ−dᵢ still needed. If fewer vertices at distance at least four
  are available, reject. If only b of these are paired, charge
  one more for each needed neighbour beyond b, since unpaired
  vertices have final degree at least four.
* For each pair x,y spanning Y and any further neighbour u of y,
  using unit vectors gives

      |Y·u| = |Y·x| |x·u| < |Y·x|.

  Reject directed cycles of these comparisons.

Use the relabelling routine of
[028b](../active-audit/028b-context-search-and-rigidity.md) to
skip repeated graphs. Each key is a full adjacency matrix after
permuting vertices. The initial paired vertices are recognizable
by odd degree. Their pair edges are exactly the edges in no
triangle, since a pair spanning Y has no active completion.
Thus the key retains the entire context system. Ties in refinement
signatures cannot cause a false identification.

## 3. Projection matrices and one further linear step

Use the projection vectors and reduced Gram matrix G of
[057zzb](057zzb-active-projection-matrices.md). Reject a forced
zero squared length of Y or of any active projection. When
there are at most six remaining homogeneous Gram parameters,
form all 4 by 4 minors of G. Row reduce their coefficients on
degree-four monomials.

Write z for the parameter proportional to the squared length
of Y. If the row space contains z⁴ the pattern is impossible.
Otherwise, whenever a row is divisible by z, divide out this
factor and multiply by each other parameter in turn. These new
quartic equations are still necessary because z ≠ 0. Add them
to the linear elimination and repeat. The checker orders monomials
as sorted index tuples, with z index zero and the lexicographically
largest term used as pivot. Hence any row whose pivot is divisible
by z has this factor throughout. Stopping while more equations
might be deducible only weakens the test.

For any pattern still unresolved, use the
[squared-cosine test](../squared_intervals.hpp) at depth one.
There is one formal horizontal completion label per pair and
the state label Y. Labels may coincide where allowed by the
required orthogonalities.

## 4. Counts

The [generator](active_parity.cpp) visits 1717089 nodes, retains
334219 distinct keys and outputs 1879 graphs through order twenty.
Rows with no output are omitted. Each column after the total
counts the first test excluding a pattern. The second quartic
column uses division by the scale.

| n | k | Total | Zero scale | Zero diagonal | Minors | Divide | Intervals |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 3 | 1 | 0 | 0 | 1 | 0 | 0 |
| 14 | 5 | 5 | 1 | 3 | 1 | 0 | 0 |
| 15 | 3 | 6 | 1 | 1 | 4 | 0 | 0 |
| 16 | 1 | 1 | 0 | 0 | 1 | 0 | 0 |
| 17 | 5 | 83 | 23 | 28 | 32 | 0 | 0 |
| 18 | 3 | 64 | 6 | 10 | 10 | 38 | 0 |
| 18 | 7 | 16 | 16 | 0 | 0 | 0 | 0 |
| 19 | 1 | 8 | 1 | 0 | 0 | 0 | 7 |
| 19 | 5 | 35 | 31 | 0 | 4 | 0 | 0 |
| 19 | 7 | 102 | 16 | 23 | 63 | 0 | 0 |
| 20 | 3 | 3 | 3 | 0 | 0 | 0 | 0 |
| 20 | 5 | 1246 | 156 | 267 | 236 | 587 | 0 |
| 20 | 7 | 309 | 309 | 0 | 0 | 0 | 0 |
| All | | 1879 | 563 | 332 | 352 | 625 | 7 |

Since a contradiction therefore needs at least 21 vertices,
it uses at least 42 incidences. Each context has at most three,
and the number of contexts is odd. This gives the bound of
fifteen.

## Reproduction

Run the [checker](active_parity.py) with Python 3.10 or later,
a C++20 compiler and assertions enabled.

    python3 -B active_parity.py

The checker accepts optional inclusive lower and upper orders.
It uses no old enumeration logs. Its only dependencies within
the repository are the graph routines for adjoining formal
horizontal completions and invoking the interval filter, alongside
the exact linear algebra of [projection_gram.py](projection_gram.py).
