# Every real KS system through 31 rays has full binary incidence row rank

**Theorem, computer-assisted.** On at most 31 distinct real
rays in dimension three impose all perpendicularities and
exactly one selection on each geometric basis. If the system
is uncolourable, the basis-by-ray incidence matrix has
**linearly independent rows over the two-element field**.

The conclusion holds also for any sublist of required bases
whose constraints are uncolourable with the perpendicularities.
There is no minimality hypothesis. Equivalently, on any such
KS system every prescribed vector of basis parities is attained
by some binary ray vector. That parity statement alone places
no independence constraint on the selected rays.

In contrapositive form, every configuration
through 31 rays with a nonempty even sublist of bases is colourable.
This includes the two-parameter family of
[057zzan](057zzan-moving-twenty-seven.md) and the
[dodecahedral system](057zzal-dodecahedral-frames.md).

## 1. Reduction to a cubic dual on twenty vertices

By [057zzap](057zzap-no-even-merges.md) a nonzero binary
dependence has either 18 or 20 bases, every covered ray
occurring twice. The 18-base case is colourable even after
the addition of four arbitrary rays by
[057zzao](057zzao-four-more-rays.md).

The other case uses 30 rays in 20 bases. Call these the
old rays and listed bases. Allow an extra ray x, taking it
isolated if there were only 30 rays. Use the cubic dual
from [057zzam §2](057zzam-minimum-even-bases.md). It is
connected since a separate component would itself give
a nonempty even sublist and would need at least 27 rays.
The same [enumerator](even_duals.cpp) with the cap raised
to twenty gives 5,783 cubic duals of girth at least five
on exactly twenty vertices.

For each dual, start the ray graph with the edges in the
listed bases. The argument allows every further geometric
basis, including among the old rays themselves. No list
of realizable duals is needed.

## 2. Affine sign clauses

Use the determinant equations and reorientation of
[057zzaj §§1–2](../path-signs/057zzaj-signs-and-rank.md)
on the old ray graph. The sign of Dᵢⱼ, the dot product of
unit representatives, is known zero on edges. Whenever a
three-step path determines a nonzero sign, that sign is an
affine binary form in the remaining free bits. Encode a
negative sign by one.

For each i,j outside a listed basis B consider

    −Dᵢⱼ + Σ Dᵢₖ Dⱼₖ = 0,          k in B.

Discard zero terms. If there are terms left and all have
known nonzero signs as affine forms, their signs cannot
all agree. XOR each with the first. At least one of the
resulting at most three forms must take value one.

The [solver](even_thirty.cpp) uses incremental binary
elimination. Reduce each clause by the current equations.

* If a subset of the forms has XOR equal to the constant
  one, the clause is satisfied.
* If all reduce to zero, reject. If only a single distinct
  nonzero form remains, require that form to equal one.

Iterate, then split on both values of a remaining nonconstant
form, or on a free bit if all clauses are satisfied. Back
substitution gives full assignments. For each, use sign
propagation and the order comparisons from
[057zzam §3](057zzam-minimum-even-bases.md).

The 5,783 graphs give 5,535 consistent initial binary systems.
The solver visits 29,653 nodes. Of 918 assignments reaching
full sign propagation, 292 pass it and 279 pass the order
test on 182 graphs. Each surviving assignment gives a set W
of possible further old perpendicular pairs. Include every
old nonedge still of unknown sign or forced to zero.

## 3. Bases through the outside ray

Any unlisted basis must use only new edges since every
original edge already has its unique third ray. In particular
a basis through x has form (x,i,j) for a pair ij in W.
Enumerate its complete list P of such pairs, including the
empty choice. The pairs are disjoint, and all their endpoints
are pairwise at distance at least three in the original ray
graph. An original edge would already have an old third ray,
and a length-two path already gives a common perpendicular.
The checker installs each chosen pair and both links to x.
There are 3,838 such choices across the surviving assignments.

At this point no further triangle at x is allowed. Other
links to x can still be added. In the rest of the search,
forbid any edge making a square, and any further edge
completing a triangle with x.

## 4. Cover the colourings

Enumerate every independent selection S meeting all the
listed bases. These are precisely the perfect matchings
of the dual. For each S consider two rows where eligible.

* With x zero, each pair of P must contain exactly one
  member of S.
* With x one, all pairs of P must miss S.

When P is empty the zero rows suffice since they persist
whatever links are added to x. An uncolourable completion
must block every eligible row. The following lists of
possible blockers are exhaustive.

1. An edge of W with both ends in S.
2. All three edges of a triangle of W whose vertices
   are outside S.
3. For a row with x one, an edge from x to a member of S.

Indeed every further old basis is a triangle of W.
Selecting two of its members is already covered by
item 1, missing it by item 2. The bases through x have
all been taken into account in P. Only item 3 is needed
for further perpendicularities at x.

Discard rows with an installed blocker. For each remaining
row remove blockers already forbidden by the current
graph. If any row has none, there is no such completion.
Otherwise select a shortest row and branch on adding
each of its blockers. For a triangle test its three
additions in succession. Every uncolourable target still
containing the current graph follows some branch.

When all rows are blocked, apply the
[057zzaj checker](../path-signs/sign_rank.cpp) to the graph
of installed edges. If x has fewer than three links omit
it for this final geometry test. The surviving old graph
has minimum degree at least four. Any target placement
would realize every retained edge with distinct rays,
which is all the sign and magnitude tests require.

The blocking search visits 393,077 nodes. Counts include
repeated outputs from different branches. Each output
fails either binary consistency or the full-rank test
on the multiplicative equations modulo five.

| Rays retained | Outputs | Binary contradiction | Full rank mod 5 | Remain |
|---:|---:|---:|---:|---:|
| 30 | 2,533 | 1,262 | 1,271 | 0 |
| 31 | 197,383 | 191,809 | 5,574 | 0 |

## 5. Reproduction

From this directory use C++20 with assertions enabled.
Renamed earlier entry points may generate warnings.
The first stage also emits smaller dual graphs which
the second ignores.

    g++ -std=c++20 -O3 -DEVEN_TWENTY even_duals.cpp -o /tmp/even-duals20
    g++ -std=c++20 -O3 even_thirty.cpp -o /tmp/even-thirty
    g++ -std=c++20 -O3 ../path-signs/sign_rank.cpp -o /tmp/even-rank
    /tmp/even-duals20 | /tmp/even-thirty | /tmp/even-rank

The last command leaves standard output empty. The proof
through 31 also uses the runs documented in 057zzam,
057zzao and 057zzap.
