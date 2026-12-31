# Twenty-four minimal obstructions on sixteen rays

Use the graph of all perpendicularities of distinct real
rays in dimension three. A proper three-colouring assigns
different labels to adjacent vertices. A family is critical
here if it has no such colouring but every proper subfamily
does.

**Theorem, computer-assisted.** There are **24** critical
families of order sixteen up to orthogonal transformations.
Their graphs are distinct. Each graph determines its geometry
uniquely, with the convention that all perpendicularities must
be recorded. Their squared-cosine fields have degrees

| Degree | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|
| Families | 3 | 13 | 5 | 3 |

Together with [049zzd](049zzd-uncovered-fifteen.md) this
gives 26 minimal obstructions through order sixteen, without
a coverage hypothesis.

**Disjointness.** No one of the 24 can occur together with
a disjoint critical family of order thirteen or fifteen in
any **covered** family of order at most 31. This needs no KS
hypothesis. Hence for a covered KS-uncolourable family of
at most 31, [049zzg](049zzg-disjoint-fifteens.md) leaves only

    Yu–Oh + a critical family of order 17 or 18

as possible sizes for two disjoint failures after minimising
each side.

## 1. Graph and coordinate classification

The computation of 049zzd at order sixteen gives

| Graphs | Fail | Critical | Survive depth 12 | Survive depth 40 |
|---:|---:|---:|---:|---:|
| 1,655,659 | 5,453 | 3,201 | 38 | 38 |

The 38 survivors are in
[critical_sixteen.txt](critical_sixteen.txt). The checker
verifies the list up to isomorphism. Use zero-based row
numbers throughout.

The exact calculation is [critical_sixteen.py](critical_sixteen.py),
using the coordinate construction of
[073c](../three-colours/073c-eighteen-covered-rays.md).
In 37 graphs there is an edge \(a,b\) and a neighbour
\(u\ne b\) of a nonadjacent to b, and likewise a neighbour
\(v\ne a\) of b nonadjacent to a, which together generate
all the rays by common normals. In scaled axes we can put

\[
 a=(1,0,0),\quad b=(0,1,0),\quad
 u=(0,1,1),\quad v=(1,0,1),\quad
 G=\operatorname{diag}(x,y,1),\quad x,y>0.
\]

Indeed the two indicated nonzero entries of each of u and v
must be nonzero by distinctness and the nonedges. Scaling
the first two axes independently gives the chart. For row
35 use one more neighbour \(w=(0,z,1)\) of a, again with
\(z\ne0\) by distinctness and the nonedges. The indices
\(a,b,u,w,v\) in that row are \(0,11,7,12,1\).

Use [path_polynomials.py](../valuations/path_polynomials.py)
to build all further positions and impose every remaining
edge by a polynomial equation. The common normal of
rays r,s is \((Gr)\times(Gs)\). Removing common scalar
factors in each construction is safe since this cross
product is nonzero at every distinct placement.

Factor each equation and discard repetitions and factors
which are nonzero on the chart. These are z and polynomials
in x and y with all nonzero coefficients of the same sign.
Compute a lexicographic Gröbner basis over the rationals
and repeat this simplification until stable. The operations
preserve the simultaneous zeros in the chart. Row 35 gives
the constant 1. Each other surviving system gives one
univariate equation in x or y and a formula for the
remaining parameter as a polynomial in that variable.

Factor the univariate polynomial over the rationals. Work
in the quotient field of each irreducible factor, reconstruct
the rays and check distinctness and the **exact** edge set.
With these tests a branch that survives for one embedding
survives for every embedding where \(x,y>0\). Isolate the
real roots with rational intervals and verify positivity
of the two entries by interval Horner evaluation. Each of
the following rows has exactly one valid branch and one
positive-metric embedding. All other rows are excluded.

    1 3 5 6 7 9 12 13 14 15 16 18 20 23 25 26 27 28 31 32 33 34 36 37

The scaled coordinates give every squared cosine in the
field of x,y. Conversely \(c(a,v)=x/(1+x)\) and
\(c(b,u)=y/(1+y)\), so this is the exact field.

## 2. A disjoint fifteen

Suppose one of the sixteen-ray systems D and the cubic
fifteen B of 049zzd occur disjointly in a covered family of
at most 31 rays. They exhaust the family. Each of the six
uncovered labels of B must therefore lie on a crossing basis.
Each such basis identifies a terminal, the missing common
normal of some perpendicular pair in one copy, with a member
of the other copy.

Use the compatibility calculation of 049zzg §3 with one
change to allow different number fields. For the squared
cosine between two positions record its numerical rational
value when rational, and otherwise the characteristic
polynomial of multiplication by it in the ambient field.
An equality between the two sides requires equal records.
Indeed an irrational value in the cubic field of B generates
that field. If it belongs to the field of D, that field's
degree is a multiple of three, hence exactly three in the
range here. Both characteristic polynomials would then
be the same minimal polynomial.

As in 049zzg, take all coincidences serving at least one of
the six labels and enumerate subsets preserving these records
pairwise with no repeated labels on either side. For every
D, at most **three** of the six labels are served. This is
a contradiction.

## 3. A disjoint Yu–Oh

Let A be Yu–Oh. Suppose A and D are disjoint and lie in
a covered family of at most 31 rays. At most two further rays
are available. Each touches at most one body diagonal of A,
so two distinct bodies must be covered already in \(A\cup D\).

For each such body, either the body coincides with a terminal
of D, or a terminal at that body coincides with a ray of D.
Take two of these coincidences. Order them by the indices in
the list of D followed by its terminals. On the A side allow
all representatives up to signed coordinate permutations.
The two labels on each side must have the same squared
cosine. That value is nonzero and less than one by the
explicit coordinates on A.

Here is the calculation of the possible relative positions.
Use the letters \(u,v\) for the two rays on the A side in
ordinary Euclidean coordinates, and \(r,s\) for their
counterparts in D with metric G. A similarity L can be
scaled to send r to u. Writing
\[
 a=u\cdot u,\quad p=r^\top G r,\quad
 k=\frac{a\,(r^\top G s)}{p\,(u\cdot v)},
\]
it then sends s to \(kv\). On the remaining direction put
\[
 m=(Gr)\times(Gs),\quad n=u\times v,\qquad
 Lm=k T n,\quad T^2=\frac{p\,\det G}{a}.
\]
This gives precisely the two possible signs, since
\[
 k^2 T^2\,(n\cdot n)=(a/p)\,m^\top Gm.
\]
The checker verifies this identity and uses the resulting
linear map on all rays of D.

In all cases reaching this stage the field K of D has
degree one or two. When \(T^2\) is rational the field is
rational too. Otherwise \(T^2\) is linear in a quadratic
generator with nonzero slope. Express the generator in
terms of T and substitute in its minimal polynomial. Factor
the resulting equation over the rationals. Each irreducible
factor is one case for the incidence tests, since different
real embeddings of the same field preserve all zero and
nonzero tests.

| Row | Coincidence pairs | Field cases | Disjoint cases | Further tests |
|---:|---:|---:|---:|---:|
| 1 | 18 | 18 | 2 | 18 |
| 3 | 14 | 14 | 4 | 36 |
| 13 | 1 | 1 | 1 | 9 |
| 14 | 8 | 12 | 2 | 18 |
| 26 | 4 | 4 | 0 | 0 |

All other rows give no coincidence pairs. In each remaining
disjoint case, exactly two bodies of A still need coverage.
There must be two further rays, one for each body, so each
body's other partner belongs to \(A\cup D\). Enumerate these
partners and adjoin the corresponding common normals. In
all 81 tests at least two labels are still uncovered. This
proves the disjointness result.

## Reproduction

Run in this directory with geng and SymPy available and
assertions enabled.

    c++ -O3 -std=c++20 critical_colours.cpp -o /tmp/critical
    geng -qfd3 16 | /tmp/critical | python3 -B critical_sixteen.py

For the algebraic and disjointness steps alone use

    python3 -B critical_sixteen.py < critical_sixteen.txt

The output columns are the row number, field degree and the
four counts of the last table.
