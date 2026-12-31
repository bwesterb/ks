# Eleven rays in pairs at the twenty-five poles

Let \(Y\) denote the thirteen Yu–Oh rays, represented by all
nonzero vectors of \(\{-1,0,1\}^3\) up to sign. Let \(C\)
denote the twelve rays represented by signed permutations of
\((1,1,2)\), and let \(Z=Y\cup C\). Work over the reals in
dimension three.

**Theorem, computer-assisted and sharp.** Fix *any* of the 24
colourings of \(Z\), writing \(S\) for the rays selected. On a
set of at most eleven distinct rays outside \(Z\), prescribe
perpendicular pairs, each with its common normal in \(Z-S\).
There is a pairwise nonperpendicular set hitting every prescribed
pair. The pairs can share endpoints, and their poles may repeat.

The conclusion concerns the pairs themselves. A separate
condition is needed to combine the selection with old rays
already assigned one, since the hypotheses permit endpoints
perpendicular to such old rays. Section 4 gives a way to use the
result in extension proofs.

## 1. Sharpness

Number the following rays from 0 to 11 in the order shown.

~~~
(5, 1, 2)   (5,-2, 1)   (1, 1, 4)   (1,-5, 4)
(4,-7,-1)   (1, 0, 4)   (3,-1,-2)   (2, 2,-1)
(0, 1, 2)   (0, 2,-1)   (4, 0,-1)   (1, 1,-3)
~~~

Take the pairs \(09,18,27,36,(4,11),(5,10),89\).
Their seven poles lie in \(Z-S\) for the colouring selecting
\((0,0,1),(0,1,-1),(1,-1,1),(1,0,1)\) on \(Y\). Each
ray of C is forced by its two neighbours in Y. None of the
twelve endpoints is perpendicular to a selection on Y.

Selecting 8 forces 0 and 2, which block 11 and 10. Selecting 9
forces 1 and 3, which also block 11 and 10. Either way 4 and 5
must both be selected, but they are perpendicular. Thus the
eleven-ray bound is best possible even for rational endpoints.

## 2. A more precise finite result

For a pole palette \(A\subseteq Z\), ask if the conclusion
holds for every such family on at most eleven rays with poles
in A. It holds precisely when A contains **none** of the
following eight subsets up to signed coordinate permutations.
For compactness the entries are bit masks, bit zero first.
Order Y and then C separately by lexicographically increasing
primitive vector with first nonzero coordinate positive.

~~~
50436  51968  54528  205056  208900  418048  631040  2899972
~~~

For instance the four-pole mask 205056 is
\(\{(1,0,0),(1,-2,-1),(1,-1,2),(1,1,-2)\}\).
Every one of these eight sets meets every colouring of \(Z\),
giving the theorem. All eight failures already have witnesses
on ten endpoints. Every family on nine or fewer endpoints
therefore allows a selection even when the poles may come from
all of Z.

## 3. Verification

Take a minimal unsatisfiable list M of prescribed pairs, deleting
all vertices no longer incident with M. The full graph H of
perpendicularities on these endpoints is connected, since
different components can be solved independently. Its minimum
degree is at least two. A degree-one vertex can always be used
to satisfy its one pair if the mate is still unselected. H is
square-free by uniqueness of the common normal. A prescribed edge
cannot be in a triangle of H since its pole lies outside H.

For each maximal independent set of H, record a clause consisting
of all edges missed by that set. An unsatisfiable list meets
every clause, since any independent selection can be enlarged to
a maximal one. Enumerate the minimal hitting sets of these clauses
by branching on the first permitted edge used from a shortest
remaining clause. At a leaf require that every chosen edge have
a clause it alone hits, and that every vertex be covered.
For each endpoint the incident prescribed edges use different
poles. Direct cross products over Z give 72 positions D outside
Z having at least two neighbours in Z, and each has at most
three. Thus every prescribed degree is at most three.

If any endpoint is in D, choose a start of prescribed degree
at least two when possible. Otherwise try all starts. For each
of the 72 possible starting positions, continue with an endpoint
adjacent to one already placed. Two placed neighbours determine
the next position. With one placed neighbour the next position
is its common normal with one of the proposed poles. Test all
edges, nonedges, distinctness, exclusion from Z and the unique
pole in Z on each prescribed edge. This checks the case with
a position in D by exact integer arithmetic.

Otherwise the pairs are disjoint, and the endpoints have just
one neighbour each in Z. Assign their poles from Z and use
the single projective parameter of
[049r §3](049r-six-independent-pairs.md#3-a-single-binary-quadratic-parameter).
Poles of adjacent endpoints in different pairs must be
different and nonperpendicular. Equal poles would repeat a
mate, and perpendicular ones would give a square. Endpoints
with a common neighbour in H cannot have equal poles either.

The [checker](yu_binary.cpp) tests the homogeneous edge quadratics,
their common solutions on the conic, and then the original edges,
nonedges, positions and supports. An integer square-root estimate
for the discriminant is bracketed by exact integer comparisons.
The [driver](yu_binary.py) compiles with signed-overflow checking,
recreates the graph input with
[047](../interior/047-twelve-interior-rays.md), checks §1 and
removes redundant pole sets by containment under signed
permutations. From this directory run

~~~sh
python3 -B yu_binary.py
~~~

| Order | Connected H of minimum degree two | Lists M | Disjoint | Placement nodes from D | Survivors from D |
|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 1 | 0 | 84 | 0 |
| 6 | 3 | 0 | 0 | 0 | 0 |
| 7 | 10 | 3 | 0 | 252 | 0 |
| 8 | 28 | 10 | 0 | 11,712 | 0 |
| 9 | 112 | 21 | 0 | 306,756 | 0 |
| 10 | 533 | 106 | 44 | 33,428,808 | 384 |
| 11 | 3,126 | 239 | 0 | 13,398,012 | 432 |

A triangle at order three has no eligible edge. The disjoint
branch tests 72,114,600 pole assignments. There are 37,632
survivors of the conic filter, including 1,320 with rank one,
and 1,512 assignments with a real placement. The two branches
together give twelve pole sets up to symmetry. Four contain
smaller sets from this same list up to symmetry.

## 4. Propagation

Suppose \(P\subseteq Z\) and a known part containing P has a
colouring restricting to \(S\cap P\) for some colouring S of Z.
There are at most eleven unknown rays outside Z. Assume every
remaining basis contains an old pole in P and has one or two
unknown slots. Select any forced last slot where all other slots
are zero. Whenever a selection blocks one endpoint of a pair
at an unselected pole, select the other endpoint.

If this propagation stops without a perpendicular pair of
selections, the known colouring extends. Indeed the remaining
unmet pairs are at unselected poles. Both endpoints of each
are compatible with every selection so far, so the theorem
solves them simultaneously. A pair already hit by the pole or
by propagation cannot acquire a second selection since its
remaining slots are blocked. All still unused rays can be set
to zero.

In particular any failure must be witnessed by a clash between
two chains of implications. The initial setting of the known
part needs to satisfy all bases lying entirely in that part.
