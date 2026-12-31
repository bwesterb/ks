# The graphs at 31 contacting basis pairs with a repeated witness

Consider nine distinct orthonormal bases of real rays in
dimension three. A contact across two disjoint bases is a
perpendicular ray pair with one member in each. Let J count
the pairs of disjoint bases in contact and E the distinct
perpendicular ray pairs so witnessed. All other bases of
the rays may be present.

Suppose **J = 31**, **E < 31**, and every eight-member
sublist has J ≤ 25. This is the part of the near-equality
case with shared rays in the small KS problem. Indeed,
[056bp40](056bp40-sharp-contact-pairs.md) proves J ≤ 31
on nine and J ≤ 25 on eight in KS systems through order
31. [056bp39](056bp39-nine-through-thirty-one.md) gives
E ≤ 30 there. The hypotheses here do not assume any
failure of colouring.

**Theorem, computer-assisted.** There are **745** full ray
graphs up to graph isomorphism, forgetting the choice of
the nine bases. For every graph except **four** the real
positions are determined up to orthogonal transformations
and algebraic conjugation. Three exceptional graphs each
allow one extra orthogonal pair to rotate freely in a plane,
and the fourth allows three such pairs in the same plane.
There are no other degrees of freedom.

| Rays | 22 | 23 | 24 | 25 | 26 |
|---|---:|---:|---:|---:|---:|
| Candidate graphs | 1 | 17 | 156 | 334 | 260 |
| Realisable graphs | 1 | 17 | 156 | 325 | 246 |
| Free cases | 0 | 1 | 3 | 0 | 0 |

The number E is determined by the graph among lists
satisfying the hypotheses. There is a gap at the bottom
and another at the top. In particular **E = 30 is
impossible**.

| E | 14 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Graphs | 1 | 2 | 26 | 47 | 45 | 45 | 61 | 130 | 84 | 62 | 106 | 87 | 49 |

Dropping E < 31 adds precisely the 78 disjoint graphs
of [056bp38](056bp38-rigidity-at-thirty-one.md), for
**823 graphs** in all. Indeed the condition on J for
every eight implies the analogous one on E, and the
two counts agree throughout for disjoint lists.

## 1. Sources for the missing pairs

Write D for the graph whose edges are pairs of bases
which intersect or have no contact. There are five edges.
The maximum degree is two. Indeed deleting a vertex of
degree at least three would leave eight bases with J ≥ 26.
Each ray in r bases accounts for r(r−1)/2 edges of D and
identifies r−1 occurrences. Thus there are 22 through 26
distinct rays, with sharing needed for a repeated witness.

Choose a degree-two vertex on a triangle in D if present
and otherwise any degree-two vertex. Its deletion leaves
three edges and no triangle. Use the same split as
[056bp32 §§1,3](056bp32-prescription-at-thirty-one.md).

* For three independent edges keep their three pairs
  of partners and the other two bases. Use three
  simultaneous replacements starting at a complete five,
  that is, five disjoint bases in contact across every pair.
* For a three-edge path or a two-edge path and one other
  edge, remove a degree-two vertex u and then a vertex v
  of the remaining edge not adjacent to u in D. This leaves
  a complete six. Put back v missing just its old partner,
  then u missing two old bases and in contact with v.

Finally restore the ninth basis with two old misses.

Use the sign, slot and logarithm tests of 056bp32 throughout,
with repeated witnesses allowed. In
[nine_replacements.cpp](nine_replacements.cpp) argument
`3d` runs the three replacements with precisely the sharing
convention used for four in §2 there. In
[contact_extension.cpp](contact_extension.cpp) append
`d` to each argument, with these changes.

1. In the first addition to the complete six allow every
   sharing pattern passing the common tests, as in
   [056bp29 §2](056bp29-two-extreme-eights.md).
2. In restoring u or the ninth basis, two contacting old
   bases may supply the same ray as target. This forces the
   same slot on the new basis. Otherwise that old ray
   would equal the third slot of the new basis.
3. Suppose the new basis shares a ray x with an old basis
   and they both contact a third basis. Their two contacts
   hit the same ray of the third basis exactly when they
   both use x. Indeed if one uses x so does the other,
   since each pair of disjoint bases has at most one contact.
   If neither does, a common target would give the two
   different slots used by the partners two distinct common
   perpendiculars, the target and x.

## 2. Passing from signatures to graphs

Use [repeated_nine.py](repeated_nine.py). Form the full
perpendicularity graph on all old rays by merging shared
slots, including all basis edges and all recorded contacts.
These are all the edges since bases with one ray in common
have no further cross perpendicularities.

Check no loops or squares, that every triple has three
different rays and the triples are different, and that
the intersections and contacts agree with the signatures.
Keep E < 31. Deduplicate using the entire ray graph,
forgetting the partition into bases as in
[056bp38 §1](056bp38-rigidity-at-thirty-one.md). Retain
the possible E values of each graph.

## 3. Exact coordinates up to conjugacy

For each starting pair of disjoint contacting triples, close
the six positions by repeatedly adjoining a vertex with at
least two known neighbours. Take a largest such closure.
For all but ten graphs this gives every vertex.

For a full closure use
[thirty_one_graphs.py](thirty_one_graphs.py) as in
056bp38 §§2–3. One contacting pair of disjoint triples
gives two positive parameters. Choose a sequence of
common normals starting there. Every extra edge reached
supplies a polynomial equation. A trial relation
y = a(x)/b(x), possibly with the parameters swapped,
is required to divide one equation with a quotient of
one weak coefficient sign. The denominator b has positive
coefficients on its nonzero terms. Substitute throughout,
take a univariate gcd and use exact division to find the
trial factors until only a factor of one weak sign remains.
Ignore x²−x+1 since it has no real roots. Also drop a
factor dividing a since it would force the other parameter
to be zero.

Use a starting pair for which this leaves at most one
factor. Test the monic polynomial f after rescaling the
generator for irreducibility by trial monic divisors
of degree at most half its degree modulo one of the
primes through 31. Reconstruct all vertices and test the
full perpendicularity graph in the resulting field.
Discard a collapse, a repeated ray or an adjacency mismatch.
Verify that the original factor has a positive root at
which the numerator a is positive. The checker uses a sign
change or zero between consecutive multiples of 1/16 and bounds a from below by
summing the lower bounds on its monomials over that interval.

Each such graph has at most one surviving irreducible
factor. Thus its coordinates, including the metric, are
determined **up to field embeddings and orthogonal
transformations**. In particular all common normals of
computed rays and all perpendicularities among those
normals are determined by the graph, since vanishing of a
field element is independent of the embedding.

The realisation test is sufficient even though we have
discarded the original signs. In the full graph, the
original nine triples corresponding to any retained
signature still have precisely the indicated contacts
and shared rays. The counts over the possible values of E
sum to 745, so each surviving graph contributes exactly once.

## 4. The ten proper closures

Apply §3 to the induced graph on the closure, except in
the final case of §5.

| Number | Old rays | In closure | Remaining structure |
|---:|---:|---:|---|
| 1 | 23 | 17 | Three free pairs on one pole |
| 3 | 24 | 22 | One free pair |
| 3 | 24 | 17 | One triangle and forced normals |
| 2 | 25 | 15 | Two triangles and forced normals |
| 1 | 25 | 15 | §5 |

In the first two rows each free vertex has exactly two
neighbours, namely its partner and a fixed ray X common to
all pairs. Thus arbitrary orthogonal pairs in X⊥ suffice
away from the finitely many forbidden directions at each
step. In particular there are no conditions left to check
other than avoiding coincidences and new perpendicularities.

For the next two rows use a remaining triangle i,j,k,
each with a single already placed neighbour, respectively
r,s,d. The placed rays at this step have rational
coordinates in a rational diagonal metric G. Write N(u,v)
for the cross product of Gu and Gv. Set

    x = N(r,s),       y = N(r,x),
    u = x + t y,      v = N(u,s),     w = N(u,v).

These are the only possible positions of i,j,k up to
scale, except for u = y at infinity. Impose w ⟂ d, a
quadratic equation in t. Its leading coefficient is
nonzero in every use, so infinity is excluded. Discard
negative discriminants, try both rational roots when
present and use one formal square root for a positive
nonsquare discriminant, which handles both conjugates.
Propagate known common normals again. Reject coincidences
and check the exact graph on every set of placed vertices.
Repeat with a second triangle if needed. The script
verifies the preconditions on each use of the formula.
Exactly one branch up to conjugacy survives for each
graph in these rows.

## 5. The remaining graph on 25 vertices

Use the zero-based labelling given by the explicit tuple
of neighbour masks in the function `moving`. Let the
orthogonal axes be 24,23,15 in that order. Write

    6 = (0,1,a),    5 = (0,1,b),    18 = (1,d,0),
    7 = (1,0,t),    8 = (−t,0,1).

All four parameters are nonzero and finite by distinctness.
Orient the axes so a and t are positive. Using ordinary
orthonormal coordinates, the indicated common normals give

    21 = (d a,−a,1),     22 = (d b,−b,1),
    13 = (1+a²,d a²,−d a),    14 = (1+b²,d b²,−d b).

Indeed 21 and 22 are perpendicular to 18 and respectively
6 and 5, and 13 and 14 complete the corresponding triples.

Vertex 16 is perpendicular to 23,14,21 and vertex 17 to
23,13,22. The two determinants in the first and third
coordinates must therefore vanish, giving

    1+b² + d²ab = 1+a² + d²ab = 0.

Hence b = −a and c = da satisfies c² = 1+a². In particular
14 is proportional to (c,a,1) and 13 to (−c,−a,1).

In the plane of 7⊥ the projections of 21 and 14 must be
orthogonal, since they are hit by 10 and 11 respectively,
the two different mates of 7. Likewise in the plane of 8⊥
the projections of 22 and 13 are hit by 9 and 12. Taking
products in the two planes gives

    (ct−1)² = a²(1+t²) = (c−t)².

Subtracting gives (c²−1)(t²−1) = 0, so t = 1. Substitution
gives c = −3 since c² > 1, hence a² = 8. Use the diagonal
metric (1,8,1) to keep all coordinates rational. The
script checks that these initial positions determine the
full graph by common normals and that the graph is exact.

## 6. Verification

Run with assertions enabled in this directory.

    set -o pipefail
    g++ -std=c++17 -O3 -march=native complete_seven.cpp -o /tmp/ks-complete
    g++ -std=c++17 -O3 -march=native nine_replacements.cpp -o /tmp/ks-replace
    g++ -std=c++17 -O3 -march=native contact_extension.cpp -o /tmp/ks-add
    /tmp/ks-complete 5 | /tmp/ks-replace 3d > /tmp/ks-match8d
    /tmp/ks-add 8d < /tmp/ks-match8d > /tmp/ks-match9d
    /tmp/ks-complete 6 | /tmp/ks-add 6d > /tmp/ks-path7d
    /tmp/ks-add 7d < /tmp/ks-path7d > /tmp/ks-path8d
    /tmp/ks-add 8d < /tmp/ks-path8d > /tmp/ks-path9d
    python3 -B repeated_nine.py /tmp/ks-match9d /tmp/ks-path9d

The matching run gives 7,435 eight-base signatures and
3,628 nine-base signatures. The path run gives 2,308, 9,987
and 3,286 signatures on seven, eight and nine bases. Together
the two nine-base files give the 768 candidate graphs in
the table. The compiled stages took about 29 CPU minutes
in this run. The graph and algebra checks took another
18 CPU seconds.
