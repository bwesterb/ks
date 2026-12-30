# Two matching reductions around one exceptional shared ray

Work with a specified list of distinct orthogonal triples of real rays
in dimension three. Require one selected ray per listed base and
forbid selecting any two perpendicular rays. As in
[041](041-shared-rays.md), a shared ray occurs in at least two
listed bases. Its degree counts **all** perpendicular neighbours.

Suppose the list is uncolourable on at most 30 rays and all shared
rays except possibly h have degree four. Pass to an inclusion-minimal
uncolourable sublist and keep the rays used there. By 041 the ray h
is still shared and still has degree at least five. Write t for the
number of bases through h.

Form G on the bases, joining them when they share a ray other than
h. Mark the t bases through h. Let G′ delete the marked vertices.
An exposed vertex here means one that can be left unmatched by
**some** maximum matching. We prove the following results.

* Every marked vertex is exposed in G. Every other vertex is
  exposed in G or in G′.
* If the exposed vertices in each graph are independent within
  that graph, **exactly 30 rays** are needed and **t ≥ 3**.
  In particular this applies whenever G is bipartite, including
  every forest. There is only one nontrivial component of G.
* The equality case has very little freedom. There are five private
  rays on one side of the component and the isolated marked bases
  together, and t−1 on the other side. If the latter set is Q,
  then

      Σ_{q in Q} sin²(angle(h,q)) ≤ 1.

  Every q is active at h, and when |Q| ≥ 3 they are pairwise
  nonorthogonal. Given h = 1, any one member of Q may be omitted and **all**
  the others selected to cover the component by a matching.

Thus on 29 rays any exception to having two shared rays of degree
at least five requires an odd cycle of length at least five in
one of the exposed subgraphs. This necessary odd-cycle condition
also holds on 30 rays when every shared ray occurs just twice. The cases with nontrivial
odd components and the equality case at higher multiplicity remain
open here.

## 1. Why both graphs matter

A shared ray other than h has exactly two bases, with no neighbours
outside its mates in those bases. Call it ordinary. The graph G is
simple with maximum degree three and girth at least five as in 041.
Marked vertices have degree at most two and are at distance at least
four from one another. Indeed they cannot share an ordinary ray.
At distance two the ordinary edge rays would be perpendicular in
the plane of the mates of h. Their base in the middle must then
contain h, which is impossible. At distance three the middle edge
ray would be the unique common perpendicular h of the outer two.

Here are details connecting the decomposition of §1 of 041 to exposed
vertices. Start with the set S there and the odd factor-critical
components of G−S. Make a bipartite graph between S and those
components. If a nonempty W in S has exactly |W| neighbouring
components, set aside W and those neighbours and repeat on the
remainder. At each step a matching covering the left side exists,
since it did before and W must consume all its neighbours. Each
group set aside admits a perfect matching of its original vertices,
by the matching to the components and the factor-critical property.
There are no edges from these vertices to components still retained.

Let A be the remaining left side and D the union of the retained
components. Every nonempty subset of A now has strictly more
neighbouring components than its size. Any particular component
can therefore be missed by a matching covering A. Within this
component any specified vertex can be left exposed. Such matchings
are maximum, since at least

    number of retained components − |A|

vertices must be left unmatched. Each retained odd component
needs an edge to A to be covered completely. Equality in the bound
requires that all vertices outside D be matched. Thus D is exactly
the set of exposed vertices, and it induces the retained odd
factor-critical components.

Apply this argument first to G, with h assigned zero. In each
component of D choose one boundary ray as in §2 of 041, forbidding h.
Different components share no allowed ray. A colouring is possible
exactly when the choices can be made pairwise nonorthogonal. In
fact their ordinary edges into A give a partial matching. Extend
it to cover A while keeping the matched components covered, using
§1 of 041. Perfect matchings then cover each retained component
after one deletion and cover the groups set aside. All replacement
choices are ordinary rays with no outside neighbours.

The same argument on G′ tests h = 1. Drop the marked bases and
forbid every neighbour of h. Any ordinary edge surviving in G′ is
usable since its two bases avoid h and it has no further neighbours.
An edge from a remaining base to a dropped base gives a forbidden
boundary ray in this reduction.

In each case failure persists even if all bases outside the exposed
set are dropped, keeping the rays and orthogonalities. Indeed the
necessity of an independent boundary choice for every retained
component uses only its own bases. Minimality of the original list
now proves the first assertion. A marked base cannot matter when
h = 1, and an unmarked base outside both exposed sets could be
deleted while preserving failure for both values of h.

In particular any unmarked vertex has degree zero or at least two
in G. A direct proof is useful. Suppose a leaf B shares ordinary
ray x with C. Delete C and take a colouring. If C is empty, replace
the selected ray of B by x. The removed ray is private since B is
unmarked and has degree one. The new ray has no conflict, giving
the forbidden colouring.

## 2. When both exposed sets are independent

A nontrivial factor-critical component contains an odd cycle. In
fact an odd connected bipartite graph on at least three vertices
cannot have a perfect matching after deletion of a vertex from
its smaller part. Thus the present hypothesis holds if G is
bipartite.

Call an isolated unmarked vertex a loose base, and let l count
them. Let b count the isolated marked vertices. Every isolated
vertex in G′ is loose, since an unmarked vertex has at most one
marked neighbour and cannot have degree one in G.

Partition the nonisolated vertices as follows. Put in Y the
exposed nonisolated vertices of G′. Put all other nonisolated
vertices in X, including all nonisolated marked vertices.
Each X is exposed in G by §1. Both X and Y are independent, and
every nonisolated vertex has a neighbour in the other set.
Consequently no vertex of Y is exposed in G. The exposed sets of
G and G′ are now completely determined.

For each nontrivial component, let a count its marked vertices,
x its unmarked vertices in X and y its vertices in Y. The strict
matching inequalities of §1 give

    x < y < x+a.                                               (1)

Indeed in G all of Y must be matched into X while any one X may be
left out. In G′ all x unmarked vertices of X must be matched into
Y while any one Y may be left out. A nontrivial component contains
both unmarked sides, since G′ has no new isolated vertices.
Write δ = x+a−y, g = y−x. Thus δ,g ≥ 1 and a = δ+g.

The h = 1 obstruction already occurs on the l loose bases and the
bases of Y. By [025b](../cap-cover/025b-seven-cannot-cover.md)
their number c is at least eight. These bases are disjoint, since
they are unmarked and independent in G. They use 3c rays.

If there are no nontrivial components, there are t marked bases
and l = c loose bases. By
[036](../frame-average/036-ten-bases-always-colour.md) we have
t+l ≥ 11. The number of rays is then at least
1+2t+3l ≥ 1+22+8 = 31, impossible.

## 3. Subtracting the frame equations

Consider a nontrivial component. Let P and Q be the private rays
in X and Y respectively. Use unit representatives and write
R_v = vvᵀ. Sum the identities of the bases in X and subtract those
in Y. Each ordinary ray cancels, leaving

    Σ_{p in P} R_p − Σ_{q in Q} R_q = δ I − a R_h.              (2)

The entry along h gives

    Σ_Q |h·q|² = g + Σ_P |h·p|².

In particular Q is nonempty. Every q is distinct from h, so the
trace on the plane perpendicular to h gives a strict bound

    |P| ≥ Σ_P (1−|h·p|²) = 2δ + Σ_Q (1−|h·q|²) > 2δ.         (3)

The private rays of X and of the b isolated marked bases lie
outside the 3c rays counted above. There is also h itself. Hence

    30 ≥ 1 + 3c + 2b + Σ_components (2δ+1).                    (4)

There can be only one nontrivial component. Also c = 8, since
one such component requires at least three rays outside h and
the 3c rays.

If δ = 1 and b = 0, select any private p of X. By exposure leave
its base unmatched while matching every other vertex of the
component. Choose the ordinary rays of this matching. By 025b the
l = 8−y ≤ 6 loose bases admit a colouring with p selected. Set
h = 0. No selected ordinary ray can have any other conflict.
This gives a colouring, so δ+b ≥ 2.

Thus equality is necessary in (4), proving the 30-ray bound.
There is one nontrivial component with δ+b = 2, and t = a+b = g+2
is at least three. In particular

    |P|+2b = 5,          |Q| = |P|+a−3δ = t−1 = g+1.

The second equality follows from the trace of (2). The entry
along h now gives

    Σ_Q (1−|h·q|²) + Σ_P |h·p|² = 1.                          (5)

All q are active, since |Q| ≥ 2 and each summand from Q is
positive. If |Q| ≥ 3 any two of their squared cosines to h sum
to more than one, hence the two rays are nonorthogonal.

## 4. A matching for each omission

Each q lies at a different vertex of Y, since unmarked vertices
of G have degree at least two when nonisolated. Give each ordinary
edge the weight |h·v|² of its ray v. At the vertices of Y without
a q these sum to one. At those with a q the sum is strictly positive,
since |h·q| < 1. All edges to marked vertices have weight zero.
At every unmarked vertex in X the sum of edge weights is at most
one.

Take all the vertices of Y without a q and one further vertex
corresponding to the omitted q. They number y−|Q|+1 = x. They can
be matched to the x unmarked vertices of X. Indeed any subset of
size k sends strictly more than k−1 weight to its neighbours, so
has at least k neighbours. Use Hall's theorem.

Select these matching rays, h and the nonomitted members of Q.
All required bases outside the loose ones are covered. No ordinary
selection can conflict. The chosen members of Q are independent,
including when |Q| = 2 since just one is chosen. This proves the
matching assertion.

In particular a counterexample at equality would have to forbid
every colouring of the loose bases with h and all but one member
of Q selected, for **every** possible omission. There are also
the following restrictions on the size of that residual problem.

* If b = 0 there are t marked vertices in the component. Each has
  a neighbour in Y and no two can have the same neighbour. Thus
  l = 8−y ≤ 8−t.
* If b = 1 then δ = 1. A marked vertex with just one neighbour
  would have a horizontal private ray p. Leave that vertex exposed
  and use p as above with 025b on the loose bases and the one
  isolated marked base, at most seven together. This time p forces
  h = 0 in that last base. Hence each nonisolated marked vertex
  has two neighbours. Thus y ≥ 2(t−1), giving l ≤ 10−2t.

Finally **l ≥ 3**. For a fixed omission every loose base has an
available choice. Indeed each q forbids at most one ray of the
base, and its squared cosine to h is at most 1−|h·q|². The sum of
these upper bounds over the nonomitted q is strictly less than
one by (5), and a neighbour of h has weight zero.

Two loose bases have at most one perpendicular pair across them
by uniqueness of the common perpendicular. If both bases together
fail for every omission, this same pair must be forced at both ends
every time. In each base every active alternative to the forced ray
is therefore forbidden by at least **two** q. Counting weights with
multiplicity, all these alternatives in one base have total weight
at most half the sum in (5) over Q, hence at most 1/2. The two
forced rays are perpendicular, so each must have weight exactly
1/2 and equality holds in both counts. In particular every q forbids
an alternative of weight exactly 1−|h·q|² in each base. But that
alternative must be the projection of h onto q's perpendicular
plane, unique since q differs from h. The bases are disjoint, a
contradiction.

Thus the residual cases have 3 ≤ t ≤ 5, with at most five loose
bases. When b = 1 necessarily t = 3 and at most four are loose.
These bounds use no small-order ray enumeration.
