# A quartic obstruction from the four diagonals

Let four rays be the long diagonals of a cube. Suppose each
occurs in at least three required bases of a family of distinct
real rays in dimension three. Impose every perpendicular pair.

**Theorem, partly computer-assisted.** On at most **33 covered
rays**, uncolourability implies **quartic rank ten**.
There is no restriction on the other rays or on the number
of required bases. The only computation is a small graph lemma
through eleven vertices in §4.

By [101h](101h-high-rays-force-factors.md), rank loss would
require every listed basis B to satisfy

    Σ_{u in B} H(u) = 4/3,          H(x,y,z) = x⁴+y⁴+z⁴           (1)

on unit representatives in the cube coordinates. We will
select the four diagonals and extend. The key is that after
deleting their perpendiculars, the residual two-ray requirements
are **disjoint pairs**. This matching property uses just (1),
even if none of the diagonals were required rays.

## 1. Removing blocked rays

Write D for the four diagonals, represented by the vectors
(±1,±1,±1)/√3 with an even number of minus signs. They are
mutually nonperpendicular. Call a ray blocked if perpendicular
to some member of D. The identity

    ∏_{d in D} (d·u) = (2H(u)−1)/9

on unit vectors shows this means H(u) = 1/2. Also H ≥ 1/3
with equality precisely on D. Every basis through a diagonal
satisfies (1).

Select all of D. Every remaining required basis contains at
most one blocked slot. Indeed with two the third would be a
diagonal. Thus we need to hit full triples and pairs of
available rays. Here a pair consists of the two remaining
rays u,v in a basis u,v,h with h blocked. Its members have

    1/3 < H(u), H(v) < 1/2,       H(u)+H(v) = 5/6.             (2)

The full graph of perpendicularities on available rays has no
triangle through the pair edge, since only h could complete it.

## 2. A quadratic at a pair endpoint

Suppose d in D blocks h. In the plane of u,v choose a unit
w perpendicular to d and signs so that

    u = t d + r w,         v = r d − t w,        t²+r² = 1.

Both t and r are nonzero or the basis would contain d.
Set η = Σᵢ dᵢ wᵢ³, where the subscript indexes coordinates.
Using H(d) = 1/3 and H(w) = 1/2 expand

    H(u) = t⁴/3 + 2t²r² + 4tr³η + r⁴/2.

Add its counterpart for v and use (2). This yields

    (7/3)t²r² + 4tr(r²−t²)η = 0.                              (3)

In particular r² ≠ t². Substitution for η in H(u) gives,
with k = (u·d)² = t²,

    9k² + (12H(u)−14)k + 3−6H(u) = 0.                         (4)

We claim that **at most one d in D** can satisfy (4) for a
unit u with 1/3 < H(u) < 1/2. Suppose two do. By cube
symmetry take the diagonals (1,1,1) and (1,−1,−1) up to
normalization. Put u = (x,y,z), A = x² and H = H(u).
Our two values of k are

    k₁ = (x+y+z)²/3,      k₂ = (x−y−z)²/3.

If equal, then y = −z since x = 0 would imply H ≥ 1/2.
Substitute k = A/3 and H = A² + (1−A)²/2 in (4). The
left side becomes 2A(3A−5)(3A−1)/3. Only A = 1/3 is
possible, giving H = 1/3.

If different, their product is (1−2H)/3. Put

    U = (2A−1−2yz)/3,        V = (2A−1+2yz)/3.

Then U² = k₁k₂ and UV = (2H−1)/9 by §1. Hence U = −3V,
or yz = 1−2A. Also the sum of the two roots gives

    (2/3)(1+2yz) = (14−12H)/9,       H = 2/3−yz.

Using H = A² + (1−A)² − 2y²z² gives 6(A−1/3)² = 0.
Again H = 1/3, a contradiction.

Thus u determines d. The blocked ray h must be the common
perpendicular of u,d and v is then fixed. This proves that
the residual pairs form a matching.

## 3. Which blocked rays can occur at a residual pair?

First, each blocked ray h can supply **at most one** residual
pair. Indeed every basis through a diagonal perpendicular to h
and containing h satisfies (1). There are at most two bases
through h satisfying (1), by the frequency-four argument of
[101h §1](101h-high-rays-force-factors.md#1-restricting-to-a-pencil).
To see that the whole pencil cannot satisfy (1), use
P(X) = ∏_{d in D}(d·X). Its basis sum is constant exactly
when the sum of H is constant. Vanishing frequency four in
the pencil would require divisibility of P by h·X modulo
the squared norm. This would make h a diagonal by primeness,
impossible. In particular a common perpendicular of two
diagonals cannot supply any residual pair.

There is a second exclusion. Suppose h₀ is a common
perpendicular of two diagonals, one of them d. In the
basis d,h₀,h₁ the other blocked ray h₁ cannot supply
a residual pair either. Indeed in (3) for h = h₁ we
may use d as the blocking diagonal and w = h₀. A common
perpendicular of two diagonals has one coordinate zero and
the other two equal in magnitude. Since d·w = 0 we have
η = 0, contradicting (3).

## 4. A graph lemma on available rays

Take any square-free graph, meaning no cycle of length four.
Require an independent set hitting a list of triangles and
p disjoint edges, with no triangle of the graph using any
of those p edges. If there is no solution and n is the
number of vertices covered by the list, then

* n ≥ 10,
* n = 11 requires p ≥ 2,
* n = 10 requires p ≥ 4. For p = 4 at least five of the
  six unordered pairs of required edges must have a graph
  edge between them.

For n ≤ 2 the assertion is immediate. The following small
verification covers the other orders in this lemma.
Run with standard Python 3.10 or later and assertions enabled,

    python3 check_diagonal_pairs.py

[The checker](check_diagonal_pairs.py) uses the generation idea
of [028b](../active-audit/028b-context-search-and-rigidity.md),
without any common-state test. Discard unused vertices and
require every triangle of the remaining graph. A witness to
uncolourability stays uncolourable. Start with the p disjoint
edges and n−2p isolated vertices. Insert triangles one at a
time, with all three corners at pairwise distance at least
four before insertion. A shorter old path would give a
shared edge or a four-cycle, and distinct triangles cannot
share an edge. Conversely a triangle inserted this way
creates no four-cycle or unintended triangle. Skip equal
keys, each a relabelling of the graph up to ordering of
components. The nontriangle edges recover the required
matching, so equal keys suffice even when p = 4.

For every covered graph reached in this way, list all its
independent transversals. Recurse on extra edges. Once again
the old distance must be at least four, since the triangles
are already complete. Every surviving transversal needs
an extra edge between two of its selected vertices. Branch
on one transversal with the fewest such possible edges,
trying every one of them. A transversal with no such edge
rules out the branch. If no transversal survives the checker
raises an assertion. At n = 10 and p = 4 stop any branch
once fewer than two pairs of required edges lack a contact,
since further edges cannot restore the two missing contacts.

The output gives n, largest p tested (all smaller values
included), covered graphs before adding extra edges, and
visits in the extra-edge recursion.

    3 1 1 1
    4 2 2 3
    5 2 3 4
    6 3 7 20
    7 3 10 24
    8 4 23 379
    9 4 46 482
    10 4 106 1377
    11 1 34 330

## 5. Counting the stars

Let k count listed bases through D. By hypothesis k ≥ 12.
There are 2k mate occurrences in these bases. A mate can
appear twice only as the common perpendicular of two
diagonals, and never three times since any three diagonals
span. Let s ≤ 6 count the doubled mates. Thus at least

    4 + 2k − s

rays are used up by the stars, including the diagonals.
All their other rays are blocked. The residual problem
of §1 has n available rays occurring in its requirements,
so under the order bound

    10 ≤ n ≤ 33−4−2k+s ≤ 11

by §4 and uniqueness of the common perpendicular of two
distinct rays. This forces k = 12 and s ≥ 5.

Each doubled mate uses two different star bases. No such
bases are counted twice since the three common perpendiculars
at any one diagonal are pairwise nonperpendicular. For
example at (1,1,1) they are the three coordinate differences.
By §3 **both** mate slots of each of the 2s bases are
unusable as blockers for residual pairs.

If s = 6 this exhausts the star bases, so the p distinct
blockers cost p more rays. This would give n+p ≤ 11,
contradicting §4.

If s = 5 then n = 10 with room for no further rays. Only
two star bases can supply the blockers, so p ≤ 4. Hence
p = 4 and each supplies both blockers. But two perpendicular
blockers cannot have a contact between their residual pairs.
Indeed together with their diagonal d they make a basis.
A ray of each corresponding pair is perpendicular to its
own blocker, with nonzero component on d. The scalar product
between two such rays from the different pairs is exactly
the product of those two nonzero components.

This gives two missing contacts among the four required
edges, contradicting §4. The diagonal selection therefore
extends to a colouring, completing the proof.
