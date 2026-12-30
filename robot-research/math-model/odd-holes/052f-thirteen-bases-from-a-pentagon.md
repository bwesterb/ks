# Two disjoint odd holes from a pentagon at thirteen bases

**Theorem, computer-assisted.** Suppose n ≥ 29 distinct real rays
in dimension three are covered by exactly thirteen bases and form
an uncolourable system. Count every orthogonal pair and every
orthogonal triple. **If a pentagon exists, there are two
vertex-disjoint odd holes, one of them a pentagon.** The proof does
not require criticality or flatness.

This extends the twelve-base implication of
[052d](052d-two-holes-from-a-pentagon.md) to another base count.
It does not establish existence of the initial pentagon. We add
a projection inequality for one prescribed vertex and count how
many neighbours of a pentagon can fit into the remaining bases.
The [checker](pentagon_thirteen.py) uses small tables at the five
vertices. There is no graph generation or coordinate search.

## 1. A complementary projection inequality

Assume a pentagon C meets every odd hole. Number its vertices
x₀,…,x₄ cyclically and use unit representatives. Use the notation
of 052d. In particular

    tᵢ = (xᵢ₋₁·xᵢ₊₁)²,             0 < tᵢ < 1.

Fix x = xᵢ and either cyclic orientation. In that orientation
write the cycle as x,y,j,z,v. Write r(u) for the number of bases
through u. Suppose **j is private**, meaning r(j) = 1.

Use (1) of 052d with the single prescription x. The contributions
at the two opposite rays are (p·j)² and r(z)(p·z)². All the
remaining contributions are at neighbours of x. Their total
coefficient is κᵢ. Indeed each cyclic neighbour counts once for
each of its bases avoiding x and each outside blocker counts
once. For p = y the contributions of these neighbours sum to
κᵢ−K(x,y), by the definition of K in 052d. Hence for
p = αx+βy, allowing arbitrary length by homogeneity,

    α²+β² ≤ (p·j)² + r(z)(p·z)² + β²(κᵢ−K(x,y)).

Use subscripts y,j on t for the corresponding cycle positions.
Since j ⟂ y, we have (p·j)² = α² t_y. Since z ⟂ j, the component
of z along y has squared length t_j and its component along x
has squared length (1−t_y)(1−t_j). Absorb signs into α,β and set
α′ = α√(1−t_y). We get

    α′²+β² ≤ r(z)(α′√(1−t_j)+β√t_j)² + β²(κᵢ−K(x,y)).

The coefficient of α′² on the right must strictly exceed one
since the mixed term is nonzero. Taking the determinant after
subtracting the left side gives

    r(z)−1−r(z)t_j > 0,
    K(x,y) ≤ κᵢ − (r(z)−1)/(r(z)−1−r(z)t_j).                     (1)

This controls the same directional K as the two-prescription
inequality of 052d. For example, a private j followed by a
multiplicity-two z forces t_j < 1/2.

## 2. The two directions at a vertex

Recall that eᵢ indicates xᵢxᵢ₊₁ lies in a base, and aᵢ indicates
that its third member exists and is shared, meaning multiplicity
at least two. Write Fᵢ for the outside rays adjacent only to xᵢ
among the five and occurring in a base avoiding xᵢ. Set

    fᵢ = |Fᵢ|,      bᵢ = rᵢ₋₁+rᵢ₊₁−eᵢ₋₁−eᵢ,       sᵢ = aᵢ₋₁+aᵢ,
    κᵢ = bᵢ+sᵢ+fᵢ,          hᵢ = rᵢ−eᵢ₋₁−eᵢ.

There are hᵢ bases meeting C only at xᵢ. Let uᵢ count those
having both remaining members in Fᵢ. Each such pair contributes
exactly one to each K, by orthogonality in xᵢ⊥. As in (5) of
052d, call the edge to y near, the other far and put m equal
to the multiplicity across the far edge less e_far. Then

    K(xᵢ,y) ≤ fᵢ−uᵢ + a_near + m + (a_far−m)tᵢ.                  (2)

The sum of the two K values at xᵢ has an additional bound

    K(xᵢ,xᵢ₋₁)+K(xᵢ,xᵢ₊₁)
       ≤ κᵢ + (sᵢ−bᵢ)tᵢ + (fᵢ−2uᵢ)√tᵢ.                           (3)

Indeed the cyclic neighbours contribute bᵢ(1−tᵢ) together. The
shared edge completions contribute sᵢ(1+tᵢ). Each unpaired
member of Fᵢ contributes at most 1+√tᵢ by the two eigenvalues
in xᵢ⊥ as in 052d. For checking use √t ≤ 3/10 + 5t/6, the
tangent at t = 9/25. Both (2) and (3) remain valid after
decreasing uᵢ, in particular on taking all uᵢ = 0.

## 3. Counting contacts with the other bases

Suppose now that at least one pentagon exists **and every pentagon
meets every odd hole**. Each has at most two private vertices,
which cannot be adjacent by 052d §1. The first stage of §4 proves
the following two statements under this hypothesis, without using
the new count below.

* No pentagon has two private vertices.
* In any pentagon with one private vertex, each of the three
  edges between shared vertices belongs to a base.

Take C with **as many private vertices as possible**. Thus it has
zero or one, and in the former case every pentagon is all shared.
Write

    H = 3T−29−Σᵢ(rᵢ−1),      D = T−Σᵢ rᵢ+Σᵢ eᵢ,
    A = Σᵢ aᵢ,                F = Σᵢ fᵢ.

There are at most H shared rays off C by counting occurrences
after the first at every ray, and exactly D bases disjoint from C.
Partition the F rays counted in the Fᵢ into three classes.

* M rays share a base with their neighbour on C. They occur in
  another base by definition of Fᵢ, so they are shared.
* P rays are private and the contact with C is outside the bases.
* Q rays are shared and the contact with C is outside the bases.

Thus F = M+P+Q and A+M+Q ≤ H. The M rays satisfy

    M ≤ M* = min(H−A, Σᵢ min(fᵢ,hᵢ+uᵢ)).                         (4)

Each of the hᵢ bases accounts for at most one such ray except
that a base counted in uᵢ accounts for two.

Consider two members of a base disjoint from C, both adjacent
to C. Their sets of neighbours on C must be disjoint, or their
common neighbour would be in the base. Nor can their neighbours
be consecutive across the two sets, by exclusion of four-cycles.
In particular at most two members of this base can be adjacent
to C, since a pentagon has independence number two. If one
member completes an edge of C, another can touch only the single
opposite vertex. Two distinct edge completions cannot share a
disjoint base. Each shared completion occurs in at least one
disjoint base. Indeed the only two neighbours it has on C
are the endpoints of its edge, and each pair belongs to just one
base. Thus if B counts disjoint bases containing these completions,
then B ≥ A. In particular A ≤ D, independently of the two
first-stage statements.

Each of the P rays occurs in its own disjoint base by 052d §4.
None of these bases can contain an edge completion. Otherwise
joining the private ray to the opposite vertex and using either
two-edge path on C to a completed endpoint gives a pentagon.
If C has a private vertex, one of these two pentagons contains
it as well, impossible. If C has none, either new pentagon
violates maximality.

None of the P bases can contain a Q ray either. The two contacts
would have neighbours at distance two on C. The intervening path
on C gives a pentagon containing the private ray. By maximality
and the first-stage statements, all other vertices of this
pentagon must be shared, and every edge between them must belong
to a base. The Q contact violates this.

Each Q ray occurs in at least two disjoint bases. Of the B bases
at most one can contain this particular ray. Its neighbour on C
determines the only possible completed edge, and the Q ray with
that completion determines the base. Each of the B bases also
accounts for at most one Q ray. We obtain

    2Q ≤ 2(D−P−B)+min(B,Q) ≤ 2(D−P−A)+min(A,Q).

Hence the necessary test

    2(F−M*) ≤ 2(D−A)+min(A,H−A−M*).                              (5)

Indeed substitute F−M = P+Q and use Q ≤ H−A−M. Moving 2M to
the right gives a nondecreasing function of M, so (4) applies.

## 4. Checking the inequalities

Run with standard Python and assertions enabled.

    python3 -B pentagon_thirteen.py
    0 75267 1988 0
    1 45415 283 8
    2 16961 0 0

The first column gives the number of private vertices. Here are
the details of the stages and the other columns.

1. Enumerate the five multiplicities from 1 to 4, using
   [027c](../zero-arcs/027c-nine-required.md), up to rotation
   and reversal. Omit adjacent private rays. For each choice of
   e and a with a ≤ e, loop over κ in the ranges of 052d §2.
   As in 052d §4 apply (6), (9), (10) of that note, with H
   as above. Also require A ≤ D as proved before (5).
   Column two counts these rows.
2. Apply the projection tests below with u = 0. Column three
   counts the remaining rows. Verify on all these rows that the
   two statements at the start of §3 hold. With a single private
   vertex it has index 0 in the chosen ordering.
3. For each remaining row consider C maximal as in §3. Loop over
   0 ≤ uᵢ ≤ min(hᵢ,⌊fᵢ/2⌋) and apply (5). Column four counts
   these remaining choices of row and u. All eight fail the
   projection tests with the specified u.

For the projection tests keep intervals for tᵢ initially [0,1],
and upper bounds on K(xᵢ,y) initially κᵢ. Repeat sixteen times.

* Reduce the K bounds using (1) and (2) evaluated at the more
  permissive endpoints. The subtracted fraction in (1) increases
  with t_j. Reject any nonpositive denominator there, and any
  upper bound on K of one or less.
* Use (3) and (4) of 052d to tighten the t intervals as in that
  note. Reject empty intervals.
* For consecutive vertices x,y,j put Y equal to the current
  upper bound on K(j,y), and L equal to the lower bound on t_y.
  By the two-prescription inequality (3) of 052d,

      K(x,y) ≥ (Y−1)/(Y−1−LY).

  Reject if the denominator is nonpositive. Otherwise subtract
  this lower bound from the affine upper bound of (3) here to
  improve the upper bound on the other K at x.

The scale is 1,000,000 throughout, rounding lower bounds down
and upper bounds up by integer division. The script uses k for
κ and pairs for u. No uncolourable system with a pentagon and
the stated parameters can have every pentagon meeting every odd
hole. This proves the claimed packing.
