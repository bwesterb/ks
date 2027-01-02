# Two obstructions to an independent third through weight 21

Take distinct real rays in dimension three with positive integer
weights w. Write W for their sum, α for the largest total weight
of an independent set (no perpendicular pair), and τ(v) for the
number of **all geometric bases on the support** through v.

**Theorem, computer-assisted.** Suppose w(v) ≥ τ(v) for every v
and W ≤ 21. Then α ≥ ⌈W/3⌉ except for exactly two weighted
systems up to isometry. Both have W = 19, α = 6 and
w(v) = max(1, τ(v)). Each has five bases and four uncovered
rays. In both cases those four rays are mutually nonorthogonal.

* On 16 rays use the [073d](073d-six-among-sixteen.md)
  configuration, doubling its three coordinate axes.
* On 19 rays use the configuration below, with all weights one.
  Its five bases are disjoint. The squared cosines generate a
  degree-six field, a quadratic extension of ℚ(∛2).

Both have KS colourings. Their obstruction concerns weight alone.

**Why count slots this way?** For each unhit basis list its
available rays. A ray has weight equal to the number of lists
containing it. Every geometric basis consisting of available
rays is itself unhit, so w ≥ τ. An independent set of weight k
meets k lists. The inequality would fail without the hypothesis
on w already at weight 16.

## 1. The nineteen distinct rays

Put y = ∛2, h = 1+y, x = yh, z = √(h²+1).
Use the diagonal metric (x,y,1), or multiply the first two
coordinates in this table by √x and √y in a Euclidean frame.

    0    (0,0,1)              10   (0,1,0)
    1    (1,1,z)              11   (1,z−h,−y)
    2    (y²−z,−hz,yhz)       12   (z,−z,−y²)
    3    (1,−1,y)             13   (0,1,1)
    4    (1,0,h)              14   (0,1,−1)
    5    (1,0,0)              15   (1,−1,−y)
    6    (1,−h−z,y)           16   (−1,h,0)
    7    (y²+z,hz,yhz)        17   (1,0,−h)
    8    (1,h,0)              18   (1,1,y)
    9    (1,1,−y)

The bases are 0 5 10, 1 6 11, 2 7 12, 3 9 13, 14 15 18.
The uncovered rays are 4,8,16,17. There are 36 perpendicular
pairs. The two examples in the theorem have respectively 57
and 129 independent sets of weight six.

The coordinates show that all squared cosines belong to ℚ(z),
since

    z⁶−6z⁴−4 = 0,       y = (−z⁴+8z²−4)/6.

Conversely the squared cosine of 10 and 13 gives y/(1+y).
Writing c for squared cosine, c(13,1) gives

    (y+z)² / ((1+y)(x+y+z²)).

Thus z belongs to the field as well. To see the degree, the
field contains ℚ(y), so the only alternative to degree six is
degree three. Then the monic integral minimal polynomial
g(Z) = Z³+aZ²+bZ+c of z would satisfy

    Z⁶−6Z⁴−4 = −g(Z)g(−Z).

Indeed the two cubic factors must be distinct as c is nonzero.
Comparing coefficients gives c = ±2, b² = 2ac and 2b−a² = −6.
Now b is even and a² ≡ 2 modulo 4, impossible.

## 2. Reduction to a single weight

At W ≤ 16 use [073d](073d-six-among-sixteen.md). Its exception
has three axes in two bases each, so under our weight rule
even containing its sixteen distinct rays costs at least 19.
For W = 17 or 18 apply 073d to any sixteen copies.

Suppose W = 19 and α ≤ 6. The graph of all perpendicularities
has minimum degree at least three. Otherwise lower one copy of
a vertex v and one of each neighbour. There are at least sixteen
copies left. Any independent six would gain a unit by restoring
a lowered ray or by adjoining v. Thus any sixteen remaining
copies form the exception of 073d. The three other copies in
the original system must all go to its axes. This is impossible
since every ray in that graph has degree at least three.

For any vertex v write q(v) for the total weight of its
neighbours. Necessarily

    q(v) ≥ 2w(v)+1.

Indeed w(v) ≤ 6. Taking v leaves weight 19−w(v)−q(v) on its
non-neighbours. This smaller support inherits w ≥ τ. If
q(v) ≤ 2w(v), the bound through 18 supplies weight at least
7−w(v) there.

Neighbours of a ray form a matching with isolates, so q(v) ≤ 12
by splitting into two independent sets. In particular w(v) ≤ 5.

## 3. Enumerating from the non-neighbours

Choose X of maximum weight r, breaking ties by maximum degree.
Use d labels for its neighbours, with a pairs and d−2a singles.
Let H be the graph induced by the n other rays.
Two distinct rays have at most one common perpendicular. Thus
there is no four-cycle, and every vertex of H sees at most one
label. It has degree at least two in H. Every label has a
neighbour in H, so n ≥ 3.

* There are at most r pairs by the triangle constraint at X.
  Each label needs at least two neighbours in H, or one if
  paired. Hence n ≥ 2(d−a).
* The weight of H is at most 18−3r by the bound on q(X).
  Also n+d ≤ 19−r and a ≤ r, hence 3d ≤ 19+r and d ≤ 8.
* At r = 1 there are nineteen vertices, so maximum degree d
  is at least four by parity and at most six. Here n = 18−d
  is between 12 and 14. All degrees in H are at most d.
  At r ≥ 2 we have n ≤ 12.
* On H the maximum independent weight is at most 6−r.

Generate square-free graphs H of minimum degree two, allowing
disconnection. Discard graphs failing the necessary
[determinant signs](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md)
or [squared-cosine intervals](../squared_intervals.hpp) at
depth six. Try all weights from max(1,τ_H) to r leaving at
least 2r+1 units for the labels. For each subset of H compute
its independence number with these weights, by excluding one
vertex or taking it and removing its neighbours.

For each possible number of pairs, assign each label i a
weight in [1,r] and its set G_i of neighbours in H. The sets
are disjoint. Order by increasing bit mask within pairs,
then order pairs by the first mask, and order singles
separately. Check the following.

1. Cover every vertex of degree two in H. For r = 1 respect
   maximum degree d, including at the labels.
2. Two vertices in G_i cannot have a common neighbour in H.
   There is no edge between the two sets of a pair. These
   prevent the remaining four-cycles.
3. Respect q(v) ≥ 2w(v)+1 and the triangle counts. An edge
   inside G_i contributes one triangle at i and at its two
   endpoints. The only other new triangles come from pairs
   with X.
4. For every independent subset J of the assigned labels, the
   sum of its weights plus α on H outside the union of its
   G_i is at most six. This includes all independent sets
   avoiding X.

Use signs and then intervals at depth 16 on the resulting graph.
The table counts presentations, before identifying isomorphisms.

| Support | Presentations | Signs pass | Intervals pass |
|---:|---:|---:|---:|
| ≤12 | 0 | 0 | 0 |
| 13 | 2 | 2 | 2 |
| 14 | 28 | 5 | 0 |
| 15 | 900 | 44 | 0 |
| 16 | 2,662 | 537 | 3 |
| 17 | 10,200 | 861 | 0 |
| 18 | 61,829 | 6,092 | 0 |
| 19 | 165,612 | 51,073 | 75 |

## 4. Checking the endpoints exactly

The two presentations at 13 are Yu–Oh missing one perpendicular
pair of faces in the same coordinate plane. Two at 16 have
the same missing pair in the 073d configuration. All four force
that pair by [073 §3](073-seventeen-to-need-four.md), so cannot
be full graphs. The fifth presentation is the doubled-axes
example, forced up to isometry by 073d.

The remaining 75 presentations have six graph types, in the
order of [nineteen.txt](nineteen.txt). Each line gives the
weights and the 19 neighbour masks, least significant bit
first. Number types and vertices from zero.

| Type | Count | Seed a,b,c,d | Consequence |
|---:|---:|---|---|
| 0 | 20 | 5,0,14,2 | Extra edge 4,6 |
| 1 | 10 | 14,6,15,3 | Extra edge 4,8 |
| 2 | 13 | 3,14,8,18 | Collapse |
| 3 | 6 | 0,8,10,1 | Collapse |
| 4 | 18 | 5,10,13,1 | Example in §1 |
| 5 | 8 | 6,11,14,16 | Collapse |

Place a,b on the first two axes and c at (0,1,1) in a
diagonal metric (x,y,1), x,y positive. In types 2 and 5 put
d at (1,0,1). In the other types d is nonorthogonal to a,b,c.
Put it at (1,1,z), with y+z nonzero. These charts exhaust the
possibilities by rescaling the first and second axes, since
c is perpendicular to a and distinct from and nonorthogonal
to b. In particular **z = 0 is allowed**.

Recover each next ray from two known neighbours by taking
the cross product and applying the inverse metric. Removing
a polynomial common factor is valid because the cross product
of distinct known rays cannot vanish. Each further known
neighbour gives an equation. Discard multiplicities and
factors of fixed nonzero sign, then eliminate using a
lexicographic Gröbner basis. Enforce xy ≠ 0 and, where needed,
y+z ≠ 0 by adjoining an inverse for their product.

* Types 2 and 5 give x = y², (y−1)⁴(y+1)² = 0. Type 3 gives
  z = 1 and x = y = 1. In each case at least one pair of
  representatives has zero cross product.
* Types 0 and 1 give x,y as polynomials in z. In type 1
  discard z = 0 because it gives x = −1/2. Reduce the dot
  product of the pair in the table modulo the remaining
  univariate factor to obtain zero.
* In type 4 one can read the solution off the construction.
  The last contact at 14 gives x = y(y+1). The contact 6,11
  then gives z² = (y+1)²+1. The last contact at 7 reduces
  to 2y³(y+1)⁴(y³−2) = 0 with the primitive representatives
  from the program. This gives §1. Check all cross and dot
  products modulo the irreducible sextic. Changing the sign
  of z is reflection in the third coordinate combined with
  the permutation (2 7)(3 15)(4 17)(6 11)(9 18)(13 14).

## 5. Weights 20 and 21

Every maximum independent set in either example has weight
six. Together they cover every ray. Moreover **any additional
ray is compatible with some entire independent six**. To check
the last assertion, its old neighbours must have pairwise
disjoint old neighbourhoods, since two rays have at most one
common perpendicular. Try every subset with this property.
Some independent six avoids the subset in every case.

At W = 20 some ray has w > τ, since Στ is divisible by three.
Remove one copy and apply the result at 19. In an exception,
restoring a copy of an existing ray gives seven using coverage.
Restoring an absent ray gives seven by the additional-ray
property. At W = 21 a uniformly rotated open cap of radius
45 degrees, taken on lines, has mean weight
21(1−1/√2) > 6 and contains no perpendicular pair.

## 6. Consequence for repairs

This gives another proof of [090d](../matching-cuts/090d-five-blocked-slots.md).
Pad to eight bases with generic triples. With four or five
marked slots the available weight W is 20 or 19. In either
exception all five bases on the available rays must occur,
and the four uncovered rays need at least four more bases
since no two can share one. This requires at least nine bases.
Thus seven lists can be hit. With at most three marks, omit
a basis with a mark if necessary and prescribe a common
perpendicular to the remaining marks at one, using
[027c](../zero-arcs/027c-nine-required.md).

For **nine** bases with five marks a failure would require
q(v) ≥ 2w(v)+1 at every available ray. Selecting v removes
w(v) bases. The count of marked slots still to deal with
becomes exactly 5−2w(v)+q(v), by counting the remaining
available slots. At most five would allow 090d to finish.
This is a necessary condition at nine, leaving the repair
question there open.

## 7. Replay

Use nauty geng, C++20 and Python with SymPy. Run from this
directory. [nineteen.cpp](nineteen.cpp) generates the table in
§3. [nineteen.py](nineteen.py) checks the endpoints, compares
all outputs by explicit isomorphisms and checks the independent
sets and extra-ray property. Omitting its flag checks just the
stored examples and the endpoint algebra.

    set -eo pipefail
    work=$(mktemp -d "$HOME/tmp/nineteen.XXXXXX")
    c++ -std=c++20 -O3 -I.. nineteen.cpp -o "$work/check"
    {
        for n in {3..12}
        do
            geng -qfd2 "$n"
        done
        geng -qfd2D5 13
        geng -qfd2D4 14
    } | "$work/check" > "$work/log"
    python3 -B nineteen.py --compare < "$work/log"

The comparison counts are 2, 2, 1, 20, 10, 13, 6, 18, 8.
A replay can also feed each n separately to the compiled
program, concatenate the output rows and sum its counters.
