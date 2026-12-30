# Seven starting rays beyond any frame

**Theorem.** Take any base B of a ray-critical real KS system of
order at most 30. Seven further rays suffice to generate every
remaining ray by taking common perpendiculars. All seven or fewer
can be chosen with no zero coordinate in B. There is no restriction
on the number of bases through a ray.

The instructions may use **any** orthogonal pair in the system.
[033b](../frame-skeleton/033b-few-starting-rays.md) gives a bound
with less information, using the bases and the contacts with B.
Our result bounds the continuous input by fourteen real parameters
after rotation. It gives no estimate of the number of possible
discrete instructions.

## One starting ray gives at least three rays

Here is a general graph lemma. Suppose G is connected, every vertex
is in a triangle, and the minimum degree is at least three. Start
with any nonempty known set. Close it by repeatedly including a
vertex with two known neighbours. If the closed set S is proper,
choose an edge zx with z in S and x outside, and a triangle at x.

* If both other vertices y,w of the triangle are outside S, add y
  as a starting vertex. Recover x from z,y and then w from x,y.
* Otherwise the only known vertex of the triangle is z, since x
  has at most one known neighbour. Write the triangle as z,x,y.
  Take any neighbour w of x different from z,y. Such a neighbour
  exists and lies outside S. Add w as a starting vertex. Recover
  x from z,w and then y from x,z.

Close again after each step. Each new starting vertex thus adds
at least three vertices, counting itself. Starting with B costs at
most **floor((n−3)/3)** further vertices. In particular eight on
29 rays and nine on 30 suffice over **both ℝ and ℂ**.

For the application take the graph of all orthogonal pairs. A
ray-critical system is connected because colourings on different
components combine. A ray in no required base could be restored at
zero, and a ray in a base with just its two mates as neighbours
could be restored at one exactly when neither mate was selected.
So the graph hypotheses hold. In dimension three the common
perpendicular of any two distinct rays is unique. This justifies
every closure step and forbids a 4-cycle, even with chords.

If a chosen starting ray h lies in a coordinate plane, its axis is
known. By [033](../frame-skeleton/033-frame-forest.md#getting-rid-of-the-planes)
it has an interior neighbour v. The latter must be unknown by
closure. Start with v instead, then recover h from v and the axis.
This only enlarges the closure.

We count all geometric pairs and bases below. For a minimum-order
system with partially listed constraints we can add them first,
since a smaller uncolourable subsystem would violate minimal order.
More generally, if the original list is ray-critical, the graph
hypotheses above already hold, and adding constraints preserves
uncolourability. We use no statement that criticality itself is
preserved under this addition.

## What eight starts would imply

If n ≤ 26 we are done. Otherwise suppose the procedure uses s ≥ 8
starting rays. The initial base is already closed by the absence of
a 4-cycle. Partition its complement into s blocks, one per step,
including all rays recovered before the next start. A block has
size d ≥ 3 and the sum of d−3 is n−3−3s ≤ 3. Thus d ≤ 6.

The maximum number f(d) of internal edges in a square-free graph
has the following small values. Here square-free excludes all
4-cycles, including ones with chords.

| d | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| f(d) | 0 | 0 | 1 | 3 | 4 | 6 | 7 |

For four vertices, five edges already contain a 4-cycle. For five
or six vertices there is a vertex of degree at most two, by counting
the two-edge paths with distinct unordered endpoint pairs. Hence at
most six edges on five vertices. At equality deleting a vertex of
degree two leaves a triangle with a pendant edge. The two neighbours
of the deleted vertex cannot have a common neighbour. The only choice
is the endpoints of the pendant edge, giving two triangles sharing a
vertex. Now every pair has a common neighbour, so a sixth vertex can
have at most one neighbour there. This rules out eight edges on six
vertices.

Every new vertex has at most one neighbour in the preceding closed
set. No new base can use two earlier vertices. Write a for the number
of bases within the block, b for those completed by a pair of its
vertices and one earlier vertex. Those b pairs form a matching,
since a shared endpoint would have two earlier neighbours or two
different completions of the same pair. Thus

    3a + b ≤ f(d),    b ≤ floor(d/2).

For d = 3,4,5,6 the number a+b is at most 1,2,3,4 respectively.
Counting each base when it becomes complete gives

    T ≤ 1 + Σ(d−2) = n−2−2s ≤ n−18.

The total number M of orthogonal pairs satisfies

    M ≤ 3 + Σ(d + f(d)) ≤ 2n−3 + floor((n−27)/2).

Indeed f(d)−d ≤ floor((d−3)/2) in the table. The first 3 counts
the pairs in B. These two inequalities require no angle estimates.

## A charge that allows arbitrary multiplicity

The next step uses real directions. Let k be the multiplicity of a
ray, m its number of extra neighbours outside bases and z the number
of its shared mates if it is shared itself, zero otherwise.
A shared ray has k ≥ 2. Put

    w = Σ(k−1) = 3T−n,    W = Σz/2,    E = M−3T.

Here W counts pairs of shared rays in a common base. The number of
shared rays is at most w. Under the supposition above we have
w ≤ 6. Hence W ≤ f(w) and k ≤ 7.

For A = 0.0155524 the following necessary inequality holds
whenever all k ≤ 7.

    1 ≤ A (2E + 2W + 1.03 w).                          (1)

As in [019](../four-bases/019-no-four.md), take a uniform real unit
direction. Select every shared ray winning by absolute projection
in any incident base, then the private winners in the bases still
uncovered. Ties have measure zero. A selected conflict in a base
can only be between shared rays. Charge the weaker endpoint of a
selected conflict, which always exists by uncolourability. The
charged ray won some base but lost to one of q = m+z blockers.

A private ray costs at most mA by the one-blocker bound in
[011](../twelve-bases/011-bowtie-bound.md). For a shared ray use the
simple circle bound in 019. In the notation of 011 this gives

    G(u) = (4/π) asin(sin(πu/4)/√2),
    F(k,q) = ((2k+q) G(2k/(2k+q)) − 2k G(1))/2
           ≤ A (q + 1.03 (k−1)).

For the last inequality [check.py](check.py) checks 2 ≤ k ≤ 7,
0 ≤ q ≤ 2k by directed arithmetic. For larger q, concavity in q
and F(k,0) = 0 give F(k,q)/q ≤ F(k,2k)/(2k) = G(1/2)−G(1)/2 < A.
Concavity follows from the perspective of concave G. Sum the
charges and use Σm = 2E to get (1).

## Contradiction

The table gives the largest possible right side of (1) before
multiplying by A, using the bounds on M and W. The only values of T
to try satisfy ceil(n/3) ≤ T ≤ n−18.

| n | T range | M at most | Maximum of 2E + 2W + 1.03 w |
|---:|---:|---:|---:|
| 27 | 9 | 51 | 48 |
| 28 | 10 | 53 | 50.06 |
| 29 | 10–11 | 56 | 58.12 |
| 30 | 10–12 | 58 | 64.18 |

Even 64.18 A is below one. This rules out eight starts. The proof
uses no census of KS candidates or library of forbidden graphs.
