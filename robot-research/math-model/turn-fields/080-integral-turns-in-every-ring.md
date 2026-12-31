# Two separated integral turns in every ring of frames

Take n distinct real rays in three dimensions. As in
[060](../holonomy/060-frame-rings.md), form one frame per
orthogonal triple and one per remaining perpendicular pair,
adding a dummy third slot to each pair. Write T,E for the two
counts. Use the bipartite graph of original rays and frames.
A **ring** is a simple cycle in this graph. In particular at
each frame it changes pivot. A triangle of consecutive pivots
would have to use its one frame three times. Four pivots
would give a square of rays. A ring has at least five turns.

At a pivot x a **turn** is an unordered pair of incident frames.
Use the shorter rotation about x between them, of angle θ in
(0,π/4]. The tests below are unchanged on replacing θ by any
±θ + kπ/2. For instance one can use the angle between a real
neighbour in the first frame and one in the second.

Use any valuation, with valuation ring O, on a field containing
the unit coordinates. A turn is **integral** if cos θ belongs to O.
This is equivalent to sin θ belonging to O, or to the squared
cosine belonging to O. The terminology refers to this place.

**Theorem, by hand.**

* Every ring has **two nonconsecutive integral turns**.
* If the family is KS, there are at least **2T + E − n + 3**
  different integral turns. In fact that many can be taken
  without cycles in the comparisons made at any single pivot.
  Some basis has **two different pivots** with integral turns.
* At any place over 2, **every integral turn is an irrational
  multiple of π**. So the preceding counts hold for those turns.
  [080b](080b-transcendental-turns.md) strengthens this last
  statement about the counts using an external theorem.

These bounds complement [069](../valuations/069-monsky-at-the-angles.md).
That note forces denominators or large residues. Here every
closed ring needs places along the ring with **no** denominator,
for the very same valuation.

## 1. Why a chain of denominators cannot close

Choose an ordered orthonormal basis with signs in each frame.
A transition matrix between consecutive frames is a signed
permutation of a one by one unit and a two by two orthogonal
block with entries ±cos θ, ±sin θ. Its rows are indexed by
the first frame and columns by the second.

If the transition is nonintegral, the two trigonometric
entries have equal negative valuation, by cos² θ + sin² θ = 1.
Divide the matrix by cos θ and reduce. The result is a
rank-one matrix. Its two factors each have precisely two
nonzero entries, at the slots other than the pivot. Indeed
the unit at the pivot goes to zero and the determinant of
the remaining block also goes to zero.

In a chain of such turns changing pivot at every frame,
the two supports at an intermediate frame meet in **exactly
one** slot. Their pairing is nonzero, even in characteristic
two. Hence the rescaled product still has nonzero reduction.
The original product is nonintegral. In fact the minimum
valuation of its entries is the sum of those of the factors.

If a ring has no integral turns, this contradicts the identity
product. If its integral turns form a single nonempty run and
some other turns remain, the nonintegral chain is the inverse
of an integral orthogonal product. That too is impossible.
In particular one integral turn or two consecutive ones cannot
suffice. If every turn is integral the conclusion is immediate.

## 2. A forest, with a bound at each frame

Partition the incident frames at x by integral transitions.
This is an equivalence relation by multiplication and inversion
of integral orthogonal matrices. If there are kₓ incidences in
pₓ classes, set

    δₓ = kₓ − pₓ,             D = Σₓ δₓ.

Inside each class take a tree of comparisons. This gives D
distinct integral turns and has no cycles at any one pivot.

Keep **one incidence per class** at each x in the bipartite
graph, retaining all vertices. The resulting graph is a forest
by §1. If t counts its components, Euler's formula gives

    t = n + T + E − (3T + 2E − D),       D = 2T + E − n + t.     (1)

We claim that for every frame B, counting only its original rays,

    1 + Σ_{x in B} δₓ ≤ t.                                       (2)

To see this, put back each omitted incidence using a **new leaf**.
For an omitted edge xB add a new copy of x adjacent
only to B. The components are still trees. No tree can contain
two copies of the same ray, counting the original as one copy.
A shortest path with equal end labels would give a ring with
all internal turns nonintegral and at most one integral turn.

Thus the 1+δₓ copies of x occur in different trees. If x,y are
two original slots of B, their two lists of trees meet only
at the tree containing B. Indeed a path between x,y in a
second tree would close via B. Only the two consecutive turns
at x,y could be integral. This contradicts §1 and proves (2).

## 3. Where uncolourability enters

Give zero to every x with δₓ > 0. If every original basis
contains at most one of these rays, all frame constraints
still have at least two available slots, allowing the dummy
slot for an extra pair. The remaining incidence graph is a
forest, since every omitted incidence lost its ray. Include
each dummy as a fresh leaf.

Such constraints are satisfiable. Starting at a frame, choose
one available slot. At each subsequent frame only the parent
slot can already have a value. If it is one, assign the others
zero. If zero, choose one of the other slots. A component
without a frame is harmless.

Thus a KS family has a basis with at least two positive δₓ.
Now (2) gives t ≥ 3 and (1) gives the claimed count. No
criticality assumption or connectivity bound was needed.

For example, with twelve bases on 29 or 30 covered rays the
lower bound is **24 distinct integral turns**, using
[066f](../flat-cycles/066f-three-interior-edges.md) and
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md)
for E ≥ 26 and 27 respectively. If D = 24 at either order,
then t = 3. Summing (2) over the twelve bases gives

    24 ≥ Σₓ rₓ δₓ ≥ D = 24,

where rₓ is basis multiplicity. Thus every shared ray has
δₓ = 0, and every basis carries exactly two units of δ on
its private rays. Either one ray contributes both or two
rays each contribute one.

[080c](080c-leaves-of-three-trees.md) rules out this equality
case and proves **t ≥ 4**, with at least **25** comparisons.

## 4. At 2

Take any valuation extending the one at 2, extending it
further to include i = √−1 if necessary, as in 069 §1.
For an integral turn z = cos θ + i sin θ is a unit. Both
z²−1 and z²+1 belong to 2O by the double-angle formulas.
Thus z⁴ belongs to 1+4O.

The only root of unity in 1+4O is 1. If a ≠ 0 and
v(a) ≥ 2v(2), raising 1+a to any positive odd power gives
a difference from 1 of valuation v(a) by binomial expansion.
Squaring gives valuation v(a)+v(2), again finite. These two
facts exclude every positive finite order.

So a rational multiple of π here would give z⁴ = 1, which
identifies the two unordered frames. This proves §4. In
particular, **any family in which all turns are rational
multiples of π has a forest for its incidence graph**.
It even admits a proper three-colouring, by propagating the
three labels along that forest.


## 5. Values on three examples

Run `python3 -B count_turns.py` here for the examples of
[060c](../holonomy/060c-cycling-pentagons.md). The check uses
integer arithmetic, evaluating valuations of dot products
before normalization. In degree h = 2 or 3 the powers of the
h-th root of 2 through exponent h−1 have distinct valuations
modulo h when v(2) = h. Thus the lowest term gives the answer.

| Family | T | E | D | t | Integral turns | Number of rays by δ = 0,1,2,3 |
|:---|---:|---:|---:|---:|---:|:---|
| Conway–Kochen 31 | 17 | 20 | 39 | 16 | 55 | 8, 7, 16, 0 |
| Peres 33 | 16 | 24 | 30 | 7 | 45 | 18, 0, 15, 0 |
| Cubic 39 | 16 | 39 | 66 | 34 | 99 | 0, 18, 15, 6 |

The final two columns count different things. A single class
of three frames has three integral turns and contributes two
to D. The count uses comparisons between frames as labels,
so a repeated numerical angle may occur many times.
