# Which single orbits of the three side moves can support KS?

Fix any orthonormal frame in real dimension three. The axes can be
absent from the set. All plane rays are allowed. For an interior
ray x use its three **squared** coordinates pᵢ after normalising.
The side move Fᵢ from [033](033-frame-forest.md) sends

    pᵢ ↦ 1−pᵢ,     pⱼ ↦ pᵢ pⱼ/(1−pᵢ)    (j ≠ i).

These are involutions. By an orbit we mean the closure of a single
positive triple of sum one under these three moves. Indices stay in
place. The signs of the underlying rays are unrestricted. Intermediate
triples need not be represented in the system.

**Theorem.** A single orbit can support an uncolourable system if and
only if it contains (1/3,1/3,1/3). In that event **some** interior
of the system must have that triple. Equivalently, if all interiors
belong to one orbit and the set is KS, then all its interiors have
representatives with absolute coordinates in the Markov tree starting
at (1,1,1), and the root is used.

The qualification about indices matters. A union with a permutation
of the orbit can have extra coincidences of plane normals. See §4 for
a condition allowing several orbits.

## 1. Dominance and descent

A coordinate of square greater than 1/2 is *dominant*. Call an interior
with no dominant coordinate central. If all interiors have a dominant
coordinate, label each by this coordinate. Do the same on the planes,
resolving each perpendicular pair of plane diagonals by giving them
the two incident indices in either order. Include missing mates if
needed. This is a proper three-colouring. Two perpendicular rays have
squared coordinates summing to at most one at each index, and the only
possible equality conflict is resolved on the plane pairs. Any one
label gives a KS colouring.

So take a central triple p in the system. Starting there, erase
consecutive equal moves and any stationary initial move (a coordinate
of square 1/2). Each remaining step is at a coordinate of square
strictly below 1/2. It creates a new dominant coordinate and decreases
the other two. Thus p is the only central triple in its orbit.

In a nonempty reduced word ending at i, its final triple q satisfies

    qᵢ ≥ 1−pᵢ,      qⱼ ≤ pⱼ  (j ≠ i).                         (1)

Equality in the first inequality requires a word of length one.
To see the second inequality when a former dominant coordinate drops
back, let u be the triple before two successive moves at i and j.
Writing v = Fᵢ u and w = Fⱼ v gives

    wᵢ = uᵢ uⱼ/(1−vⱼ) < uᵢ

since uⱼ + vⱼ = uⱼ/(1−uᵢ) < 1. Every previously untouched coordinate
decreases at each step. This proves the non-dominant bounds by
induction, with strict decrease from p after the first move. The
first inequality follows by applying the last move.

Consequently any noncentral ray perpendicular to a central ray of this
orbit is its **immediate side neighbour**. Indeed (1) and the projection
bound force equality at i. The axis eᵢ lies in the span of the two rays,
so their normal is in Hᵢ = eᵢ⊥. Two sign versions of p can only be
perpendicular if one pᵢ is 1/2, in which case they too are side
neighbours. In particular no interior triple meets a central ray.

## 2. Normals and their mates

For i ≠ j, the product pᵢ pⱼ is unchanged by moves at i or j and
strictly decreases at a third move along a reduced path from p.
Consider the absolute ratio |xᵢ/xⱼ|. It stays at √(pᵢ/pⱼ) if
neither index has been used. If i is the more recently used, its
value is at least

    (1−pᵢ)/√(pᵢ pⱼ).

Indeed apply (1) and the product inequality just after that move,
then note that a move at the third coordinate leaves this ratio alone.
For j more recent there is the analogous reciprocal bound.
When all pᵢ < 1/2 these bounds lie **strictly beyond both** the initial
ratio and its inverse. Thus if pᵢ ≠ pⱼ the inverse never occurs and
the initial ratio occurs only before either i or j has been used.

Choose an index k for which pₖ differs from both other entries.
One exists unless all are equal. Start with axis k selected, the
other axes zero, and select precisely the k-dominant interiors. For
the moment use the k label of §1 on the plane rays. For i ≠ k
and each sign version x of the central triple, **select hᵢ(x)**,
the normal to x in Hᵢ, and unselect its perpendicular mate. These
instructions are consistent. The projections of the central rays to
Hᵢ have unequal absolute coordinates, so none of these normals are
mates of one another.

No unselected mate has any interior neighbour, by the inverse-ratio
bound. Every interior neighbour of a newly selected normal has
absolute triple p or Fᵢ p, by the unchanged-ratio bound. Neither
is selected. Thus there are no pair conflicts, and all plane bases
are covered. No side base lost coverage because none can use an
unselected mate. Bases without central rays were covered before
the change. A side base through a central ray uses either a selected
normal or a k-dominant interior neighbour. This gives a colouring.

If one pᵢ = 1/2 and the other two are unequal, choose k the unique
smallest entry. There is no need to change any plane assignments.
For j ≠ k the normal hⱼ(x) already has its k-coordinate dominant,
as its square there is pₗ/(pₖ+pₗ) with l the remaining index.
All the preceding coverage arguments use only §1 in this case.

## 3. The possible tie with two equal smaller entries

Relabel so p = (1/2,1/4,1/4). A slightly more general statement
suffices.

**Lemma.** Any system whose interiors all have representatives
(√2 a,b,c) for signed odd integers a,b,c is colourable.

Choose axis 1, giving H₁ value zero off the axes. In H₂ and H₃
give every normal of an interior value zero and its mate value one.
Two such normals cannot be mates, since two projected vectors would
have dot product 2aa′ + bb′ or 2aa′ + cc′, an odd integer.
Complete all unused pairs arbitrarily.

For an interior reduce (b/a,c/a) modulo eight to the pair (s,t) of
odd residues. This is well-defined projectively. On the odd residues
use the two multiplicative characters

    α(1,3,5,7) = (+,−,−,+),     β(1,3,5,7) = (+,−,+,−).

Here the lists give the four values, with multiplication checked
directly modulo eight. Assign the interior the sign α(s)α(t)β(s).
For two perpendicular interiors we have ss′ + tt′ ≡ −2 modulo eight.
The possible products (ss′,tt′) are

    (1,5), (3,3), (5,1), (7,7).

All four give sign −. Hence the interior graph is bipartite. Select
one sign. Every side base is covered, no interior triple is possible,
and no selected plane ray is perpendicular to a selected interior.

To apply the lemma, the coordinates of [033](033-frame-forest.md#connection-with-the-markov-equation)
are Xᵢ = |xᵢ|/|x₁x₂x₃| for a unit vector x. The initial values are
(4,2√2,2√2). The form (4a,2√2 b,2√2 c) with a,b,c odd is preserved
by the three moves Xᵢ ↦ Xⱼ Xₗ − Xᵢ. These replace a by 2bc−a, b
by 4ac−b or c by 4ab−c. Scaling and allowing signs proves the claim.

## 4. The remaining orbit and a local test

At (1/3,1/3,1/3) the scaled triple X starts at (3,3,3). Dividing it
by three gives the positive integer equation

    a²+b²+c² = 3abc,       a ↦ 3bc−a   and cyclically.

[Conway–Kochen 31](../../experiments/local-minimality/ck31.txt)
uses just (1,1,1) and permutations of (2,1,1) up to signs on the
interiors. This proves existence in the remaining orbit.

For several orbits one can use the proof locally. In any chosen frame
let D consist of **all** central interiors of a system. Fix a trial
axis k. For each i ≠ k collect the plane normals hᵢ(x) for x in D,
adding planes and mates as necessary. The same colouring succeeds if

* no interior triple meets D, and every side base on label k meeting D
  has a k-dominant endpoint,
* the collected normals contain no mate pair, none touches a k-dominant
  interior, and no mate of a collected normal is used in a side base.

These hypotheses are sufficient without any orbit assumption. The
last test need only inspect side bases, since deselecting a plane ray
does not create a pair conflict. In a KS system, **for every trial
axis** at least one of these explicit obstructions must occur.
