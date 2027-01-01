# Four independent centres plus two arbitrary bases

**Theorem.** Take a finite system of distinct real rays in
dimension three. Require one ray per listed orthogonal triple
and forbid every perpendicular pair. In an uncolourable system,

* four pairwise nonorthogonal rays miss **at least three** listed bases,
* three pairwise nonorthogonal rays miss **at least four**.

In particular any number of bases through four independent
centres, plus two arbitrary bases, admit a colouring. The
centres need not stay selected. No bound on the order or
number of bases is used. Throughout we count distinct bases.

The only use of the computer-assisted
[six-selection theorem](../island-skeleton/064zzh-six-for-one-miss.md)
is to require full blocking of both missed bases in §1.
The argument from there is by hand. In fact, for the four-centre
assertion one only needs the six-selection theorem in case
some missed basis has an unblocked axis.

## 1. Two triples of single blockers

Call an independent set of rays a selection. Suppose a selection
S of size four hits all but two bases F,G. Fewer misses are
already impossible. Each axis of each missed basis must be
blocked, meaning perpendicular to at least one member of S.
Otherwise adding that axis gives a colouring or five choices
missing one basis. Each member can block at most one axis per
basis, since a member blocking two would itself meet the basis.

We claim that exactly three members block axes of F. A member
blocking none is called interior to F. If all four block, the
counts are 2,1,1. Fix an axis i of F having a single blocker.
Select every ray in a closed projective octant with nonzero
ith coordinate. By [064p §1](../island-skeleton/064p-blockers-by-octants.md),
for two of the four octants this selection meets F and every
basis through any of the four blockers. The two octants have
sign on the complementary coordinate pair opposite to that
of the single blocker at i.

One can also hit G. If G has only interior axes, they use
three distinct octants, hence one of the two allowed octants
works. If G contains an axis of F, it contains i or has a
perpendicular pair in the plane of the other two coordinates
relative to the shared axis. In the latter case one member
of that pair is in the chosen closed octant with nonzero
ith coordinate. In the remaining case G has one axis with
a zero coordinate j. Choose the single i different from j.
Then G is a basis through a blocker at j, so either allowed
octant works by the same 064p argument. This exhausts G,
as two zeros on distinct axes of G would force a shared axis.
This proves the claim. It applies also with F,G exchanged.

The two triples of blockers therefore share two or three
members. The bases F,G are disjoint. Indeed, if they shared
an axis, there would be a common blocker X blocking a different
axis in both. Those two axes are each the common normal of
X and the shared axis, forcing F = G. Between disjoint bases
there is at most one perpendicular pair. Two with a common
endpoint would force a shared axis. With different endpoints
the common perpendicular of one endpoint from each pair,
chosen from different bases, would have two distinct values.

Write f_X and g_X for the axes blocked by X in F and G when
defined. Call a common blocker X exceptional if f_X and g_X
are perpendicular. At most one is exceptional.

## 2. Two rules for making changes

For rays X,Y,Z write XYZ for

    (X·X)(Y·Z) = (X·Y)(X·Z).

This says Y,Z have perpendicular projections at X. Among three
members of S only one can be the first letter. With unit
representatives the absolute overlap on the opposite pair
is strictly smallest.

**One change.** At each nonexceptional common blocker X
there is a witness XYZ with Y,Z in S distinct from X and
each other. Otherwise remove X and choose both f_X,g_X.
The only bases still to cover contain X. In each remaining
pair in X⊥, neither member can be perpendicular to f_X or
g_X as it would have that axis as its partner. A pair with
both slots blocked by the remaining three selections gives
the stated witness. In its absence choose an unblocked slot
in every pair. Slots from different pairs in the same plane
cannot be perpendicular.

**Two changes.** Drop two blockers X,Y of F.

* If both also block G, it suffices to fill their stars
  keeping the two remaining selections.
* If just X also blocks G, prescribe g_X in addition to
  the two remaining selections and fill the two stars.

Here filling a star means meeting each listed basis through
its centre by choosing one of the other two slots. In the
first case apply [064zj](../island-skeleton/064zj-axes-are-free.md)
to meet F, temporarily ignoring G. Once an F axis has
been chosen, keep it as
an extra prescription and apply the same result at G.
At least one of g_X,g_Y is compatible with this axis,
since there is at most one perpendicular pair across
F,G. The same fact allows the second case, with g_X
prescribed from the start and one of f_X,f_Y available.
The rule is symmetric in F,G.

We always test a filling by [064m §2](../island-skeleton/064m-five-for-one-miss.md).
Here is the form used for the calculations below. For centres

    U = (1,0,0),    V = (1,b,0),    p = 1/√(1+b²),

a prescribed (x,y,z) has two slopes

    y/z,       p(y−bx)/z.                                        (1)

The third axis is the common normal and z must be nonzero.
It suffices that every product between a negative magnitude
and a positive entry in the same column is less than one.
For entries in different columns multiply the product by
p before comparing with one. Zero entries impose no condition.

## 3. Exhausting the possibilities

Suppose first there are three common blockers. With no
exceptional blocker they have three witnesses by §2.
The proof of [064m §3](../island-skeleton/064m-five-for-one-miss.md)
gives a filling after dropping two blockers, even with one
axis of F prescribed. The same filling test works without
the added prescription. Hence the first rule for two changes
suffices. The case with an exceptional blocker is proved in
[096b §1](096b-perpendicular-axes.md).

Now suppose the triples of blockers are A,B,C for F and
A,B,D for G. An exceptional common blocker is handled in
[096b §2](096b-perpendicular-axes.md). Otherwise there is
a witness at each of A,B. If one uses the other, name them
so it is ABC, exchanging F,G and C,D as necessary. At B
the witness must be BAD or BCD since BAC is impossible.
If neither uses the other, they are ACD and BCD.
[096a](096a-two-common-blockers.md) handles all three cases.
This proves the four-centre assertion.

## 4. Three centres

Suppose three independent choices miss three bases, having
already ruled out fewer misses by
[064m](../island-skeleton/064m-five-for-one-miss.md).
Each of the three bases has every axis blocked, since
otherwise we can add an axis and use the theorem just proved.

But three distinct pairwise nonorthogonal rays A,B,C can
block all axes of **at most two** bases missing them.
For the axis f blocked by A we need fBC, since the projections
of B,C to f⊥ are along different axes of that basis. On
the plane A⊥ this is the homogeneous quadratic equation

    (B·C)(f·f) − (f·B)(f·C) = 0.

It is nonzero as a quadratic form, by evaluating at the
common normal of A,B. Hence there are at most two projective
roots. Each determines the axis blocked by B as the common
normal of f,B and thus determines the basis. This proves
the second assertion.

Consequently, if T counts listed bases, r(x) counts those
through x, and S is an independent selection, then

    Σ_{x∈S} r(x) ≤ T−4     for |S| = 3,
    Σ_{x∈S} r(x) ≤ T−3     for |S| = 4,
    Σ_{x∈S} r(x) ≤ T−2     for |S| = 5.

Indeed the lists hit by distinct selected rays are disjoint.
At equality for three choices, at least two of the four
missed bases have an axis that can be added to S, since
a fixed triple of blockers can block only two entire bases.
Each such addition hits exactly one of the missed bases,
by the bound for four choices.
