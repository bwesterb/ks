# Near equality in the gap average costs perpendicular pairs

**Theorem, with an integer certificate.** Take n ≤ 30 distinct
real rays in dimension three. Use the graph of all perpendicular
pairs, with m edges. At each ray x assume there is a basis
through x whose two other members split the neighbours of x
on the projective circle in x⊥ as follows. In each of the two
arcs of length 90°, require either

* two gaps, both in [42°,48°], or
* three gaps, all in [27°,33°].

The choices for the two arcs are independent. Then

    100000 m ≤ 229590 n.

In particular **at most 68 pairs** are possible at 30 rays,
or 66 at 29. Thus by [062e](../frame-cover/062e-prescribing-a-hole.md)
**two deletions suffice for a proper three-colouring** at 30.
No uncolourability hypothesis or list of candidate graphs is
used. A proper three-colouring after two deletions can still
leave a KS obstruction.

The hypothesis covers a neighbourhood of the worst cases of
the concavity estimate in 062e. For a thirty-ray obstruction
to two deletions, with all rays in bases, there must therefore
be at least one ray where **no choice** of basis achieves this
spacing. The proof blends two ingredients. A dense neighbourhood
of a basis demands many pentagons by [052b](052b-pentagons-at-a-base.md).
Nearly equidistant neighbours severely limit which pentagons
can close, including restrictions on how often each gap can
be used. The small test of [104e](../projective-incidences/104e-empty-quarters.md)
considered pentagons over an edge of the polar arrangement.
Here we count all pentagons, without any condition on that
arrangement.

## 1. Three possible words

At a vertex, a turn means the acute or right angle between
two neighbours, ignoring signs. Call its class 0,1,2,3 in
the following four ranges, respectively. All angles below
are in degrees.

| Class | Nominal | Allowed |
|---:|---:|---:|
| 0 | 30 | 27 to 33 |
| 1 | 45 | 42 to 48 |
| 2 | 60 | 54 to 66 |
| 3 | 75 | 69 to 81 |

The only other possibility is [84,90]. To see this, replace
each position by its location for equal gaps in its own arc.
Each point moves by at most 3. In particular either of the
interior positions in a three-gap arc is within 3 of its
nominal location, measuring from the closer end. Distances
nominally 30 and 45 are single gaps. The remaining distances
can change by at most 6.

If A,B,C,D,E are the turns at consecutive vertices of a
pentagon, then

    cos D = sin A sin B,          tan C = cot A / cos B.            (1)

For the first identity take the vertices at A,B as two axes.
The vertices at E,C are perpendicular to the corresponding
axes, with absolute components sin A and sin B along the third
axis. No turn is ≥84, by sin²27 > cos 84. Now cos A = sin C sin D
gives sin² C = cos² A / (1−sin² A sin² B), proving the second
identity.

Up to cyclic shift and reversal the only possible class words are

    I = 00232,          II = 01331,          III = 11222.

Indeed test the first identity interval by interval at all
five positions. The only other word left is 11122, impossible
since cot 48 / cos 42 > tan 48. The test in
[turn_words.py](turn_words.py) under `check_angles` uses rational
enclosures for all comparisons, including the following two.

* In II **both** class-3 turns are below 73, since
  sin 27 sin 42 > cos 73.
* In III at least one of the class-2 turns immediately next
  to a 1 is **below 57**. Write A,B for the consecutive 1s,
  reversing so A ≥ B. Then tan C ≤ 1/sin A ≤ 1/sin 42 < tan 57.

## 2. How often the rare turns can occur

A slot at x is a position of a neighbour y. Call it paired
if xy belongs to a basis. This is equivalent to having
another neighbour at exactly 90 from y, and the status agrees
at both ends of xy. Here are all possibilities in circular
order. We use letters to distinguish slots with different
surroundings. The numbers d and r count neighbours and bases
through x.

| dr | Slots | Nominal positions | Paired letters |
|---|---|---|---|
| 41 | a b a b | 0 45 90 135 | a |
| 42 | c c c c | 0 45 90 135 | c |
| 51 | d e d f f | 0 45 90 120 150 | d |
| 61 | g h h g h h | 0 30 60 90 120 150 | g |
| 62 | i j i i j i | 0 30 60 90 120 150 | i |
| 63 | k k k k k k | 0 30 60 90 120 150 | k |

Only nominally opposite slots can pair. At degree six with
two paired diameters rotate or reverse to give the indicated
order. At each letter the multiset of other letters by turn
class is independent of which occurrence we use. We may
ignore nominally opposite positions throughout when counting
pentagons.

Let P,Q,R count pentagons of words I,II,III respectively,
and nᵢⱼ count vertices of type ij. We claim

    P + 4Q ≤ 4 n₅₁,                  R ≤ 2 n₆₁.                    (2)

Use the fact that any specified three-edge path is in at most
one pentagon, since its endpoints have a unique common normal.

A turn of class 3 occurs only at 51, between e and one of the
two f slots. The sum of the two such angles is 180 minus the
middle gap of the three-gap arc, hence at least 147. Thus at
most one is below 73. Both incident edges are unpaired.

At one vertex of type 51 let q count occurrences of class 3
there in II. Each uses the unique short turn. One leg leads
to a 3, the other to a 1. For a given choice of leg leading
to a 3, that next vertex must also use its unique short turn.
Thus we have specified a three-edge path and q ≤ 2.

For word I, a turn of class 3 must have class 2 on both
sides. On fixing this turn, at most two pentagons are possible,
since either leg has at most two continuations of class 2.
Among **unpaired** slots, those allowing a turn of class 1
are b,e. Neither allows class 2. So if q ≥ 1 we lose at least
one of the two turns for I, the one using the leg towards a 1.
If q = 2, both legs of that short turn have been used towards
a 1. In particular the leg through e is unusable for I, and
both turns contain e. At most 4−2q occurrences in I remain.
Summing gives the first inequality in (2), since II has two
turns of class 3.

For III, mark a class-2 turn below 57 adjacent to a 1. Such a
turn occurs only at degree six and must use two unpaired
slots. Indeed from any paired slot a 60-type distance is 90
minus a gap of at most 33. At 62 the two unpaired slots are
nominally opposite, leaving only 61 and slots h,h. The two
gaps giving a marked turn must straddle an end of an arc.
There cannot be two such turns, since the four gaps would
then sum to less than 114 with only two gaps of at most 33
left. At the marked turn one leg leads to a 1 and the other
to a 2. Only one assignment of these roles is possible,
again because at an unpaired slot the two classes cannot
both occur. There are at most two choices to continue to
the 1, fixing a three-edge path. This proves (2).

## 3. Demand from a basis

For a basis B let D be the sum of its three degrees, rₓ the
number of bases through a ray x, and dₓ its degree. For x in B
put

    A(B,x) = Σ_{y ~ x, y outside B} (dᵧ−4),        0 ≤ A(B,x) ≤ 2(dₓ−2).

Let C(B) count pentagons using an edge of B. Then

    C(B) ≥ Σ_{x in B} (4dₓ−2rₓ−15 + A(B,x)).                      (3)

For clarity, the D−6 neighbours outside B are all distinct.
Each lies on one coordinate plane. It has its axis neighbour
and possibly a paired neighbour on the same plane. It cannot
have a neighbour on either other plane outside B. Therefore
the number K of edges from the D−6 points to the remaining
n−D+3 points is

    K = 3(D−6) + Σ A(B,x) − 2 Σ (rₓ−1).

A remaining point joined to j of the D−6 points contributes
binom(j,2) ≥ j−1 pentagons using B, since it can have at most
one contact on each plane by uniqueness of the common normal.
These pentagons are distinct, as a pentagon cannot use two
edges of a triangle. This gives (3) by n ≤ 30.

## 4. A certificate using only slots and three-edge paths

Here is a way to use (2) and (3) simultaneously. The integer
tables V,T,W,Z are in [turn_words.py](turn_words.py). They were
found by linear optimisation. We give all the tests needed to
check their sufficiency, independent of how they were found.

Use W on edges, indexed by the two slot letters. W is zero
on unpaired edges and nonnegative elsewhere. For each
three-edge path, view its middle edge from both ends. At each
end record the middle-edge slot, the other path slot, then
the turn class there. Z on the path is indexed by the two
records, in either order. Unlisted entries have value zero.
All Z are nonnegative. Let U(xy) sum Z on all paths with xy
as middle edge. Include all choices of the other slots except
the same or nominally opposite position. This sum is a function
of the two letters on xy, given by the list rule of §2. An
overcount of paths here is harmless.

The first check, `check_words`, verifies at each pentagon

    Σ W on its edges ≤ Σ Z on its five paths of length three + charge,

with charge 4697, 4·4697 or 39289 for I, II or III. The check
uses all five choices of ordered slot pairs with the required
turns, retaining agreement on paired status along each edge
and the h,h requirement of III. There are 548 cases including
symmetries. Each path is used by at most one pentagon. By (2),

    Σ_{pentagons} Σ W ≤ Σ_{edges} U + 4·4697 n₅₁ + 2·39289 n₆₁.    (4)

Let Vₓᵧ be V on the slot at x leading to y, and Tₓ the value
of T on the paired letter at x. There is only one kind of
paired letter per row of the table. Set δ to one on a paired
edge, zero otherwise. Form

    L(xy) = Vₓᵧ + Vᵧₓ − U(xy)
            + Tₓ(rₓ−δ)(dᵧ−4) + Tᵧ(rᵧ−δ)(dₓ−4).

The second check, `check_balance`, verifies L ≥ 100000 on every
unpaired edge. On each basis B, it finds a nonnegative w no
larger than any of its three W values, satisfying

    Σ_{xy in B} L(xy)
       + Σ_{x in B} [w(4dₓ−2rₓ−15) − 2(dₓ−2) max(0,Tₓ−w)] ≥ 300000.

Testing zero, the minimum W and the allowed T values suffices.
Only the unordered triple of paired letters matters. By (3)
and the bounds on A(B,x), the second sum on the left is at most

    w C(B) − Σ_{x in B} Tₓ A(B,x).

Sum over the bases with their chosen w and the unpaired edges
separately. The T terms cancel, since y contributes to A(B,x)
in exactly rₓ−δ bases through x. A paired edge lies in just
one basis, so Σ w C(B) ≤ Σ over pentagons of their total W.
It follows from (4) that

    100000 m ≤ Σ V over all slots + 4·4697 n₅₁ + 2·39289 n₆₁.

The six resulting costs per vertex are 229542, 229540, 229583,
229590, 229576, 229578, giving the theorem.

## 5. Replaying

Run `python3 -B turn_words.py` with assertions. Only the standard
library is used. Sines are bounded by alternating Taylor sums
at the endpoints obtained from 333/106 < π < 355/113.
There is no floating-point comparison or optimisation in the
verification.
