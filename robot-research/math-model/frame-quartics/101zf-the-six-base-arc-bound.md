# The exact six-base bound for a prescribed arc

**Theorem, computer-assisted.** Prescribe a finite set S of real
rays in dimension three on one closed projective arc of width
w < π/2. Given at most six orthogonal triples, ask for an independent
selection containing S and meeting each triple. Impose all
perpendicularities.
With p = cos w and p₆ as in
[088j](../selection-diameter/088j-sharp-six-base-overlap.md),

* if p > p₆ an extension always exists,
* at p = p₆ failure requires both endpoints in S and the unique
  twenty-ray arrangement of 088j on them and the six triples,
* for every 0 < p ≤ p₆ there is a failure with S consisting of
  just the endpoints.

Here **p₆ = 0.7380412831437814…**. The threshold is the same
as for two prescriptions. This continues
[101za](101za-the-five-base-arc-bound.md) from five bases.
For a real KS family there is a stronger conclusion, with an
explicit angular gap, in [101zg](101zg-a-quadrant-at-six.md).

**Near equality.** For every failure with p ≥ p₀ = 369/500
the following necessary contacts hold, up to relabelling.
Take unit endpoint vectors A,B with A·B = p and put

    q(z) = (A·z)(B·z),       E(t) = (1−t)A+t B,

using unit slots z. Call a slot available when q(z) > 0.
The six triples have six pairs of available slots. These
twelve rays are distinct. With a,b standing for 10,11, the
pairs and the additional perpendicularities include

    01, 23, 45, 67, 89, ab,
    02, 06, 14, 18, 25, 39, 3a, 7b.                          (1)

The omitted member of each triple is its pair's normal.
Each pair spans some E(t). In fact every such source on the
arc satisfies

    t ∈ [0,1/6] on the first three pairs,
    t ∈ [5/6,1] on the last three.                            (2)

The order of the endpoints is common to all these statements.

The sharp bound and uniqueness now follow immediately from the
lifted matrix of [101zd](101zd-six-independent-source-intervals.md).
If an endpoint were absent from the finite S at equality, shrink
the arc, contradicting the strict case. The examples follow
from 088j. It remains to prove (1) and (2).

## 1. Keeping just the needed contacts

We may assume 0 < w < π/2, since a single prescription extends by
[027c](../zero-arcs/027c-nine-required.md). Enlarge S by both
endpoints, any listed slots on the arc and an arc blocker for
each slot z with q(z) ≤ 0. This last condition is equivalent to
E(t)·z = 0 for some 0 ≤ t ≤ 1. Failure persists.

There must be six distinct triples, by 101za. None can meet the
enlarged prescription and each must have at least two available
slots by [101ze](101ze-no-initial-force-at-six.md). Thus their
available contexts are pairs or full triples. The missing slot
of a pair is perpendicular to a source E(t).

Identify repeated available rays. Retain the graph of all edges
within the contexts and a minimal set of further edges preventing
an independent transversal. Every five contexts admit a
transversal by 101za. As in
[088i §2](../selection-diameter/088i-six-bases-above-thirty-one-degrees.md#2-listing-the-remaining-obstructions),
a triangle involving a pair edge would require its omitted
normal among the available rays. The enumeration there and in
[088j §2](../selection-diameter/088j-sharp-six-base-overlap.md#2-exhausting-the-other-cases)
applies with no change. Let m count the pairs.

We can change the arc or the placement of these contexts while
retaining just the graph and one source per pair. Complete the
pairs by their normals. The resulting problem still fails with
the enlarged prescription on the new arc, since an independent
selection would have to choose from the recorded contexts, and
its choices would give an independent transversal of the graph.
New identifications or perpendicularities cause no difficulty.
If the new arc is no wider, 101ze again ensures that every slot
of a recorded pair has q > 0 and no basis meets the arc. Some
full contexts might lose an available slot.

## 2. Three ways of assigning sources

**Direct (D).** Keep the original arc and all original sources.

**Shortest arc (K).** Replace the arc by a shortest one meeting
the perpendicular plane of every omitted normal. This may change
its projective line. Use
[101zc](101zc-shortest-obstructing-arcs.md). A common source
for all pairs, including the vacuous case m = 0, is impossible
by 027c since every context would span that source. Thus the
omitted normals span three dimensions.

On the shortest arc choose two pairs with source A. Then one
of the following holds.

* Another pair has source B, the normalised projection of A
  onto that pair's plane. Its label will be T.
* Two other pairs have source B. The two supporting normals
  for B in the convex hull of 101zc §2 are outside A⊥, so
  these pairs are distinct from the first two.

Pairs with a common source cannot share a slot. Their other
slots would both be the direction of that source projected
perpendicularly to the common slot. The projection is nonzero
since the source has met no triple. This would identify two
triples, impossible by 101za.

For m ≤ 3 the endpoints suffice for every pair. The same holds
for m = 4 in the second alternative. Apply the **no-force
projection certificates** of 088j §§2–3 to the original graph
with these endpoint assignments. The assignments use both poles
and satisfy the disjointness rule just proved. Those matrices
use only the graph and the assigned spans, so even new blocked
slots in full contexts are harmless. Every such placement has
p < p₀, a contradiction. This takes care of m ≤ 3 and lets us
skip the second alternative at m = 4.

**Rebuilding a pair (G).** Here keep the original arc.
Call a pair free if each of its slots occurs in only one
context and has just one edge in the minimal set of further
edges. Suppose these edges lead to x and y. We can replace
this pair by another with the same two contacts and with
either A or B as source, choosing a feasible endpoint.

Indeed orient x,y to have positive products with A and B.
This is possible since all original slots are available,
unchanged full triples stay available, and pair slots stay
available by §1. With the old source E, the three rays x,y,E
block separate members of the completed triple. Thus

    Δ(x,y,E) = det(x,y,E)² − 4(x·y)(y·E)(E·x) ≥ 0.

By [101zb](101zb-six-geometric-arc-cases.md) the inequality
also holds with E replaced by at least one endpoint. By
[088j §5](../selection-diameter/088j-sharp-six-base-overlap.md#5-equality-and-the-rest-of-the-interval)
this suffices to construct the required new triple. Its slots
perpendicular to x and y form the replacement pair. All other
recorded edges are unaffected. This operation therefore works
on the free pairs in **any order**, even if two are joined by
an edge.

## 3. Projection bounds

Use the equations and proof trees of 101ze §§2–3. One additional
inequality is useful. A vertex x is light if it lies outside
two pairs, blocks one slot in each, and their other slots are
perpendicular. Then

    q(x) < L = 59/200.

For q(x) ≤ 0 this is immediate. Otherwise use the proof of
[101za §2](101za-the-five-base-arc-bound.md#2-pairs-and-light-vertices).
It needs q > 0 on the two pairs, which holds throughout.
With p ≥ p₀ the two numerical checks for the same and different
starting endpoints, respectively, become

    8(1−p₀²) < (9L−p₀)²,
    (2+p₀)L + p₀²/3 + p₀³/(27L) > 1.

Here 1/L < 8 as needed in the three-turn bound, and the same
monotonicities apply.

The word for a source assignment has one character per pair.
A dot allows an arbitrary source parameter in [0,1]. Letters
A,B fix that endpoint. The T alternative of §2 fixes B with
the additional projection condition. D uses all dots. G assigns
A or B to every free pair, starting with A by symmetry. K uses
the indicated three or four assignments and dots elsewhere,
exchanging A,B in the four-label case to put the first labelled
pair at A.

Project test vectors Xᵢ onto the slot j to obtain Yᵢⱼ.
Use X₀ = A, X₁ = B except in a word with T. In three trees
also take X₂ = Y₀ᵥ at a specified slot v. On a labelled pair
use the linear equality saying the projections of its assigned
pole sum to that pole. For each dot use the interval inequality
of 101ze §2. For each light vertex use

    L(|X₀|²+|X₁|²)/2 − Y₀ₓ·Y₁ₓ ≥ 0.

The starting form is p₀(|X₀|²+|X₁|²)−2X₀·X₁, nonpositive
when p ≥ p₀.

**Words with T.** Take X₀ = A, X₁ = pB. The latter is exactly
the projection of X₀ onto the designated pair plane, so at
both its slots impose Y₁ⱼ = Y₀ⱼ. Replace the equal-norm
equation and starting form by

    (X₀−X₁)·X₁ = 0,          p₀² |X₀|² − |X₁|².

In the light inequality use L|X₀|² instead of the mean-norm
term, valid since Y₀ₓ·Y₁ₓ = p q(x). Dot parameters now refer
to the segment joining X₀ and X₁, which gives the same rays.

## 4. The one remaining box

The [verifier](check_six_regular.py) generates the original
patterns and checks all the source words in the selected method
for each pattern. It finds **just one** box left by the positive
definite tests. This is (1), with method G. The free pairs
are 45,67,89,ab. The only possible word is

    ..ABBB,     t₀,t₁ ∈ [0,1/8].                             (3)

Here pair indices start at zero. The first two pairs are
unchanged throughout G.

We must recover the **original** sources. Fix any original
source for each pair. The two unchanged parameters determine
which endpoint is A in (3), since they are in its first eighth.
This order works for every choice of original sources, since
varying one parameter at a time leaves at least one of these
two fixed.
For each k = 2,3,4,5 in turn, start over and replace the three
free pairs other than k. These replacements must have the
labels in (3), since we could then replace k last and apply
(3). Thus any violation of (2) would give one of the following
five closed boxes, allowing boundary overlap.

| k | Word | Interval for the third dot |
|---:|:---:|:---|
| 2 | `...BBB` | [1/6,3/4] or [3/4,1] |
| 3 | `..A.BB` | [0,5/6] |
| 4 | `..AB.B` | [0,5/6] |
| 5 | `..ABB.` | [0,5/6] |

The first two dots stay in [0,1/8]. Each box is excluded by a
single two-pole matrix in [check_six_near.py](check_six_near.py),
without light inequalities or further splits. This proves (2).

## 5. Certificates and replay

In [six_regular.txt.xz](six_regular.txt.xz), P gives the pattern
key and the method, Z the word and v or −1 for two poles.
Each Z starts a prefix tree as in 101ze. S exchanges the poles
to restrict one dot to the lower half, only at the root of an
all-dot word. B subdivides one dot interval. W splits according
to two collinear projections. At L the weights after the starting
scale multiply the scalar zeros, then the light bounds in vertex
order, the dot bounds in pair order, and the W inequalities
along the branch. All inequality multipliers are nonnegative
and used with minus signs. X checks (3).

| m | D | K | G | Words | S | B | W | L | X |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 52 | 7 | 9 | 835 | 31 | 1998 | 1442 | 7158 | 1 |
| 5 | 207 | 125 | 6 | 5634 | 149 | 3372 | 2410 | 16236 | 0 |
| 4 | 231 | 226 | 6 | 2897 | 148 | 525 | 698 | 5516 | 0 |

In [six_near.txt](six_near.txt) each row gives L, the word,
a slot number, the scale and the weights for the scalar zeros
and dot bounds. The five rows with slot −1 prove §4. The other
rows have one further weight for [101zg](101zg-a-quadrant-at-six.md).

Use Python 3.10+ and a C++20 compiler supporting unsigned 128-bit
integers with assertions enabled. From this directory run

    mkdir -p "$HOME/tmp"
    TMPDIR="$HOME/tmp" python3 -B check_six_regular.py
    python3 -B check_six_near.py

All matrix tests clear denominators and use integer pivots.
For the earlier checks see 088j, 101zd and 101ze.
