# The sharp cost of forbidding 000 at three independent rays

Take three pairwise nonorthogonal terminals X,Y,Z among distinct
real rays in dimension three. Impose all perpendicularities and
a list of orthogonal triples.

**Theorem, computer-assisted.** To forbid 000 requires at least
**fourteen rays and five listed bases**. At five listed bases
one also needs at least **eight extra perpendicular pairs**,
counting pairs in no listed basis. The three bounds are attained
together by an integer example in which the full terminal type is

    001  010  011  100  101  110  111.

The basis bound is by hand. The other lower bounds use a short
combinatorial enumeration and a projection identity. All bounds
continue to hold when requiring every geometric basis.

Compared with [056bs](056bs-three-centres.md), bases missing all
three terminals are allowed. The sharp example uses one of them.

The following two possibilities exhaust all failures at five
listed bases. The counts concern only rays covered by those
bases, including the terminals.

| Covered rays | Repeated rays | Minimum extras | Terminal type |
|---:|:---|---:|:---|
| 14 | One terminal twice | 8 | All except 000 |
| 15 | None | 9 | All except 000 |

**Relation to [054](../small-cuts/054-three-terminal-costs.md).**
That note proved the sharp fourteen-ray and five-base counts
for omitting only 000. Its fourteen-ray lower bound also covered
any type with full projections on each pair of terminals.
The five-base lower bound was already valid for arbitrary lists
and pairwise nonorthogonal terminals, using the hand lemma
of [027e](../zero-arcs/027e-propagating-margins.md). Section 1
gives another proof. The sign obstruction in §2 below is
the first thirteen-ray calculation of 054 §3 in local form.

Here **the ray bound requires no positive strings at all**.
At five bases the seven other strings follow automatically.
The two sharp lower bounds on extras, the exclusion of a
nonterminal repeat, and the disjoint construction below refine
the five-base case. Section 5 gives a second integer example
at fourteen. The two examples differ even as incidence and
contact graphs. Four leaves at the repeated terminal carry
six extra incidences in 054 §2 and five here.

## 1. Five bases are necessary

With at most four bases each supplies at least two eligible
slots after removing X,Y,Z. By
[056al §1](056al-splitting-repeated-slots.md), it suffices to
choose independently among the slots, forbidding perpendicular
choices in disjoint original bases. This use for arbitrary
excluded slots is explained in [056bs §2](056bs-three-centres.md).
In particular no odd incidence cycle is possible here. A
three-cycle using three distinct shared rays would make the
three bases identical. Each pair of bases supplies at most
one forbidden slot pair.

If every basis contains a terminal use 056bs §1. Otherwise
keep one full triple F, restricting each other basis to two
eligible choices. These at most three pairs are solvable on
their own. Under independent uniform choices each forbidden
combination costs a quarter, and there are at most three.

If any member of F is free of contacts, use it. Otherwise
each meets a different pair. Selecting one member of F
forces the opposite choice in that pair. Call this the
forced option of the pair. Failure requires this option
to block a slot at each other pair, with the remaining
two slots in mutual conflict. Indeed a free choice at
either other pair suffices since the two pairs have at
most one contact. If all three starting choices fail,
each pair of pairs must thus have its unique contact
between their forced options. This precludes the required
conflict between their remaining slots.

## 2. A five-base pattern that cannot be realised

Suppose five bases on eleven distinct rays are

    (u,v,w),     (X,v,p),      (X,a,a′),
                 (Y,w,q),      (Y,b,b′).

If a′ ⊥ q and b′ ⊥ p then **a and b cannot be perpendicular**.

Use axes u,v,w and representatives

    X = (x,0,1),     p = (1,0,−x),
    Y = (y,1,0),     q = (1,−y,0).

The assumptions place a,b respectively along the projections
of q onto X⊥ and p onto Y⊥. These are proportional to

    (1,−y(1+x²),−x),       (1,−y,−x(1+y²)).

Their inner product is strictly positive, proving the claim.
One can also use this implication as a local pruning criterion.

## 3. Excluding thirteen rays

For this part strengthen the list to all geometric bases.
Enumerate systems on the union of their bases. Every terminal
may be assumed in this union. In fact no eight bases fit on
thirteen rays by the count below. If a terminal is uncovered,
use [027c](../zero-arcs/027c-nine-required.md) to select a
common perpendicular to the other two on the covered rays,
adjoining it if needed. Drop an adjoined perpendicular
afterwards and give every uncovered ray zero.

Start with one basis. Add one basis at a time, using any new
slots and any old vertices at pairwise graph distance at least
four. Keep the union size at most thirteen. These are necessary
conditions in the graph consisting of edges from the bases
inserted so far. Distinct bases cannot share an edge. A path
of length two would already give the common perpendicular,
so the third ray would be old and at least one of the proposed
edges already present. A path of length three would produce
a square, impossible by uniqueness of the common perpendicular.

Record each ray by the mask of bases containing it. Up to
permuting basis labels, the multiset of masks gives the full
incidence data. Singleton masks are recoverable by completing
each basis to three slots. Group basis labels by the sorted
multiplicities of their rays, try all permutations within
groups, and keep the least relabelled multiset of nonsingleton
masks. This discards isomorphic data only.

Mark every triple of rays with no two in one basis. If the
marked rays already meet every basis, 056bs rules out failure.
Otherwise enumerate all independent selections in the graph
of basis edges that meet all bases and avoid the marked rays.
Branch on one new edge to destroy a selection, choosing a
selection with the fewest available edges. Exclude earlier
choices on later branches of the same selection.

Here each new edge must avoid creating a triangle, since all
geometric bases have already been inserted. Again exclude
squares. If a selection has no possible new edge the branch
cannot obstruct 000. When all selections are destroyed, check
for the forbidden pattern of §2. This suffices on every branch.

| Bases | Incidence systems | Markings tried | Search nodes | Rejected by §2 |
|---:|---:|---:|---:|---:|
| 5 | 18 | 1,464 | 16,546 | 0 |
| 6 | 23 | 2,761 | 4,277 | 8 |
| 7 | 2 | 206 | 208 | 1 |
| 8 | 0 | 0 | 0 | 0 |

## 4. Eight extras are necessary at five bases

Return to just the listed bases. As in §3 the terminals
must occur among them. By the ray bound just proved, the
five bases cover fourteen or fifteen rays. At fifteen the
bases are disjoint, giving only one marking up to symmetry.
At fourteen there is one intersection. Either the common
ray is marked, or the two intersecting bases contain
zero, one or two of the three marked rays. This gives
four markings up to symmetry.

Use the same search for extra pairs, **allowing triangles**
this time. Only extras between nonterminals are needed in
trying to forbid 000. Any two disjoint bases allow at most
one contact, and bases meeting in one ray have no further
contact between distinct leaves. Thus at fourteen rays nine
is an upper bound on the number of such extras.

| Covered rays | Intersection | Markings | Extras tested through | Nodes |
|---:|:---|---:|---:|---:|
| 14 | Marked | 1 | 7 | 4,368 |
| 14 | Unmarked | 3 | 9 | 1,164 |
| 15 | None | 1 | 8 | 22,806 |

No branch destroys every selection. Therefore in any failure
**every nonterminal belongs to just one listed basis** within
the union of the five bases. Among the nine or ten disjoint
pairs of bases at least eight or nine, respectively, have a
contact between nonterminals. **At most one contact remains
for all extras involving terminals.**

### The seven other strings are automatic

Each singleton string occurs. Prescribe a common normal of
the other two terminals by 027c, so these two are zero. The
first terminal must receive one since 000 is impossible.

Now give at least two terminals one and prescribe any other
terminal zero. The selected terminals meet their own bases.
Among the remaining eligible slots at most one is excluded
by these selections, by the contact count above.

* With fifteen covered rays two full bases remain, along with
  at most one pair at a terminal prescribed zero. Choose in
  the pair first if present. Each full basis now has at least
  one slot and they have at least three slots in total. Their
  single possible contact cannot prevent completion.
* At fourteen rays, if the repeated terminal is selected,
  there is just one full basis and at most one pair. Choose
  in the pair first. Otherwise there are two pairs at the
  repeated terminal and one full basis. There is no contact
  between the pairs. If the full basis has already lost a
  slot, choose in it first, leaving each pair a choice.
  If it has all three slots, fill the two pairs first.

These independent choices supply the required colouring,
since the nonterminal slots are all private. Any rays outside
the five bases can be given zero.

## 5. A sharp integer example

Number the rays from zero. These are all the bases, with
the terminal X occurring twice.

| Slots | First | Second | Third |
|:---|:---|:---|:---|
| 0,1,2 | (1,0,0) | (0,1,0) | X = (0,0,1) |
| 3,4,2 | (1,1,0) | (−1,1,0) | X |
| 5,6,7 | (0,1,3) | (−3,3,−1) | Y = (−10,−9,3) |
| 8,9,10 | (1,0,3) | (3,3,−1) | Z = (−9,10,3) |
| 11,12,13 | (0,1,−1) | (−2,−3,−3) | (−3,1,1) |

The extra pairs are

    0–5,  1–8,  3–6,  4–9,  5–9,  0–11,  6–12,  8–13.

Suppose X,Y,Z all receive zero. Selecting ray 1 forces
9, then 3, then 5, in conflict with 9. Thus 0 is selected.
This forces 6, then 4, then 8. Now 0,6,8 block all slots
of the last basis.

## 6. Five disjoint bases

Let t be the positive root of t²+t−1 = 0. For the following
five families, start at index 0 and use cyclic coordinate
rotation (x,y,z) ↦ (z,x,y) to obtain indices 1 and 2.

    p₀ = (0,1,1),     q₀ = (1,−1,1),     X₀ = (2,1,−1),
    e₀ = (1,0,0),     f₀ = (t,t−1,1).

The Xᵢ are the three terminals. Take bases (pᵢ,qᵢ,Xᵢ) and
the two triples of e's and f's. The nine extra pairs are

    pᵢ ⊥ qᵢ₊₁,         pᵢ ⊥ eᵢ,         qᵢ ⊥ fᵢ₊₁

with subscripts modulo three. If every Xᵢ is zero, a single
pᵢ forces the next pᵢ₊₁ and hence all three, blocking the
e basis. Otherwise all three qᵢ would be used, blocking
the f basis.

Run `python3 -B three_zero.py` in this directory with assertions
enabled. The [checker](three_zero.py) does the enumerations
of §§3–4, checks the complete geometry of both examples,
and verifies all seven positive strings directly. It uses
integer arithmetic, reducing products in §6 by t² = 1−t.
