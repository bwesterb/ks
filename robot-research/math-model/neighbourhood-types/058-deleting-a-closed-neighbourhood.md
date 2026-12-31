# Deleting a ray and all its neighbours

Let X be a ray-critical KS system of distinct real rays in dimension
three with all geometric edges and bases imposed. Fix v. Put
H = N(v), and write R for the active rays X minus H and v. Let
d(x) be graph degree, r(x) the number of bases containing x.
Call members of H horizontal. A colouring selects an independent
set meeting every base.

**Result.** Each colouring of R gives a short list of obstructions
to restoring the horizontals with v at zero. Each obstruction
involves at most four active rays and at most two horizontals.
The list is a matching of singletons and pairs on H. Together
with one more set it gives the type at v **after deleting any
subset of H**, with all the edges to the rest of the system retained
on the surviving rays. This also yields simultaneous deletion
budgets in §§3–4. A single deletion can force either value at v.

## 1. What a colouring must record

The horizontals form a matching of r(v) edges and d(v)−2r(v)
isolated vertices. A ray of R has at most one horizontal neighbour
since two would have common perpendicular v. For each h in H put

    Cₕ = N(h) ∩ R,       Mₕ = {xy in R such that hxy is a base}.

The Cₕ are disjoint, and the union of the Mₕ forms a matching
on R. A base in R is called untouched. Let t count these bases.
There are T = t+r(v)+Σₕ |Mₕ| bases altogether. Let S be any
independent set in R meeting all t untouched bases. Define

    P = {h : some edge of Mₕ has both ends outside S},
    Q = {h : Cₕ meets S}.

P forces the horizontal ray one and Q forces it zero. Thus, using
the four states from [056b](../base-types/056b-deleted-basis-types.md),
write O on P minus Q, Z on Q minus P, D on the intersection and
F elsewhere. A selected member of R outside the untouched bases
can change the result, so include all such options.

Form the following list L on H.

1. The singleton {h} for every D. This uses a **100** pattern
   on three active neighbours of h, a selected one and a missed pair.
2. A matched pair whose two letters are Z. This uses **11** on
   two selected rays, one in each contact set. These are necessarily
   nonorthogonal. Their projections in v⊥ are perpendicular, and
   their nonzero components along v give a nonzero dot product.
3. A matched pair whose two letters are O. This uses **0000**
   on two missed pairs, one from each side.

These are disjoint obstructions as subsets of H. In particular
one does not need to count a pair already containing a D.

## 2. All horizontal deletions at once

For any W ⊆ H, a colouring S of R extends over X minus W

* with v = 1 exactly when P ⊆ W,
* with v = 0 exactly when W meets every member of L.

Indeed v = 1 gives every surviving horizontal zero. With v zero,
each surviving matched pair must take opposite values. The listed
obstructions are exactly the failures, since each free letter can
be chosen to fit its partner, and a member with deleted partner
has no remaining matching requirement. This proves both directions.
For a fixed row the minimum deletion sizes are thus |P| and |L|
respectively. Deleting a horizontal with a mate also removes
their basis through v.

An equivalent test keeps conditions directly on active rays.
For v zero, across a matched pair of horizontals h,k we must
forbid all selections taking a member from each of Cₕ,Cₖ. If
both Mₕ,Mₖ are nonempty, we must also hit **each four-element
set** made from one edge on either side. These two rules suffice.
For if a member of Cₕ is selected and a pair at h missed, no member
of Cₖ can be selected. A missed pair at k then breaks the
four-element rule. If one side has no pairs, or h is unpaired,
retain the 100 exclusion at each side with pairs. This generalises
the four-element requirements in
[051k](../connectivity/051k-degree-four.md).

Here are direct consequences for the set of realised rows.

* Every row has P nonempty and L nonempty.
* For **each h**, some row has P = {h} or has L consisting of
  just one obstruction containing h. The two alternatives give
  precisely the two possible bits of v after deletion of h.
  They can occur on different rows.
* Some row has only ZZ obstructions, at least one of them.
  Indeed delete v alone and colour. Each surviving horizontal
  gets a possible bit, and adjacent ones cannot both be one.
  Thus neither a D nor an OO can occur. The exact rule for
  restoring H without v is the absence of these two obstructions.
* At least ⌈d(v)/3⌉ distinct rows are needed since each row can
  witness at most three single deletions. The number of rows is
  also at least d(v)−2r(v), since two unpaired horizontals
  cannot use the same row. The only possible obstruction on
  such a horizontal is D, which already puts it in P.

## 3. Size tests for entire families of rows

For nonempty W, retain just v and the union of the bases avoiding W.
Call this Y, and write n′ and T′ for its sizes in rays and bases.
Discarded vertices outside W can always be restored at zero.
By criticality there is at least one possible bit for v.

**When no L is hit by W** in the sense of §2, v is forced to one.
It occurs in a surviving base, since otherwise it could be switched
off. For every neighbour h of v in Y we have

    n′ ≥ max(23, 19 + d_Y(h)),         T′ ≥ 9 + r_Y(h).             (1)

The first two bounds are
[037b](../prescribed/037b-forced-one.md) and
[037](../prescribed/037-horizontal-choice.md).
The third follows because h is forced zero and the bases missing
it suffice to forbid h at one. Use
[027c](../zero-arcs/027c-nine-required.md).
If every surviving mate of v has degree at most three in Y, then
**n′ ≥ 25** by [051g](../connectivity/051g-low-degree-mates.md).

**When no P is contained in W**, v is forced to zero. Then

    n′ ≥ 20 + [r_Y(v)>0],              T′ ≥ 9 + r_Y(v).            (2)

Use [051e](../connectivity/051e-integer-forced-zero.md), including
its exclusion of bases through a forced zero at twenty, and 027c.
When either size test fails, it certifies that a corresponding
type must be present in R. When both fail, the two types must
both be present, possibly witnessed by one row.

## 4. A simultaneous deletion bound without finding any rows

Mark all rays of R in untouched bases. Among the **unpaired**
horizontals take all h satisfying at least one of

* Cₕ has no marked member,
* |Cₕ| = 2.

Call their set W. Each such h has at least one pair in Mₕ since
it occurs in a base. Each unmarked ray of Cₕ belongs to one of
these pairs and no other base. Put

    b = Σ_{h in W} |Mₕ|,       c = |W| + Σ_{h in W} |unmarked in Cₕ|.

Then **every** nonempty subset of W, when deleted, forces v
to one. Indeed if v were zero, restore each deleted horizontal
independently. In the first case switch off all its active
neighbours and select h. In the second case h has exactly one
pair and no further active neighbour. Restore it with the
complement of the sum of the bits on that pair. The operations
are compatible since the contact sets are disjoint, and turning
off unmarked rays loses no other base. This would colour X.

Consequently, without a colouring search,

    c ≤ n−23,               b ≤ T−10,
    c+d(h) ≤ n−19,          b+r(h) ≤ T−9       for every h in H minus W.

Indeed the reduced system Y of §3 has n′ = n−c, T′ = T−b.
No surviving horizontal loses a neighbour or an incident base.
At least the two mates of one base through v remain. For W
empty the same inequalities follow from 037b, 037 and 027c
on X itself, since the nonexistence of a colouring with the
required bit is all they need. If every mate of v has degree
three and W is nonempty, we also have c ≤ n−25.

**At eleven bases.** Every private degree-three ray h points to
its unique extra neighbour v. It is an unpaired horizontal there,
qualifying for W since |Cₕ| = 2. Thus

* different such rays point to **different** v,
* **every neighbour** of a target v is private,
* deleting h leaves **v forced to one** on the remaining ten
  bases. The same holds after also dropping whichever mates of
  h are private.

Indeed b ≤ 1 and every other horizontal has r ≤ 1. In particular
a private degree-three ray with a shared mate cannot itself be
the target of another such ray. These restrictions use no order
bound. For T arbitrary the analogous bound is at most T−10
incoming arrows per target. If b > 0 and a surviving neighbour
has multiplicity m, use T−9−m instead.

## 5. Exact controls

Run in this directory with assertions enabled

    python3 -B closed.py

The [checker](closed.py) lists the profiles at every ray of
Conway–Kochen 31, Peres 33 and the [cubic 39](../base-types/056c-a-rigid-cubic-example.md).
It compares the predicted bits after every nonempty horizontal deletion
with a direct colouring test. The counts below are for the three
coordinate axes in each standard frame, grouping equal results.
A row means one distinct joint (P,Q) state. ZZ-only counts
the rows without D and OO. The final three columns classify
individual horizontal deletions by their possible bits at v.

| System | Axes | t | r(v) | d(v) | Rows | ZZ-only | Only 0 | Either | Only 1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Conway–Kochen | 1 | 4 | 3 | 6 | 143 | 6 | 2 | 4 | 0 |
| Conway–Kochen | 2 | 6 | 4 | 8 | 208 | 11 | 4 | 4 | 0 |
| Peres | 3 | 4 | 4 | 8 | 228 | 20 | 4 | 4 | 0 |
| Cubic | 3 | 5 | 4 | 9 | 570 | 73 | 6 | 3 | 0 |

For a different pole the last column can be positive. Four rays
of Conway–Kochen have (t,r,d) = (12,1,4) and deletion counts
(1,2,1). At each such pole the deletion of §4 removes two rays
and one base after unused vertices are discarded. Three rays in
the cubic example have (12,1,5) and counts (2,1,2). There the
simultaneous removal takes four rays and two bases.
