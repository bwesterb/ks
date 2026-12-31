# Every specified ray can receive zero on 23 real rays

**Theorem, computer-assisted.** On at most 23 distinct real rays
in dimension three, there is a colouring giving any specified
ray zero. In particular **forcing a one needs at least 24 rays**,
with no limit on the number of required bases.

Here a colouring selects at most one ray of each perpendicular
pair and exactly one ray of each orthogonal triple. The conclusion
allows arbitrary subsets of these constraints by restriction.

This finishes the order-23 question raised in
[051g](../connectivity/051g-low-degree-mates.md). The only
order-18 context search needed is its already completed part
through four pair contexts, used in
[057zzf](057zzf-perpendicular-forced-zeros.md).

## 1. Removing the mates

Impose all geometric constraints. Suppose u cannot receive zero.
By [037b](../prescribed/037b-forced-one.md) the order is 23,
so deleting any vertex other than u allows u zero. Every such
vertex is in a basis and has degree at least three. Otherwise
restore it at zero if in no basis, or by its two neighbours'
values if of degree two in a basis.

By 057zzf there are r ≥ 2 bases at u, called wings below.
Let H be the set of their 2r mates and R the other m = 22−2r
rays apart from u. Each mate has degree at most four by
[037](../prescribed/037-horizontal-choice.md).
The two mates in a wing have their sets of neighbours in R,
called the two sides. All 2r sides are disjoint by uniqueness
of the common perpendicular of two mates. Each has size one
or two. A side is called shared when its two contacts are
perpendicular, forming a further basis with the mate.
Call a wing double if both sides are shared. Let c count the
double wings. Thus

    2r+2c ≤ 22−2r,    r ≤ 5,    c ≤ min(r,11−2r).

With u zero the reduction of [051k §1](../connectivity/051k-degree-four.md)
requires choosing an independent subset of R with the following
properties.

* Meet every triple of R.
* Never select a contact on one side and another on the opposite
  side of a wing.
* For each double wing select exactly one of its four contacts.

These conditions suffice. Choose the mate on an unhit side,
giving priority to the shared mate if both sides are unhit.
Every vertex of R is therefore in a residual triple or a
four-contact requirement. Otherwise one could delete it,
give u zero, restore that vertex at zero and reassign the
mates as above. Each residual triple and each four-contact
requirement remains intact on that deletion.

## 2. Two wings require high multiplicities

Take r = 2, so m = 18. Write t(x) for the number of triples
in R containing x. For each side of size two with contacts
i,j the claim in 057zzf gives the bound

    t(i)+t(j) ≥ 4 − [the opposite side is shared].              (1)

Indeed take as pole the mate owning this side. Its four
horizontals are u, the opposite mate, i and j. A required
basis meeting u while avoiding the pole must be the other
wing. One meeting the opposite mate while avoiding the pole
exists just when the opposite side is shared. Every other
such basis counted for 057zzf uses i or j and two rays of R.
In fact no contact can be perpendicular to a second mate.
This counts at least five bases in total, proving (1).

At least one wing must have **both sides of size two**.
If both wings had a singleton side, prescribe the two singleton
contacts zero on R by [051c](../connectivity/051c-sharp-two-zeros.md).
There would be no double wing. The selection obtained would
satisfy all three conditions of §1, a contradiction.

## 3. Finite test for two wings

The [checker](two_wings_23.cpp) first generates all unions of
triples on 18 vertices, allowing isolates. Insert a triple
only at pairwise distances at least four, since an old edge or
a path of length two or three would violate uniqueness of a
completion or exclusion of squares. Reuse the full adjacency
key of 051k to skip repeated graphs. A key coincidence gives
an isomorphism, and the initial triangles are recoverable as
all triangles of the graph.

There are 1248 keys including the empty graph. A vertex of
degree zero must be in a double wing's four-contact requirement.
At most one of each side can have degree zero by (1). Thus
at most four isolates are allowed, leaving 1188 inputs.

Try the sides and shared statuses of the two wings. Take a
double wing first if present, otherwise a wing with two
two-element sides. In each wing use interchange of its sides,
putting a sole shared side first. Distinct sides are disjoint.
There is no edge between opposite sides since that edge
would complete a square through the two mates. Contacts on one
side have no common neighbour among the other rays of R, and
any edge between them must come from the basis at their mate.
Require (1), add u, the four mates and all their contacts,
and reject squares.

For each pattern form the selections of §1. Every selection
must contain some further edge within R. Its endpoints must
have current distance at least four. A pair with a known common
neighbour would form a triple already accounted for, and a
three-step path would make a square.

Choose a minimal list of such additional edges blocking
every selection. Every ray other than u must still have
degree at least three in this reduced graph. Deleting any
one of them allows u zero, since an actual deletion colouring
works for the retained requirements. A ray of lower degree
could then be restored as in §1. Minimality of the additional
edge list also gives each such edge a witness selection
blocked by it alone.

Consequently, when some edges have been imposed, one may
branch as follows.

* Choose a surviving selection. Some possible further edge
  lies within it.
* Alternatively choose a vertex of current degree below
  three. Some possible further edge incident to this vertex
  lies in a surviving selection, by its witness.

Use the shortest list and try every entry. An empty list
excludes the branch. Once all selections are blocked apply
the strict comparison and ordered quadrant tests of 051k,
and then the squared-cosine interval tests.

## 4. At least three wings

For 3 ≤ r ≤ 5 the proof and search of 051k apply directly
with m = 22−2r. The order-24 restriction in that note was
for its stated application. Its proof uses the order only
to set m and the bounds on r,c. All mates here have degree
at most four and all other vertices are essential, giving
both hypotheses used there. In particular this part does
not need (1).

The [checker](many_wings_23.cpp) uses the same generation of
residual triples and four-contact requirements with the new
order. It reuses the conflict search and geometry tests of
051k directly.

## 5. Verification

The following counts for r = 2 use the number c of double
wings. Placements count patterns after installing the mates
and their contacts. The interval column counts graphs still
requiring an interval test after strict comparisons and
the quadrant test.

| c | Placements | Search nodes | All selections blocked | Interval tests |
|---:|---:|---:|---:|---:|
| 0 | 1197875 | 42436635 | 957041 | 28256 |
| 1 | 1729034 | 116198924 | 80237 | 30 |
| 2 | 23377 | 29115 | 132 | 0 |

For r ≥ 3 the columns are the counters of 051k. Initial
patterns count the cases covering R before the second
recursion on extra edges when c = 0.

| r | c | Initial patterns | Search nodes | Quadrant tests | Interval tests |
|---:|---:|---:|---:|---:|---:|
| 5 | 1 | 75 | 1083 | 2 | 0 |
| 5 | 0 | 10 | 12667 | 150 | 0 |
| 4 | 3 | 410 | 478 | 0 | 0 |
| 4 | 2 | 1582 | 9048 | 19 | 0 |
| 4 | 1 | 468 | 223814 | 2080 | 195 |
| 4 | 0 | 31 | 2581227 | 55302 | 562 |
| 3 | 3 | 30504 | 46514 | 42 | 0 |
| 3 | 2 | 31503 | 520575 | 1229 | 1 |
| 3 | 1 | 3851 | 64347239 | 65294 | 3080 |
| 3 | 0 | 119 | 282089193 | 1674908 | 60815 |

No graph survives either check. This proves the theorem.
After verifying 057zzf, compile the two checks from this
folder with assertions enabled. Both directly include the
geometry tests of [degree_four.cpp](../connectivity/degree_four.cpp).
The compiler may warn about the renamed old entry point,
which neither checker calls.

    g++ -std=c++20 -O3 -march=native two_wings_23.cpp -o /tmp/ks-two-wings
    g++ -std=c++20 -O3 -march=native many_wings_23.cpp -o /tmp/ks-many-wings
    /tmp/ks-two-wings
    /tmp/ks-many-wings

## 6. Consequences for small cuts

Consider the full perpendicularity graph of a ray-critical
uncolourable system on N ≤ 31 real rays. The bound just proved
shortens the alternatives of
[054b](../small-cuts/054b-two-vertex-cuts.md)
and [054c](../small-cuts/054c-three-and-four-edge-cuts.md).

For a **two-vertex cut**, restore the two terminals to both
sides. The large side A forces a one by 054b. Hence |A| ≥ 24
and the other side has size at most N+2−24 ≤ 9. Only the
eight-ray Clifton side remains. Its two terminals are both
forced to one on A, their absolute overlap is at most 1/3,
and **N ≥ 30**. At N = 30 each terminal must have degree
at least three in A. A terminal forced to one occurs in a
basis. A degree-two terminal there could be deleted while
preserving the other forced one, since its two neighbours
always allow restoration. This would give a forced one
on 23 rays. In particular at N = 30 the two terminals each
have degree at least five in the full graph.

For a **four-edge cut** with at least four rays on each side,
the smaller side has the following possible sizes. As in 054c,
a crossing basis meets both sides.

| Crossing bases | Size | Further order requirement |
|---:|:---|:---|
| 0 | 6 | N ≥ 30 |
| 1 | 4 or 7 | Size 7 needs N = 31 |
| 2 | 8 | N = 31 |

Indeed in §3 of 054c the side forcing a one now needs at least
24 rays, leaving at most seven for the other side. With one
crossing basis, §4 of 054c gives a side still forcing a one
after its copy of x is dropped. It therefore takes at least
24 of the original rays. With two crossing bases, §5 gives
a two-vertex cut. The Clifton side cannot contain a copy
because both terminals lie outside its bases. Thus the two
copies both lie in A and both have degree two there. This is
impossible at N = 30 by the preceding argument.
