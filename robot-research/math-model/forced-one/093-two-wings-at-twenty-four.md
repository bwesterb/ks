# Exactly 25 real rays to force a one

A colouring in real dimension three selects at most one ray
of every perpendicular pair and exactly one in every orthogonal
triple. Rays are distinct and unoriented.

**Theorem, computer-assisted.** On at most **24** rays every
specified ray can be assigned zero. On **25** rays a ray can
be forced to one.

The lower bound holds with any sublist of constraints. It proves
in particular that two perpendicular forced zeros need at least
**24 rays including the two terminals**. Indeed, if their common
perpendicular is absent, adjoin it and impose the resulting
basis. If present, use the basis already there. In either case
we force a one.

In [the predecessor construction](../base-types/056bh-cubic-arrows.md)
for a ray-critical KS family, deleting any nonempty set of
marked bases in the prescribed order must leave **at least
25 covered rays**. Thus at 29 or 30 rays one loses at most
four or five rays respectively, at any number of bases.
Count a ray lost once all its bases have been marked.

## 1. Two wings

Impose all geometric constraints. Suppose u cannot receive zero.
Use [051t](../connectivity/051t-four-and-five-horizontal.md).
There are 24 rays, exactly two bases through u and every
neighbour of u has degree three or four. Deleting any ray
different from u permits u zero by
[057zzg](../large-stars/057zzg-always-assign-zero-on-23.md).
Hence every such ray is covered and has degree at least three.
This also holds after thinning the pair constraints if u remains
forced, retaining all basis edges. A ray outside bases can be
restored at zero, one with degree two by its mates' values.

Call the two bases wings. The four mates of u in its wings
have one or two neighbours each among the 19 remaining rays R.
Call these sets of neighbours sides and the neighbours contacts.
All four sides are disjoint by uniqueness of the common
perpendicular of any two mates. A side is shared when it has
two perpendicular contacts. These then give a further basis at
its mate. Call a wing double if both sides are shared, heavy
if both have size two. Write c for the number of double wings,
s for the number of shared sides, t for the number of triples
contained in R. The total number of bases is

    T = 2+s+t.

Indeed there are no other pairs among the four mates. Extra
perpendicularities from u into R have no effect when u is zero.

By [057zzg §1](../large-stars/057zzg-always-assign-zero-on-23.md),
giving u zero is equivalent to finding an independent subset
of R that meets all the triples of R, uses no two contacts on
opposite sides of a wing and meets the four contacts of each
double wing. In a double wing the four contacts are mutually
incompatible under these rules. To extend, select a mate on an
unhit side, preferring a shared side if both are unhit.

At least one wing is heavy. Otherwise prescribe zero at one
singleton contact in each wing by
[051c](../connectivity/051c-sharp-two-zeros.md) on R.
Every ray in R belongs to a triple there or to a double
wing's four contacts. Otherwise delete it and give u zero,
restore the deleted ray at zero and apply the extension
rule to reassign the mates. The requirements on R survive
this deletion.

Moreover a shared side cannot have both contacts absent
from triples of R. If its mate v has opposite mate w and
the side is i,j, delete v,i,j. On the 21 remaining rays
give u,w zero by
[057zzm](../large-stars/057zzm-perpendicular-two-zeros.md)
since their common perpendicular v is gone. Restore i,j
at zero and v at one. Thus at most 2c rays of R are absent
from its triples.

## 2. Lower bounds on t

If v has a private opposite mate w, then

    T ≥ 12 + [the side at v is shared].                         (1)

Suppose otherwise. Retain the union of the bases missing v.
At most ten bases remain and they cover at most 22 rays,
since v,w are gone. These are all the geometric bases on
that union. At most three neighbours of v survive, all in
one plane. By the plane version of
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md)
we can give them all zero. Restore v at one and all remaining
lost rays at zero. This also gives u zero, a contradiction.

When c = 2 we have **t ≥ 7**. Otherwise T ≤ 12. Each mate v
has degree four, with at most ten bases away from it. Its 19
active rays are the rays other than v and its neighbours.
Since v must be zero, at least four of the bases missing it
meet its perpendicular plane, by
[091i](../cubic-zero/091i-three-pairs-on-nineteen.md).
If i,j are its contacts and t(x) counts triples of R at x,
the exact number is 2+t(i)+t(j). The two are the other
wing and the shared basis at the opposite mate. Therefore
the eight contacts together have at least eight incidences
in R's triples, the eleven remaining rays at least eleven.
This exceeds 3t.

The resulting ranges are

| c | s | Minimum t | Allowed number of rays outside triples of R |
|---:|:---|---:|---:|
| 0 | 0 or 1 | 10 | 0 |
| 0 | 2 | 9 | 0 |
| 1 | 2 or 3 | 8 | 2 |
| 2 | 4 | 7 | 4 |

## 3. Finite check

Use [two_wings_24.cpp](two_wings_24.cpp), reusing the
relabelling key and the geometry tests of
[051k](../connectivity/051k-degree-four.md). Use assertions
and C++20. From this directory run

    mkdir -p "$HOME/tmp"
    export TMPDIR="$HOME/tmp"
    c++ -std=c++20 -O3 -march=native two_wings_24.cpp -o "$TMPDIR/wings24"
    for c in 2 1 0
    do
        "$TMPDIR/wings24" "$c" || exit 1
    done

Start with the union of the triangle edges in R. Add triples
on three vertices at pairwise distances at least four, keeping
one graph per full adjacency key. This gives 3,153 graphs on
19 vertices including the empty graph. Of these, 3,062 have
at least five triples and at most four isolated vertices.
The optional argument `list` outputs these diagrams without
trying the wings.

Apply §2 and the projection test `strict`. Attach the heavy
wing first, giving priority to a double wing. Order sides with
the shared one first if exactly one is shared. No two contacts
on one side may have a common neighbour in R. Across the two
sides of a wing there can be no perpendicular pair because
it would make a square. Insert an edge within each shared
side, all four mates with their contacts, and both wings.
Reject squares throughout. Retain only placements satisfying
the coverage conditions of §1.

Here are details on the relabelling within a fixed graph of
triples. Two vertices with identical neighbours apart from
one another may be exchanged. These twin classes admit all
permutations. Use the smallest unused members in each class
successively in the first two sides, then the last two.
For equal sharing status, choose the side with smaller bit
mask under normalisation using the currently available twins.
Removing its vertices from availability can only increase
the normalised mask of the other side. This justifies the
comparison in the program. If wings are interchangeable,
first minimise the mask of the union of a wing's sides over
all twin permutations and the two wings. The ordered choice
of sides still realises this least union, since consecutive
members of each twin class are used. The second wing's union,
normalised as if all twins were still available, cannot be
smaller.

Enumerate independent selections in R by branching on an
unmet requirement of smallest remaining size. It suffices
to stop as soon as every requirement is met, since any
further choices are optional. Every selection found must
be blocked by an extra perpendicular pair within it.
Additional edges must have endpoints at distance at least
four, since no new triangle or square is allowed.

Keep an inclusion-minimal list of blocking edges. Every
member is the unique blocker of some generated selection,
so if a vertex still needs an edge for its degree bound,
a new edge incident to it must occur in a still unblocked
selection. Use the smaller of these branches and the branches
on unblocked selections, omitting earlier alternatives at
subsequent siblings. In addition to degree at least three
use [057zzj](../large-stars/057zzj-private-mate-contacts.md).
If a contact of a private mate is itself private in a triple
with another private slot, its degree must reach four even
after thinning. This is the mask `core` in the program.

On reaching the degree bounds and blocking all selections,
test the projected inequalities at every pole and the cyclic
order of projected groups at u by 051k. The latter uses only
contacts and their neighbours in R. All are nonorthogonal to
u. A contact perpendicular to u would complete its mate and u
a second time. A neighbour of that contact perpendicular to u
would give a second common perpendicular of the contact and u.
Finally apply the [squared-cosine interval test](../squared_intervals.hpp)
at depths 1, 8, 34.

| c | Wing placements | Search nodes | Leaves before projections | Interval inputs | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 0 | 1,141,399,081 | 3,552,196,874 | 178,626,909 | 1,777,716 | 0 |
| 1 | 261,716,057 | 5,488,792,125 | 161,287,524 | 479,266 | 0 |
| 2 | 10,010,097 | 357,598,609 | 9,015,937 | 9,511 | 0 |

## 4. Sharpness

In the repository's [25-ray example](../../experiments/forced-rays/always-1-on-25.txt)
the forced one is (1,0,0). Using integer inner products there
are 54 perpendicular pairs and fourteen bases. All 25 rays
are covered. Branch on a slot of the first unhit basis,
forbidding perpendicularities to earlier choices. This gives
eight colourings and all eight select (1,0,0).
[check25.py](check25.py) reproduces these counts.
