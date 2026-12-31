# Four forced ones need at least 25 real rays

**Theorem, computer-assisted.** On at most 24 distinct real
rays in dimension three, with every perpendicularity and
geometric basis imposed, a colourable system has **at most
three forced ones**.

In particular the exceptional matching partition of
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md)
cannot occur through order 30. The case at order 31
would require four distinct forced ones in a colourable
group of 25 rays.

The proof here imposes no upper bound on the degrees
of the mates beyond the geometric one in
[037](../prescribed/037-horizontal-choice.md).
The checks at eighteen active rays are only those
through four pair requirements, via
[057zzv](057zzv-high-neighbours.md).

## 1. Keeping the bases and thinning the extra edges

By [057zzg](057zzg-always-assign-zero-on-23.md) we may
assume exactly 24 rays. Let F be the set of all forced
ones, with f = |F| ≥ 4. Use all geometric bases.
A mate of a ray is another member of one of its bases.
Z denotes the set of mates of F. Call rays of multiplicity
one private and those of multiplicity two or more shared.

Choose a minimal list of extra edges, meaning the
perpendicularities outside the bases, that still forces
all of F. Each member of F can receive zero after
deleting any vertex other than itself by 057zzg.
Consequently all vertices belong to bases and have
degree at least three, also in the thinned list.
Indeed to restore an uncovered vertex choose zero,
and to restore a degree-two vertex in a basis use
the values of its two mates.

The number T of bases is at least eleven by
[057c](../type-costs/057c-one-and-two-terminal-table.md)
and [056bq](../base-types/056bq-ten-forcing-one.md).
At T = 11 a private member p of F has no shared mate v.
Otherwise dropping the two bases at v leaves exactly
nine geometric bases on at most 22 rays, as both v,p are
lost. By [056bz](../base-types/056bz-nine-on-twenty-two.md)
we could meet them while selecting v. Setting all other
unused rays zero then gives p zero.

**Mate degree in the thinned list.** If the multiplicity
of p in F differs from two, then some mate has degree
five even with just the retained edges.

To verify this apply
[057zzi](057zzi-one-wing-and-two-pairs.md) and
[057zzh](057zzh-two-wings-suffice.md) at p.
Here is why using only the listed contacts is valid.
Suppose the mate degrees in the list are at most four.
Temporarily put back every geometric edge away from p
and all of its mates. The mates still have at most two
outside contacts each. Every triangle of the resulting
graph is an actual basis and all geometric bases remain.
The characterizations of solutions with p zero in terms
of those contacts are exact for this graph. The deletion
tests use solutions of the geometric deletions, which
also work after thinning. All geometric tests on the
retained edges are necessary tests on subgraphs.

In the private case §2 of 057zzi uses a two-zero
obstruction on twenty rays to deduce a third contact
in a side of size two. Such an obstruction here is
itself impossible by
[051h](../connectivity/051h-five-more-rays.md),
since the full system on 24 rays forces a one.
Thus that argument remains valid even when a geometric
contact was omitted. The prescription on at most 22 rays
in §1 still uses all geometric bases on the covered rays,
and prescribing the mate with all its perpendicularities
would in particular satisfy its listed edges.

In the case of at least three bases at p, the proof
of [051k](../connectivity/051k-degree-four.md) uses just
the listed contacts to the mates, freely thinning them
further in §2 there. The lower bound on untouched bases
in 057zzh §1 works as in the private case. The tests in
both notes then run without change. This proves the
mate degree assertion.

## 2. Generating the bases

By §4 of 057zzv we need only 4 ≤ f ≤ 9.
Call bases at F the stars. A member p of F of
multiplicity r has 2r mates, each with a further contact
outside p and its mates. All these further contacts are
distinct by uniqueness of the common perpendicular,
so 4r ≤ 23 and r ≤ 5. All members of Z have degree
at most five by 037, and so occur in at most two bases.

For h star bases, ℓ private members of F and b members
of F of multiplicity at least three, require

    |Z| ≥ max(h, 2ℓ−b, 2h−binomial(f,2)+max(0,binomial(ℓ,2)−b)).

Indeed two centres share at most one mate, and there
are at most b shared mates between private centres by
057zzv §3. Apply this last bound also during generation.
If only private centres remain to be placed, their two
slots per centre can use earlier once-used mates at
nonprivate centres and the as yet unused vertices.
Every further allowed sharing between private centres
saves at most one of these places.

The [checker](four_forced_24.cpp) builds the stars
in decreasing order of multiplicity. New bases use
three vertices at pairwise distances at least four,
allowing infinite distance. Any shorter path would
repeat an existing basis edge, duplicate a completion
or give a square. Use the compact relabelling key of
[057zzt](057zzt-private-ones-on-twenty-five.md) §3.
For f = 4 apply a depth-one squared-cosine interval
test at completion of the stars.

Every further basis has at most one member of Z since
two would force its third member to belong to F.
Generate these remaining bases as in
[057zzp](057zzp-four-ones-on-twenty-five.md) §2.
Specifically generate triangles on the remaining rays
and pair edges to be completed by distinct once-used
members of Z. Assign their completions, suppressing
duplicates under the star symmetries.

## 3. Covering the bad selections

Use the good and bad selections, degree capacity test,
twin swaps and branching method of
[057zzn](057zzn-four-ones.md) §4.
For each still needed edge some surviving bad selection
contains both its endpoints, by minimality. The good
selections must always have intersection exactly F.

In addition to the basic degree bounds we apply the
following tests.

* Respect the upper bound five at every neighbour of F,
  including each one revealed by a new extra edge.
* At every member of F of multiplicity other than two
  require some mate still able to reach degree five
  as in §1. If only one such mate is possible and
  still needs a contact, branch also on its candidates.
* A mate shared between two private centres needs the
  extra edge to a member of F of multiplicity at least
  three by 057zzv §3. That argument uses an actual
  colouring omitting the fifth neighbour if it lies
  outside F. Even in the thinned list the edge is
  needed, as otherwise the same switch succeeds.
* A private slot with another private companion and
  only one extra neighbour cannot point to a private
  member of Z by [057zzj](057zzj-private-mate-contacts.md).
  The bases would have to be disjoint, since the extra
  edge is in no basis.
* Use the degree lists for each separate member of F
  as in 057zzn. In particular no cubic ray can point
  to a member of F.

## 4. Revisiting every high neighbour

Whenever a neighbour v of F acquires its fifth edge
its full geometric neighbourhood H is known by 037.
Apply 057zzv. Require

    Σ_{y in H} (r(y)−1_{vy in a basis}) ≥ 5

with at least three positive terms. This test can also
be applied to potential fifth edges.

Consider the still surviving bad selections containing v.
At each private slot x outside v,H with no further
neighbour other than its mates and possibly members
of H, **some needed edge at x has a witness among
these selections**. To see this take a minimal subset
of the remaining edges of the target blocking just
these selections. Every such edge has a witness here.
Suppose none is at x. In the actual geometry deleting x
admits a solution of the active problem by 057zzv.
Select v and give H zero. With the edges under
consideration, x could be restored by reading its mates.
This would give a surviving selection with v chosen,
a contradiction. The test works also for x in F.

At each step branch on a shortest available list, from
a bad selection or one of the incidence tests. Apply
strict projection comparisons at the terminal graphs
and then the squared-cosine tests at depths 1, 8 and 34.

## 5. Verification

From this directory use C++20 with assertions enabled.
The renamed old entry point may generate a warning.

    g++ -std=c++20 -O3 -march=native four_forced_24.cpp -o /tmp/four-forced
    /tmp/four-forced 4 4
    /tmp/four-forced 5 9

The optional arguments give an inclusive range of f.

The counts are separate for each f. Stars counts
the starting graphs after the star tests and patterns
counts all resulting basis lists passed to the solver.
Starts counts those reaching the extra-edge recursion,
and terminal counts the final graphs before the strict
projection tests.

| f | Stars | Patterns | Starts | Nodes | Terminal | Intervals | Left |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2900 | 13933778 | 13816644 | 284778919 | 82957 | 381 | 0 |
| 5 | 36937 | 7671304 | 7597797 | 78533804 | 19154 | 40 | 0 |
| 6 | 304288 | 3554574 | 3498850 | 25814650 | 8059 | 33 | 0 |
| 7 | 900658 | 1314968 | 1306635 | 8591052 | 4065 | 7 | 0 |
| 8 | 614701 | 549384 | 548565 | 2077444 | 772 | 0 | 0 |
| 9 | 51549 | 48205 | 48194 | 82407 | 0 | 0 | 0 |

The two runs used about 588 and 275 seconds of CPU
time respectively on one core.
