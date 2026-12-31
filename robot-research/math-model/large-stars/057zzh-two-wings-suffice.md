# At most two bases through a forced one on 24 rays with low-degree mates

Take 24 distinct real rays in dimension three with all
perpendicularities and geometric bases. Suppose u cannot
receive zero. Call the other two rays of each basis through
u its mates.

**Theorem under a local hypothesis, computer-assisted.** If
every mate has degree at most four, then **at most two
bases contain u**. The hypothesis only concerns neighbours
occurring together with u in some basis.

The lower bound of
[057zzg](057zzg-always-assign-zero-on-23.md) makes this
system essential at every vertex other than u. Therefore
[051k](../connectivity/051k-degree-four.md) leaves only one
case with more than two such bases. We exclude that case.
No order-18 enumeration beyond four pair contexts is used.
Removing the degree hypothesis by
[051j](../connectivity/051j-five-horizontal.md) would require
further checks.

## 1. Three wings and the remaining triples

In the open case of 051k the three bases through u are
called wings. The six mates form H. Write R for the other
seventeen rays apart from u. Each mate has one or two
neighbours in R, called its side. These six sides are
disjoint. Call a side shared when it has two perpendicular
members, giving a further basis at its mate. At most one
side per wing is shared in this case.

By 051k every member of R occurs in a triple of R. A
colouring giving u zero is equivalent to an independent
selection in R meeting all these triples and avoiding each
pair of members of opposite sides in a wing. Indeed,
choose the mate on an unhit side, preferring a shared side
if both are unhit. Conversely every wing must admit such
a choice. Perpendicularities from u into R are irrelevant
when u receives zero.

Let t count the triples of R and d the shared sides. The
number of geometric bases is t+3+d. For t ≤ 7 we claim

    d ≥ 9−t.                                                    (1)

Suppose first d = 0. Take a mate v and remove the wing at
v. The t+2 remaining bases cover at most 22 rays, since v
and its opposite mate are lost. These are all the geometric
bases on their union. Selecting v while meeting them and
respecting all perpendicularities cannot work, since the
lost rays other than v can then receive zero, giving u
zero. By [027c](../zero-arcs/027c-nine-required.md)
and [056bz](../base-types/056bz-nine-on-twenty-two.md)
this requires t+2 ≥ 10.

If d is positive take v at a shared side and remove both
bases at v. Its opposite mate has no further basis, so at
most 22 rays again remain covered. Now t+1+d ≥ 10 by
the same two results. This proves (1).

## 2. Simultaneously searching real edges and mate contacts

The [checker](three_wings_24.cpp) uses the relabelling,
projection inequalities and ordered quadrant test of 051k.
The following are the changes in the covering problem.

First generate all graphs consisting of the t triples in R.
As in 051k insert triples on vertices at pairwise distance
at least four, allowing infinite distance. Each graph
covering R is an input and the recursion continues from
it. For t ≥ 8 leave all sides open. For t ≤ 7 first fix
9−t shared sides on different wings by (1).

A fixed side consists of two previously unused vertices
in R at distance at least four. A shorter path between
them would use an edge already in a triple, give a second
completion of their edge, or make a square. Add their edge
and a temporary common neighbour recording the side.
For relabelling, mark these temporary vertices with loops.
The marked graph determines both the sides and the initial
triples. Thus an isomorphism preserves all roles, allowing
permutation of the wings. Afterwards install u and its six
mates, making each fixed side a basis with the first mate
of its wing.

Take the independent selections hitting every triple in R
with just these edges installed. Call them rows. Each
must be blocked by a further real edge in R, or by selecting
contacts at opposite mates on a wing. Call these latter
conflicts virtual. Choose a minimal list of additional real
edges and **individual** contacts of mates that blocks all
rows. The fixed sides are exempt from minimality. The
resulting graph, using every triangle present in it, still
forbids u zero. After deleting any vertex other than u an
actual deletion colouring works for this graph. Thus every
vertex except u has degree at least three, and in particular
every mate has a contact in R.

The joint search in §3 of 051k, there used for a positive
number of double wings, works unchanged for this cover.
Each step either blocks a chosen row or supplies a missing
incidence at a vertex of degree below three. Each additional
edge has a row blocked by it alone. Each new contact has a
row blocked only by that wing, with the contact selected
alone on its side. Such a row must still survive before the
edge or contact is added. There are at most two vertices
needing further incidences per witness row. Branch on a
pair of members of a surviving row, adding their real edge
or assigning them to opposite sides of a wing. Virtual
conflicts may use a wing with a fixed side, in which case
only its opposite mate can acquire contacts. No wing may
develop two shared sides.

As in 051k, ban earlier conflicts in the branching list
when trying later ones. Keep only the largest final
conflict matrix under transpositions of initial twins,
testing only differences already decided. At completion
test minimality and vertex deletions, then the geometry.
The final squared-cosine tests use depths 2, 8 and 34.

## 3. Verification

From this directory compile with C++20 and assertions
enabled. The renamed original entry point can give a
warning and is never called.

    g++ -std=c++20 -O3 -march=native three_wings_24.cpp -o /tmp/ks-three-wings
    /tmp/ks-three-wings

Two optional arguments specify an inclusive range of t.
The full check uses 598 keys during generation of the
triples. The starts column counts inputs after any required
sides are fixed.

| t | Triple covers | Starts | Search nodes | Quadrant tests | Interval tests |
|---:|---:|---:|---:|---:|---:|
| 6 | 1 | 28 | 3431389 | 15857 | 2678 |
| 7 | 17 | 822 | 69741120 | 798817 | 42142 |
| 8 | 145 | 145 | 825787962 | 46439684 | 1825950 |
| 9 | 120 | 120 | 65907469 | 4768300 | 142380 |
| 10 | 24 | 24 | 1814954 | 171188 | 5291 |
| 11 | 3 | 3 | 3 | 0 | 0 |

No candidate remains. The three runs for t = 6–7, 8
and 9–11 used about 121, 5569 and 565 seconds of CPU
time respectively.

Together with [057zzi](057zzi-one-wing-and-two-pairs.md)
the conclusion is **exactly two** incident bases at a
forced one on 24 rays whose mates all have degree at
most four. A forced one must occur in a basis, since
its deletion leaves a colourable system by 057zzg.
