# At most two distinct predecessor pairs at order 29

Consider a ray-critical KS family of 29 distinct real rays with
exactly twelve geometric bases. Impose all perpendicularities
and all these bases. A private ray occurs once, an ordinary
ray twice. Each degree-three private ray is an arrow source.
Its only neighbour outside its basis is its target.

**Theorem, computer-assisted.** There are **at most two**
distinct two-basis predecessor sets at nonmutual targets.
If two occur they have a common basis. This excludes both
the triangle and the three-edge star in
[056bh](056bh-cubic-arrows.md).

Use [056bn](056bn-four-pair-cost.md) first to eliminate loose
bases and private targets from a hypothetical triangle. Only
28 incidence forms remain. The finite check needs neither
angle estimates nor interval tests beyond the cited results.
Section 5 excludes the three-edge star by hand using the
additional size bound of [056bq](056bq-ten-forcing-one.md).

## 1. Three ordinary targets

Suppose there is a triangle of predecessor sets with bases
A₀,A₁,A₂. Choose three witnessing targets X₀,X₁,X₂, numbering
them so that the predecessors of Xᵢ are the two other bases.
By 056bh §2 all six arrows are direct. Thus Aᵢ consists of
two private cubic sources pointing to the other two targets
and a third slot sᵢ.

Let R be the union of the nine remaining bases. Every colouring
of R must select at least two of the three targets. Each
target belongs to R. By 056bh §2 the three targets are pairwise
nonorthogonal. No vertex of R is perpendicular to two targets.
Indeed such a vertex lies in a basis and could be selected by
[027c](../zero-arcs/027c-nine-required.md) on the other eight.
Every neighbour of a target is private in the original family
by 056bh §1.

Every target is ordinary. To see this, degrees of occurrence
are at most three by 027c. Each threefold ray has a mate
occurring in another basis by 056bn §3. Also the ten bases
outside the predecessors of a target force it to one.
They cover at most 25 rays since four private slots were
lost. By 056bn §3 a private target would need 26.

In particular any pair of targets has total remaining
multiplicity at most four, so 056bn gives |R| ≥ 23. Six
private sources have been lost. Thus |R| = 23, no source
basis is loose, and every sᵢ lies in R. The sᵢ are distinct.
Indeed each pair of source bases has two different arrows
to one common target. If they shared a slot, their two
sources in these arrows would have two common perpendiculars.

## 2. Two possible configurations of target bases

The only target which can be sᵢ is Xᵢ. At most one such
coincidence is possible. If s₀ = X₀, the projections of
X₁,X₂ on the plane normal to X₀ lie on perpendicular axes,
those of the sources in A₀. For unit representatives,

    X₁·X₂ = (X₁·X₀)(X₂·X₀).

A second such equality would give the square of a dot
product of distinct targets equal to one, since their dot
products are nonzero.

The bases through the targets in R are disjoint stars, with
all mates private also in the original family. No sᵢ can be
a mate. This leaves the following exterior bases.

* With no coincidence there are three exterior bases on
  eight rays. Two share one ray, the third is separate.
* With s₀ = X₀ there are four exterior bases on ten rays.
  They have either one ray occurring three times or two
  rays occurring twice. In the latter case the two pairs
  of intersecting bases are disjoint or have one basis
  in common.

Assign all remaining sᵢ to distinct exterior rays. No ray
may have multiplicity above three, and at most one has
multiplicity three by [056v](056v-two-nonorthogonal-high-stars.md).

## 3. Necessary residual contacts

Among R keep the nine triples and a minimal set of their
extra pairs which still excludes all independent transversals
using at most one target. This retains the crucial test at
each of the nine bases.

**Slot test.** Fix a ray u in a basis B of R. Assume no
other residual basis through u contains a repeated nontarget
different from u, where repetition refers only to the nine.
Then u needs a retained extra neighbour in R which is not a
target.

Indeed choose two targets to exclude. If u is itself a
target, exclude the other two. Otherwise include among the
two excluded targets the unique target adjacent to u, if
present. Select the common perpendicular of the two targets
on the other eight bases by 027c, adjoining that perpendicular
if needed and then discarding it. This gives choices on the
other eight avoiding both targets. Since the choices use at
most one target, B must be missed.

If there is no such retained extra neighbour, select u now
and erase conflicting choices. Only mates in other residual
bases through u can be erased. Each is a nontarget, since
all adjacent targets were excluded, and occurs just once
among the nine bases by assumption. Every erasure thus
leaves its basis met by u. This would give an independent
transversal in the retained system, a contradiction.

## 4. Search and reproduction

Keep the original 29 rays, all basis edges and the six
arrows as the initial graph. Extra pairs to add have both
ends in R. Disallow new triangles and squares. A target
may not have a nonprivate neighbour, and no ray in R can
be adjacent to two targets. With r(v) the original number of
occurrences, set

    k(v) = Σ_mates w (r(w)−1) + Σ_extra neighbours w r(w).

Impose k(v) ≤ 7−r(v) and k(v)+k(w) ≤ 8 on extra pairs by
[056v §1](056v-two-nonorthogonal-high-stars.md). The bounds
still apply after omitting extra edges.

For each independent transversal of R in the initial graph
using at most one target, form the list of extra pairs that
could kill it. Branch on a shortest unhit list, excluding
earlier options in later branches on that list. Allow also
the requirements of §3 as branching lists. Each chosen edge
must be the unique hit on some actual transversal list by
minimality, even if a different list forced its presence.

Two small symmetries can be used without choosing a canonical
ordering of the whole graph. In one basis its private
nontarget slots in R can be swapped when both occur only there
in the original system. Also a target with two residual bases
can swap the two pairs of private mates. For a solution choose
the lexicographically largest adjacency matrix over these
permutations, reading rows and columns in decreasing order
of vertex index. Then

* of two interchangeable private slots the higher index has
  the larger maximum extra-neighbour index, treating no
  neighbour as −1,
* for two interchangeable pairs of mates, sorted in this
  way, the later pair has the larger such maximum.

Indeed all extra-neighbour sets being compared are disjoint,
by the common perpendicular in the basis or at the target.
Every outside index lies either above or below the swapped
block. A larger maximum at the lower slot would improve the
matrix on swapping, either at the row of this outside maximum
or at the higher slot's row. The same proof works for a pair
of blocks. If a lower slot has a chosen neighbour, require
a still higher neighbour at the upper slot whenever this
condition has yet to be met.

Run `python3 -B predecessor_triangle.py` here with assertions
enabled and a C++17 compiler. The [driver](predecessor_triangle.py)
keeps one representative of each placement of the sᵢ under
permuting the exterior bases preserving the multiset of
incidences, swapping equal incidence slots, and permuting the
remaining targets with their corresponding source bases.
The [checker](predecessor_triangle.cpp) uses indices 0,1,2
for the targets, 0 to 22 for R, and the final six for the
sources, two per source basis.

| Coincidences | Forms | Nodes | Obstructions |
|---:|---:|---:|---:|
| 0 | 9 | 2,723 | 0 |
| 1 | 19 | 606,215 | 0 |

## 5. Excluding the three-edge star

Suppose three predecessor pairs AB₁, AB₂, AB₃ occur.
Take distinct targets X₁,X₂,X₃ witnessing these pairs. By
056bh §2 the centre basis A uses three distinct private
sources, one for each pair. The two predecessors of each
Xᵢ lose at most four rays by 056bq. Thus each Bᵢ has
precisely one private slot bᵢ.

All six arrows are direct. Indeed an indirect step from A
into Bᵢ would have to hit the private source bᵢ, whose only
extra neighbour is Xᵢ. The source from A cannot itself be
this target, since the target must survive the deletion
of both bases. No arrow enters a private slot of A by
056bh §2. Write aᵢ for the source in A, so aᵢ and bᵢ
point to Xᵢ.

As in §1 each Xᵢ is ordinary with only private neighbours.
Indeed its ten bases after deletion cover at most 25 rays.
The targets are pairwise nonorthogonal because they are
shared. Each occurs in two bases with two private mates.
These are six distinct bases, disjoint from one another
apart from their centres. None is A or a Bᵢ. Moreover
**no mate of Xᵢ is perpendicular to another target Xⱼ**.
Otherwise in the nine bases outside A,Bᵢ,Bⱼ select that
mate by 027c, since it already meets one of the nine.
This gives Xᵢ = Xⱼ = 0, contrary to 056bh §2.

### The remaining five bases form a path

There are twelve bases in all. Besides A and the six bases
at the targets, the five others include B₁,B₂,B₃.
Call the last two C,D. All remaining shared incidences
lie in these five bases. Their repetition excess is
36−29−3 = 4.

Form a bipartite graph on these five bases and their shared
rays, joining incidences. It has no cycle. A cycle using
two bases would identify them. One using three would make
the three joining rays a basis, also identifying the bases.
Four would give a square of rays. A cycle using all five
would require repetition excess at least five. Thus it is
a forest, and the excess of four makes it a tree. It has
at most four shared rays, hence at most eight incidences.
The Bᵢ need two each, and C,D need at least one each. Thus
there are exactly four shared rays, all ordinary. After a
permutation of indices the bases form the path

    C — y₀ — B₁ — y₁ — B₂ — y₂ — B₃ — y₃ — D,

with Bᵢ = {yᵢ₋₁,bᵢ,yᵢ}. Nonconsecutive y's are
nonorthogonal. At distance two in the sequence this follows
from the unique completion of two perpendicular rays,
and at distance three from the absence of a square.

### Three independent selections

Select X₁,X₃,a₂ throughout. First add y₀,y₃,b₂. This is
independent since targets have only private neighbours,
the sources have only their designated extra neighbours,
and y₀,y₃ are nonorthogonal. Only the two bases at X₂
remain. Their pairs of mates have no conflicts across
the two pairs. Only y₀,y₃ can block these mates, and
each hits at most one by uniqueness of the common
perpendicular with X₂. Consequently one pair p,q in a
basis at X₂ must satisfy

    y₀ ⟂ p,        y₃ ⟂ q.

Next add y₁,y₃ to X₁,X₃,a₂. Only C and the two bases
at X₂ remain. Neither y₁ nor y₂ hits any mate of X₂,
as each already shares b₂ as common perpendicular with X₂.

Suppose a private slot c in C is available. It cannot
hit p since both are perpendicular to y₀, and the
completion of c,y₀ is the other private slot of C.
Thus take c and p, then a mate in the other base of
X₂ avoiding c. This works since y₃ already hits q.
Therefore **both** private slots of C are blocked.
They cannot be hit by y₁ by uniqueness of completion
with y₀. Nor can X₁ hit either, by the square through
X₁,b₁,y₀ and that slot. Only X₃,y₃ remain as possible
blockers, each hitting at most one slot. Thus y₃ hits
a private slot c of C.

Finally add y₀,y₂ to X₁,X₃,a₂. The reversed argument
gives a private slot d of D hit by y₀. Now y₀,c,y₃,d
form a square, the final contradiction.
