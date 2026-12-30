# Avoiding an internal matching edge and two contacts at one shared ray

Take distinct real rays in dimension three, with a list of orthogonal
triples covering the rays. A colouring selects one ray per listed base
and never selects two perpendicular rays. The list is **flat** if every
ray belongs to exactly one or two listed bases. A shared ray belongs
to two. Its extra neighbours are its perpendicular neighbours outside
these two bases.

**Theorem.** A flat list on at most 30 rays is colourable if just one
shared ray h has extra neighbours and it has at most two.

Thus when the count M of [041e](041e-two-extra-ends.md) is two,
two extra ends on the same shared ray are excluded. The other cases
are two different shared rays with one private neighbour each, or a
single extra pair between shared rays. The result uses the local
boundary checks of [041f §1](041f-two-exceptional-edges.md).
Its matching argument is independent of the global conclusion there.

A useful part of the proof has no restriction on the number of
extra neighbours. On the full graph of bases an edge internal to
a nontrivial exposed component can always be avoided when choosing
boundary representatives and completing the matching. Consequently,
if every extra pair involving shared rays is incident with a single
shared ray h, even when some of its extra neighbours are themselves
shared, such an internal h gives a colouring.

## 1. Boundary representatives

Use the graph K having one vertex per base and one edge per shared
ray, including h. It is simple, subcubic and has girth at least five.
Use the decomposition of [041b §1](041b-one-exceptional-ray.md).
The exposed vertices D, which can be missed by a maximum matching,
induce odd factor-critical components F. Their outside neighbours A
satisfy strict Hall expansion to the set of components of D. The
remaining C has a perfect matching.

As in [041 §§2–5](041-shared-rays.md), we can choose one boundary
ray in each component of D with the choices pairwise nonorthogonal.
A boundary ray occurs in exactly one base of its component. We can
match A to distinct components and use the new matching edge in
place of the boundary choice in each matched component, retaining
only private choices in the unmatched ones. Complete the matching
internally after deleting the covered vertex of each component,
and also inside C. The only possible new conflict is a selected
shared ray with a selected extra neighbour. No new private ray
has been chosen. As proved in [041e §1](041e-two-extra-ends.md),
we may require **one** component to retain its original boundary
choice, and prescribe the internal matching in that component.

Here are two size facts we will use. For an odd component of order d
with q boundary rays its ray count is (3d+q)/2. Different components
of D have disjoint ray sets.

| d | Minimum q | Minimum rays |
|---:|---:|---:|
| 1 | 3 | 3 |
| 5 | 5 | 10 |
| 7 | 5 | 13 |
| 9 | 5 | 16 |
| 11 | 3 | 18 |
| ≥ 13 | 1 | 20 |

The first three lines are from 041. In a nontrivial component, every
vertex has degree two or three and q counts its degree-two vertices.
For d ≥ 9 remove one of degree two, then successively a vertex adjacent
to a removed one until eight remain. At most two edges are lost at
each step. There cannot be ten edges among eight vertices. Indeed
strip leaves and isolated vertices and apply the counting argument
of [045b §5](../threshold/045b-odd-cycles.md). A subcubic graph of
minimum degree two, girth at least five and at most eight vertices
with at least two more edges than vertices must have exactly eight
vertices and ten edges. It has no bridge since a bridge would separate
two cycles. Section 5 excludes this graph geometrically. Hence

    (3d−q)/2 ≤ 9 + 2(d−8),        d + q ≥ 14.

Also, an exterior ray hits at most (d−1)/2 boundary rays of a
nontrivial component, where hitting means perpendicularity. Their
vertices form an independent set since adjacent boundary rays
already have a common perpendicular on their shared edge. Use a
perfect matching after deletion of a vertex outside the set.

## 2. Three specified positions in one of two five-cycles

**Lemma.** Take two five-cycle components and three singleton bases.
Allow any three boundary positions P in the first cycle, all five
positions Q in the second, and all slots in the singletons. Independent
representatives exist.

At least 3·(5−2) = 9 pairs (p,q) are compatible. Given any such pair,
delete the singleton slots hit by p or q. No list is empty. Between
two singleton bases at most one pair is prohibited by perpendicularity.
If any such prohibition is missing, add artificial prohibitions so
that some base uses the same slot twice.

If a base uses a slot twice, choose an alternative there if possible.
Failure requires either that slot forced, or the opposite prohibition
forced at both ends. In the first case each p allows at most two q
since q must remove a specified slot. In the second case there are
at most two pairs by [041e §3](041e-two-extra-ends.md). Indeed the
two removed slots at the first forced base must be paired bijectively
with those at the other according to their common blocker. Each
bijection determines the two blockers uniquely. This gives at most
3·2+2 = 8 failures.

It remains to consider actual prohibitions with distinct slots at
each base. Label the bases cyclically, using indices modulo three.
Write L, R, N for their slots so the prohibitions are Rᵢ with Lᵢ₊₁.
As in 041 §5, failure requires two bases forced in opposite orientations
L and R. If any N survives, take it and solve the other two bases
unless their prohibition is forced. Otherwise try all L or all R.

For consecutive bases i and j = i+1, the following are all the
possible ways to force opposite orientations. The last two columns
list the hits of the two blockers on bases i,j, in either order.

| Forced slots | First blocker | Second blocker |
|---|---|---|
| Rᵢ, Lⱼ | Lᵢ, Rⱼ | Nᵢ, Nⱼ |
| Rᵢ, Lⱼ | Lᵢ, Nⱼ | Nᵢ, Rⱼ |
| Lᵢ, Rⱼ | Rᵢ, Lⱼ | Nᵢ, Nⱼ |

The omitted fourth row would need a blocker hitting Rᵢ and Nⱼ.
Their common perpendicular is already Lⱼ. This uses the actual
prohibition. Thus there are at most nine failed pairs in total.

Suppose all compatible pairs fail. Then there are exactly nine and
every row for every i is realized by a different compatible pair.
Each p occurs in exactly three pairs, each q in at most three.
Denote by Xᵢ the unique blocker hitting Nᵢ,Nᵢ₊₁, present in both
the first and third rows. The three Xᵢ are distinct. If two were
equal this blocker would hit all three N slots and occur in six
pairs. Any two Xᵢ have a common hit, so when on the same cycle they
are nonadjacent. They cannot all be on the same five-cycle.

Whenever Xᵢ belongs to Q, the patterns of the three positions in P
on bases i,j must be (L,R), (R,L) and one of (L,N), (N,R). Indeed
all three rows use different P patterns in that case. Thus only
one of Nᵢ and Nⱼ is hit from P. It follows that Xᵢ₋₁ and Xᵢ₊₁
cannot both belong to P. Exactly one of the X belongs to P, say X₀.
It hits N₀ and N₁. The patterns for i = 1 require that it hit R₂,
and those for i = 2 require that it hit L₂. No exterior ray hits
two slots of the same base. This proves the lemma.

## 3. Avoiding an edge inside D

Let h be any internal edge of a component F of D. By 041e §2 some
boundary choice of F is safe, meaning the other vertices of F can
be covered by a matching avoiding h. For a five-cycle three choices
are safe, the two endpoints of h and the vertex opposite h.

We show that independent representatives can be found with a safe
choice in F. If there are at most seven other bases in D, prescribe
a safe choice and apply [025b](../cap-cover/025b-seven-cannot-cover.md)
to those bases. Each odd component has a selected boundary ray by
parity. This covers the case of one nontrivial component. Three
nontrivial components must be three five-cycles with no singletons,
so choose greedily starting with a safe choice in F. At most two
options are lost per previous choice.

Suppose there is one more nontrivial component J and s singletons,
where s ≤ 3 by the table.

* If J has order five and s ≤ 2, fix a safe choice in F. Three
  options remain in J and at most two pairs can fail on the
  singleton lists by 041e §3.
* If F has order five, each choice in J is compatible with at
  least one of the three safe choices. This suffices for s ≤ 1.
  At s = 2 there are at least five choices in J, again enough
  by 041e §3.
* If neither has order five, s ≤ 1 and both orders are at most
  nine. A safe choice in F hits at most four of at least five
  choices in J. The possible singleton can be covered afterwards.
* At s = 3 both have order five. Apply §2 to the three safe
  positions in F.

Retain the choice in F in the matching extension of §1. This proves
the advertised avoidance property.

## 4. The only possible position of the exceptional edge

Suppose a counterexample to the theorem exists. Pass to an
inclusion-minimal uncolourable list, retaining the rays in its
bases and all perpendicularities among them. By 041e we still have
M = 2. A ray still shared has retained both its bases, so M could
not increase. Write x,y for the two extra neighbours of h. Both
are private.

The edge h cannot be internal to D by §3. It cannot join A to D.
Indeed if x or y occurs in our independent representatives, h
does not, and we can forbid h during the extension by strict Hall.
If neither occurs, no new private ray will be chosen. No edges
of A to itself or to C are needed. Hence h lies in C and every
perfect matching of C needs it.

There cannot be independent representatives of D avoiding both x
and y. Thus by parity the bases of D alone already preclude h = 1
with the perpendicularity constraints at h. Every vertex outside D
must now be exposable in K without h. Otherwise deleting that base
would preserve impossibility with h = 0 by [041b §1](041b-one-exceptional-ray.md)
and also with h = 1 by D alone. This contradicts minimality.
When deleting bases one may always keep the rays and their
perpendicularities, since unused rays can be set to zero.

The maximum matching size in K without h is

    Σ_F (|F|−1)/2 + |A| + ν(C−h),

summing over the components of D and writing ν for maximum matching
size. This is attained by matching A to D and completing internally.
It is an upper bound because all edges outside those internal
graphs touch A. Equality requires every vertex of A matched, so
**A is empty**. Every vertex of C is exposable in C−h, whose
deficiency is exactly two. By 041b §1, C−h is a pair of odd
factor-critical components joined by h in C. Together they cost
at least five rays outside D. If either is nontrivial they cost
at least 10+3−1 = 12.

## 5. Using the budget of 25 rays on D

We seek independent representatives on D avoiding both x and y.

* If D has just singleton components there are at most eight.
  With at most seven, prescribe h and use 025b. With eight,
  C has only the two bases of h by the ray budget, so there are
  ten bases in total, excluded by [036](../frame-average/036-ten-bases-always-colour.md).
* Two nontrivial components must be two five-cycles with at most
  one singleton, or have orders five and seven with none. Unless
  a forbidden slot is in the singleton, both boundaries retain
  at least three options. Choose a compatible pair by the
  four-cycle exclusion and then cover the possible singleton.
  If a forbidden slot is in the singleton, first choose one of
  its alternatives. The other forbidden slot cannot be in that
  singleton as h is exterior. After the choice and the deletion
  each cycle still has at least two options. A compatible pair
  exists by the same reasoning.

Suppose there is one nontrivial component F and s singletons,
where s ≤ 5. If q = 1, F costs at least 20 rays, s ≤ 1 and C
consists of just the two bases of h. If the sole choice is neither
x nor y we can use h = 1, choosing a possible singleton slot
compatible with both h and the sole choice. Otherwise use h = 0.
Take the sole boundary choice and a compatible slot in the possible
singleton. The sole choice hits no mate of h, since it is
perpendicular to h and outside its bases. A singleton choice hits
at most one of the four mates in total, since any two have h as
their common perpendicular. Choose a surviving mate in each base.
Mates across the two bases cannot be perpendicular as the perpendicular
within their plane is already in the same base.

Thus q ≥ 3. If neither forbidden slot is in a singleton, fix any
allowed boundary choice and use 025b on the singletons. Otherwise
write k = 1 or 2 for the number of forbidden slots in singleton
bases. These belong to different bases if k = 2.

* With at most two singletons and k = 1, fix an allowed boundary
  choice. The affected singleton still has at least one choice,
  the possible other at least two. This suffices. For k = 2,
  all boundary options are allowed, and at most one can force
  both singletons to the ends of their mutual prohibition, by
  uniqueness of the common perpendicular of the two removed
  alternatives.
* With s = 3 or 4 we have d ≤ 9 or d ≤ 7 respectively, so q ≥ 5.
  At least 3+k boundary choices survive. Use the table of
  [041f §1](041f-two-exceptional-edges.md). With three singletons
  the rows 233/F2 and 223/F3 suffice. With four use 2333/F4
  for k = 1 or 2233/A5 for k = 2. In the latter case among
  five boundary positions some two are adjacent, since an
  independent set in F has size at most three. Their common
  perpendicular is their edge ray in F.
* With s = 5 we have a five-cycle. For k = 2 apply Lemma 1 of
  [041f §1](041f-two-exceptional-edges.md) with two slots forbidden.
  For k = 1 at least four cycle positions survive. They contain
  an adjacent pair and the vertex opposite that edge. Use the
  other part of the same lemma.
