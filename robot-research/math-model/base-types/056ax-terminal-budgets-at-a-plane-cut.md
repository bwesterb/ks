# Which terminal values survive a plane cut

Work with a finite family of distinct real rays in dimension
three, all perpendicular pairs and a list of orthogonal triples.
Fix a direction X, possibly absent. Ask for X at zero if present.
Horizontals are rays perpendicular to X. The other rays except X
are active. A basis of active rays is untouched. Write t for
the number of untouched bases.

The [quadrant switches](../connectivity/051l-quadrant-switches.md)
and [winding cover](../connectivity/051n-winding-number.md)
of 051l–n give the following bounds with prescriptions. They
are useful after deleting some of the basis requirements.

* Each **active zero** prescription costs one unit, an active
  one costs three, and either bit on a horizontal costs two.
  Prescriptions in one projection group can cost less together.
  The charge also changes the four occurrence counts in the
  group, possibly making one negative.
* For example, suppose t = 6 and deleting two untouched
  requirements forces a particular active y to one. For each
  active v outside the projection group of y, if v still occurs
  twice in untouched bases, then v must have a horizontal
  neighbour with a perpendicular horizontal mate. After the
  two deletions there is a stronger single-cycle test in §3.
* At equality in the original group bound we obtain four
  specific assignments, each missing exactly one untouched
  basis. For a group belonging to an unpaired horizontal or
  a single free ray they miss **four different** bases.
  Prescriptions can then control which basis is missed.

## 1. Penalties for the four slots

Use the groups of 051l §1. For a horizontal h take its active
neighbours. If h has a perpendicular mate among the horizontals
combine their two groups. Each remaining active ray has a
singleton group. For prescriptions retain even the groups
without active rays.

Orient active rays towards X and project onto its perpendicular
plane. The directions in a group occupy four slots spaced by
90°. For a horizontal, two opposite slots belong to the line
perpendicular to it. When a group has no horizontal take the
direction of its singleton and the other three quarter turns.
Perpendicular active rays have directed separation strictly
between 90° and 270°.

Choose a slot in each group. Give one to every active ray in
its chosen slot. Give h zero if the chosen slot of its group
belongs to the line perpendicular to h, one otherwise. Give X
zero. As long as selected active rays are independent this
respects all perpendicular pairs and meets every basis except
possibly some untouched ones. Indeed, the active choices of a
basis containing a horizontal have opposite directions on
the line for that horizontal. A perpendicular pair of
horizontals gets opposite bits.

Prescribe any bits on the other rays. In each group G mark the
slots whose choice would violate at least one prescription
in this group. Let Z be the total number of marked slots.
This gives the costs above. Several active zeros in the same
directed slot together cost one.

Let uᵢ(G) count occurrences in untouched bases in slot i, cyclic
modulo four. Use

    wᵢ(G) = uᵢ(G) − [slot i of G marked],
    c(G) = Σᵢ (wᵢ₊₁(G)−wᵢ(G))₊,
    K = t−4+Z.

**Theorem.** Suppose no assignment with the prescriptions
meets every basis with X zero. Then

    K ≥ 0,          c(G) ≤ K for every G.

More generally, for any antichain of groups in the order of
[051m §2](../connectivity/051m-cycles-of-quadrant-switches.md)
the sum of c(G) over the antichain is at most K.

Indeed at each quadrant selection the sum of the chosen w
values is at most t−1. It counts the number of untouched bases
met minus the number of chosen marked slots. Over all four
quadrants the sum is 3t−Z. If some groups can independently
switch to their next slots, then in each quadrant take those
switches that improve the sum. The total improvement is the
sum of c(G) for these groups and the final total is at most
4(t−1). This works with negative w. For an antichain, switch
its strict predecessors first as in 051m. The order uses
active perpendicular pairs only and does not change on
imposing prescriptions.

## 2. A cover with the same budget

Use the graph of [051n §3](../connectivity/051n-winding-number.md).
Each group is a clique on its four slots, and each actual
perpendicular pair across groups gives an edge between its slots.
Give slot i of G weight **1+wᵢ(G)**, always nonnegative. Then
there is a multiset of directed simple cycles visiting the
vertices at least to these weights and satisfying

    e + Σ_steps (θ−90°)/90° ≤ K,                                  (1)

where e counts excess visits, θ is the positive directed
azimuthal turn, and either orientation of an edge is allowed.

Indeed with g groups the maximum independent weight is at most
g+t−1. If all groups are represented, the choices meet at most
t−1 untouched bases or include a marked slot. If one group
is missing, at most g−1 unit bonuses are earned and at most
t untouched occurrences are selected by independence. Apply
the weighted covering theorem of 051n §1 and subtract the
weight sum 4g+3t−Z from four times the winding bound g+t−1.

## 3. When deleting two bases forces a one

Assume t = 6 and delete the requirements on two untouched bases,
retaining all perpendicular pairs. Suppose this forces an active
ray y to one, even if the implication only holds with X zero.
Use §1 on the reduced list, prescribing y zero. Now

    t′ = 4,            Z = 1,           K = 1.

Outside the group of y, every unpaired horizontal can have
neighbours in at most one remaining untouched basis. Indeed
its weights occupy only two opposite slots and c is their sum.
The same reasoning applies to a free singleton group. This
proves the example at the start. In the group of y itself,
subtract one from the slot containing y before testing c.

If there are at least two groups with c positive, they must
all occur on **one simple directed cycle of groups** in (1).
Each group with c positive has weights constant plus one on
a proper nonempty cyclic run of slots. The cycle must enter
at the first slot of this run and leave at its last.

This follows exactly as in 051n §4. With only steps inside
groups, each group with nonconstant weights costs at least
one in (1), since forward quarter turns alone give constant
visit counts around the clique. Upon contracting the groups,
each cycle of intergroup steps costs a positive integer since
the angles telescope modulo 90°. Hence there is precisely
one cycle and no excess visits. All internal steps are forward
quarter turns. Balancing the visits in each slot gives the
entry and exit rule. A constant group used on the cycle
leaves one quarter turn before its entry slot. Each step
between groups has turn strictly between 90° and 180°.

An application is a pair of private cubic predecessors of y,
or a direct and an indirect predecessor, in the sense of
[056bh](056bh-cubic-arrows.md). When the two basis requirements
deleted there are both untouched at X, all these tests apply.
They require only the actual perpendicular graph for the
first, incidence-based conclusions, without azimuths.

## 4. Four assignments locating the failure

Return to the original hypothesis that X cannot receive zero,
without any further prescriptions. Suppose a singleton without
a horizontal neighbour or a group of an unpaired horizontal
occurs in exactly t−4 untouched bases. Write G for this group
and D for the **four** untouched bases avoiding it.

There are four independent selections with X zero satisfying
the following properties.

* Each misses exactly one basis, and these are the four
  different bases of D.
* Every active ray of G is selected twice, and every other
  active ray once.
* If G has a horizontal it gets zero throughout. All other
  horizontals get one twice.

To see this rotate the quadrants to put G on the boundary.
Use a half-open convention on every other group. In G include
each active ray in **both** adjacent quadrants. This keeps
independence because active perpendicular pairs are separated
by strictly more than 90°. For G with a horizontal give that
horizontal zero in all four selections. Any basis on it has
two opposite active slots, exactly one now used each time.
All other horizontals use the original rule.

Each untouched basis meets G at most once. Two such rays
in one basis would have opposite projections and their common
perpendicular would be horizontal. Thus every untouched basis
meeting G contributes exactly four selections over the four
quadrants. Every basis of D contributes exactly three and is
missed once. None of the four selections can meet every basis,
so the four failures occur in distinct selections. This proves
all claims.

**Location with prescribed zeros.** Take any nonempty
subcollection J of D. If fewer than |J| zeros are requested
on active rays outside G, some selection missing a member of
J obeys all those requests. Count a zero requested in G or on
a different horizontal as two requests instead. Each request
rules out at most the indicated number of columns. A one
requested in G therefore also occurs in some column missing
a member of any three-element J.

In particular, at t = 6 a repeated ray v with no horizontal
neighbour gives four assignments missing the four untouched
bases outside the two on v. These all have X zero. Each
active y distinct from v occurs once, so **three** of these
four failures are possible with y also zero and one with y
one, regardless of its angle with X.

## 5. Equality at an extra pair

Here is a version that needs only the numbers of contacts.
Use an uncolourable family with all geometric constraints
and T bases. Suppose X,h are perpendicular but have no
common basis. For each ray v let r(v) count its bases, and
k(v) the bases missing v but containing a neighbour of v.
Equivalently count r−1 at its mates and r at other neighbours.

Suppose **k(X)+k(h) = T−4**. Then exactly four bases avoid
all neighbours of X or h. Each of these four requirements
can be omitted separately to obtain a colouring with **both**
X and h zero. If deleting any two of these four requirements
forces y to one, then y must be a neighbour of X or h,
and cannot be either X or h.

Indeed h is an unpaired horizontal at X. Count its neighbours
in untouched bases. A mate contributes r−1, another neighbour
distinct from X contributes r. The common perpendicular rule
prevents any further loss of occurrences to bases touching a
neighbour of X. Thus the group count is

    k(h)−r(X) = T−r(X)−k(X)−4 = t−4.

Apply §4. Any ray besides X,h that is perpendicular to neither
is active outside this group and is selected only once.
Equivalently, two of the four bases cannot be private cubic
predecessors of such a ray in the sense of 056bh.

One can see the same assignments in the orthogonal frame
with axes X,h and their absent common perpendicular. By the
[frame lemma](../../notebook/23-sharper-rules.md) the four bases
are the four interior triples missing different octants.
Among the four selections each interior ray is used on the
omission of the triple missing its octant. Thus deletion of
even one of these four requirements can force an interior ray
to one only if its octant agrees with that omission.
