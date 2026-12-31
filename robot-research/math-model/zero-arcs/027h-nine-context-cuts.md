# Nine contexts forcing zero cannot split at a ray or a context

**Theorem, computer-assisted.** Fix a real ray v in dimension three.
Suppose nine required orthogonal triples rule out a colouring with
v assigned 1. Impose at most one 1 in every orthogonal pair and
exactly one in each required triple. By [027c](027c-nine-required.md)
these triples are distinct and miss v. Delete the rays perpendicular
to v, leaving active contexts of size two or three.

1. Split the nine contexts into any two nonempty parts. There are
   **two vertex-disjoint crossing edges**. A crossing edge joins
   perpendicular active rays belonging to contexts on opposite sides.
   Require four different rays, allowing a ray to occur on both sides.
2. Form the graph on the nine contexts, joining two whenever they
   have perpendicular active choices across them. This graph stays
   connected on deleting **any one context**.
3. Pick one context A. For each of its active rays a take any
   subfamily of the other eight triples that rules out v and a
   both receiving 1. Counting the chosen triples with repetitions
   across these subfamilies, at least **ten** uses are needed for
   a pair A and at least **eleven** for a triple A. Their union
   must be all eight triples. Thus at least two or three uses
   respectively must be repeats.

In a KS family with a ray occurring in T−9 of its T required triples,
apply the theorem to the remaining nine. A selection containing v
automatically meets the omitted triples. This test permits arbitrary
multiplicities, arbitrary numbers of rays and all additional geometric
perpendicularities.

The angular input proved below is useful by itself. Any two rays
with absolute inner product **at least 7/8** can be selected together
while meeting any six required triples. This improves the six-triple
threshold 9/10 from [027e](027e-propagating-margins.md). Run
`python3 -B cuts.py` in this folder for the new numerical checks.

## 1. Two rays and six triples

Orient unit representatives x,y to have p = x·y ≥ 7/8. If the rays
coincide use 027c. Select both and remove every triple already met.
At most six remain. A slot perpendicular to either selection is
unavailable. The unit bisector u = (x+y)/√(2+2p) gives every
unavailable slot squared height at most (1−p)/2 ≤ 1/16.

If u occurs in an unmet triple, select u and use 027e at u on
the remaining five or fewer triples, since 37/400 > 1/16. Thus all
remaining slots have well-defined azimuths.

An unmet triple has at most one slot perpendicular to each selection.
If only the ray z remains in one triple, the other two slots are
forbidden one by x and one by y. Expansion in that triple gives

    (x·z)(y·z) = p,          (u·z)² ≥ 2p/(1+p) ≥ 14/15.

Select z. All rays perpendicular to x, y or z now have squared
height at most 1/15. On the other five or fewer triples apply 027e
at u. Its threshold 37/400 exceeds 1/15, so every ray it selects
is compatible with all three initial selections.

Otherwise each unmet triple has at least two available slots.
Use the arc argument of [027b](027b-eight-contexts.md) on the
available rays, with u as pole, as in 027e §3. Orient each ray
of positive height toward u. Zero-height slots are allowed here.
For them use any orientation. Their projected separation from
a perpendicular ray of height below one is exactly π/2.

The [table](six-arcs.txt) and [verifier](cuts.py) give the following
integer bounds in the notation of 027b.

    N = 32,       P = 100000000006,      C = 391911617,
    L = 84361421832,                     A = 84371421833.

Here L/P bounds from below the probability of hitting a full
triple. A/P does the same for two available slots of a triple.
Their heights sum to at least 15/16, so compute A by minimising

    U(i/N) + U(j/N) − Q(i/N,j/N)

over 30 ≤ i+j ≤ 32 and i,j ≥ 0. The domain is a union of grid
triangles, so these vertices suffice. The original upper bound C/P
for the probability of selecting both ends of a contact applies.

There is a surplus

    6 min(L,A) − 5P − 15C = 289856707 > 0.

With fewer triples the estimate only improves by dropping miss
events and contacts. Thus a common selection exists that hits every
unmet triple and has no conflicting pair across disjoint triples.
The ordering argument of 027b gives an independent transversal
using only available rays. This proves the claimed extension.

## 2. A budget for two complementary directions

Write b(j) for the following upper bounds on squared overlap when
two prescribed rays cannot both receive 1 in a list of j triples.

| j | 0,1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| b(j) | 0 | 1/9 | 1/5 | .558² | .69² | (7/8)² | (31/33)² | (1599/1600)² |

Use [027f](027f-two-terminals.md) through four,
[027g](027g-five-contexts.md) at five and §1 at six. At seven and
eight apply 027e to the bisector. A slot perpendicular to either ray
has squared height at most (1−p)/2, giving p < 1−2d with the
thresholds 1/33 and 1/3200. If the prescribed rays coincide,
027c rules out such an obstruction through eight.

For i,j positive with i+j ≤ 9 we have

    b(i)+b(j) < 1.                                               (1)

By monotonicity check splits 1+8, 2+7, 3+6 and 4+5. Also for
i,j,k at least two with i+j+k ≤ 10 we have

    b(i)+b(j)+b(k) < 1.                                          (2)

The largest is 569/576 at 2+2+6. This is where the improvement
at six enters.

For any active ray a put c = |v·a|². Then 0 < c < 1. The direction

    w = (v − (v·a)a) / √(1−c)

is perpendicular to a and has squared overlap 1−c with v. If
one subfamily of i triples rules out v,a and another of j triples
rules out v,w, then c ≤ b(i) and 1−c ≤ b(j). Thus (1) excludes
i+j ≤ 9 when both budgets are positive.

## 3. Crossing edges

Each proper subfamily admits a selection containing v by 027c.
When combining selections retain only v and the selected active
slots in the respective parts. The union will work unless some
crossing edge has both ends selected.

It is impossible for one part to require a particular active ray a
in every selection containing v and the other to rule out v,a.
The former part then rules out v,w for w as in §2, contradicting
(1) with the two part sizes.

If every crossing edge uses one ray a, the two parts cannot both
admit selections omitting a. So one part requires a. The other
cannot admit a selection containing a, even if a is introduced as
an extra prescribed ray. Otherwise both selections contain a,
so neither contains any perpendicular neighbour of a and they
can be combined. This gives the impossible split just described.

A nonempty family of pairwise intersecting edges without a common
vertex consists of the three edges of a triangle. Indeed, after
edges ab and ac an edge missing a must be bc. Every further edge
would have to meet all three. In this case each part must always
select exactly one triangle vertex among its active slots, since
a selection containing none would combine with any selection
for the other part. Their two nonempty sets of possible choices
are disjoint, since agreeing on a vertex would also permit a
union. One part therefore requires a single vertex and the other
rules it out, again impossible. This proves assertion 1, including
the case where there are no crossing edges, in which any two
selections combine.

## 4. Deleting a context

Suppose deletion of a context A leaves two nonempty parts C,D
without any crossing edge between them. Each ray a of the original
triple A must be impossible together with v on at least one part.
Otherwise combine the two selections containing v,a, keeping just
these rays and the local active slots. If a is horizontal both
parts already rule it out.

Neither part can rule out all three choices, by 027c applied to
that part with A. Assign each of the three choices to a part
ruling it out. After interchanging parts we have a single ray a
assigned to C and the other two assigned to D. This a is active
since it must be possible on D. Now D together with A rules out
v,w for w as in §2. Indeed w forbids a, while the other two slots
are impossible in D with v. But C rules out v,a. Their sizes
sum to nine, contradicting (1). This proves assertion 2.

## 5. Counting uses under the choices in one context

Each active a of A can be selected with v when there is at most
one other triple by 027f. Thus every subfamily in assertion 3
has size at least two. The squared overlaps of the active rays
sum to one. Apply (1) or (2) to their subfamily sizes. The union
must contain every other triple, since the union together with A
rules out v and hence needs nine triples by 027c.

This is a computer-assisted proof pending independent review and
formalisation.
