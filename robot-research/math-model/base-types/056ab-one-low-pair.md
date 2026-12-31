# At most one low pair around a threefold ray

Take 29 or 30 distinct real rays in dimension three. Require all
perpendicular pairs and all geometric bases. Suppose the family
is ray-critical uncolourable with exactly twelve bases, and a
ray x occurs three times. By
[056v](056v-two-nonorthogonal-high-stars.md) and its inputs
all other rays are private or ordinary, occurring once or twice
respectively. Make two further hypotheses.

1. Every ordinary neighbour of x is a mate of x.
2. Each basis at x contains at most one ordinary mate.

Take the nine bases missing x. Delete all rays perpendicular
to x, leaving the **active** choices. A **pair context** is a
basis F = (h,u,v) in this list with h perpendicular to x.
The **full contexts** have all three choices active. Use the
contact degree of [056aa](056aa-repairing-active-pairs.md),
counting distinct perpendicular active partners that can be
taken in disjoint bases of the nine. Call F **low** if u or v
has contact degree one.

**Theorem, using earlier computer-assisted bounds.** There is
at most **one** low pair context. No new computation is needed.

In particular, for two different pair contexts and any choice
of one active endpoint from each, at least one of the chosen
rays needs two contacts. For a private active ray these must
both be extra neighbours, since it has only one basis.

## 1. Active choices and missing contacts

Let b count pair contexts and H ordinary mates of x. The b
rays h are distinct, since each is either a mate with just
one further occurrence or a private extra neighbour of x.
They are pairwise nonperpendicular by hypothesis 2. Thus

    H ≤ 3,       b = k(x) ≤ 4,       q = 34−n−H ≥ 1,

where q counts active ordinary rays. Use
[024d](../single-centre/024d-five-untouched.md) for b ≤ 4.
Let m count the active contacts, U the disjoint pairs of the
nine bases without active contact and M the total number of
active extra neighbours at the q rays, counting both ends if
both are ordinary. By 056aa,

    m + U + M ≤ 36−q.                                          (1)

We have M ≥ 1 at q = 1, and M ≥ 2 for 2 ≤ q ≤ 4.
Indeed draw the graph of intersections of the nine bases, with
one edge per ordinary active ray. It has no triangles or squares,
by uniqueness of the common perpendicular and multiplicity two
at the crossings. In the stated range this gives a forest. Each
edge incident with a leaf forces an active extra neighbour at
the crossing. To see this, omit the occurrence away from the
leaf and colour the other eight bases with x selected by
[027c](../zero-arcs/027c-nine-required.md). If the omission
was missed, erase any private active choices at the leaf
and select the crossing. Without an active extra this works,
a contradiction. With at least two edges a forest has at
least two different edges incident with leaves.

For a pair context F, let D(F) count its missing contacts in U.
Let G(F) count all bases untouched by F, meaning disjoint from
F with no geometric contact. These are among the nine since
all bases through x meet a neighbour of h. Write G₉ for the
total number of geometrically untouched pairs among the nine.
Define

    l(F) = Σ r(z)  over extra neighbours z of h other than x,
    L = Σ l(F)     over pair contexts F.

All occurrences counted in l(F) are in full contexts. Indeed
any active ray has at most one neighbour perpendicular to x,
and the h of the different pair contexts are nonperpendicular.
Each such occurrence accounts for a separate missing active
contact by uniqueness of the contact between disjoint bases.
An extra neighbour and h have disjoint incident bases here,
as an intersection would complete them to a common basis.
Consequently

    D(F) = G(F) + l(F),            U = G₉ + L.                      (2)

Use [Rule B](../../notebook/23-sharper-rules.md), as in
[056v §4](056v-two-nonorthogonal-high-stars.md). A slot has
one side ray per extra neighbour and per shared mate outside
the basis in question. If l(F) = 0 then h has just one
side ray, namely x, by hypothesis 2. Hence G(F) ≥ 2. For a
low F, its endpoint of contact degree one has at most one side
ray, since each such side ray gives an active contact as in
056aa §4. Therefore

    G(F) ≥ 2 for low F,       G(F) ≥ 3 for low F with l(F) = 0.

Each low F now has D(F) ≥ 3. Suppose there are two low pair
contexts, called F₁,F₂, leaving seven bases R. Their counts
can overlap by only one. Hence

    U ≥ 5,                       G₉ ≥ 3.                          (3)

If U = 5, each of F₁,F₂ has exactly three missing active contacts,
they miss each other and every disjoint pair in R has an active
contact.

## 2. Small values of q

By 056aa we have m ≥ 30,29,27 at b = 2,3,4 respectively.
For b = 2, (1) and (3) contradict q ≥ 2. For b = 3 they
require q = 1, M = 1, U = 5. For b = 4 they require either
q = 1, or q = 2 with M = 2 and U = 5. In both of the
remaining q ranges three disjoint bases among the nine cannot
supply an orthogonal triple of one ray each. Such a triple
would be a further basis among the nine and need three ordinary
active rays.

We use [057e](../frame-cliques/057e-seven-dense-frames.md).
If every disjoint pair in R has a geometric contact and there
is at most one sharing pair in R, there is exactly one, with
its shared ray handling three of the five contacts of either
basis.

When q = 1 and M = 1 this is impossible. The sole active
ordinary ray would be in both its bases in R. Its active extra
neighbour can occur just once, as can any neighbour perpendicular
to x among the nine, and there is at most one such neighbour.
No mate occurs elsewhere among the nine. Thus it can handle
at most two contacts. In particular b = 3 is excluded.

## 3. One active ordinary ray

Here b = 4, n = 30, H = 3, and U ≤ 8−M ≤ 7. Call the sole
active ordinary ray z. If an ordinary h in F has two private
mates in F, then l(F) ≥ 1. Indeed its only shared mate is x,
so h needs an extra neighbour by 056v §1.

First suppose z occurs in a pair context A. Its other occurrence
must be in a full context by uniqueness of the common
perpendicular with x. Among the remaining eight disjoint
bases at least four geometric contacts are missing, by
[057k](../frame-cliques/057k-eight-frames-and-four-more.md).
Thus

    4 + G(A) + L ≤ U ≤ 8−M.

At least two of the ordinary h already give L ≥ 2 away from A.
If M = 1, A is low. Indeed z has no shared active mate, so its
contact degree is one. Hence G(A) ≥ 2 and the display fails.
If M ≥ 2, the display forces L = 2 and l(A) = 0, again giving
G(A) ≥ 2.

Now suppose z occurs in two full contexts. The five full
contexts are the untouched bases at x. By
[051l](../connectivity/051l-quadrant-switches.md), z belongs
to a paired projection group of weights 2,1,1,1. In detail the
weight at z is at least two, the spread is at most one and the
total is at most five. Thus all four quadrants occur, giving
a pair of perpendicular mates of x. One is an ordinary h since
H = 3. Two opposite quadrants contribute to this h, so at
least two full contexts contain its neighbours. These cannot
be mates of h. Thus its l is at least two. The other two
ordinary h each give at least one, so L ≥ 4. Now (2) and (3)
force U = 7, M = 1, G₉ = 3. All three geometric misses involve
F₁ or F₂. Hence R has all geometric contacts, already excluded
for q = M = 1.

## 4. Two active ordinary rays

Here b = 4, U = 5, M = 2. Each active ordinary ray has exactly
one active extra neighbour, by the leaf argument. Both rays
occur twice in R. Otherwise R has at most one sharing pair.
By 057e it has exactly one, with a shared ray handling three
contacts. All must be active since U = 5. Its single active
extra neighbour can occur at most once in R. A mate making
a further contact would have to occur twice in R, impossible.

For each of the two pair contexts A in R, l(A) = 0. Otherwise
a contact would be lost to a full context, all of which are
in R. Hence G(A) ≥ 2. The only possible missing contacts are
to F₁,F₂, so both are missing. Thus all three missing contacts
of either low pair context are to the other pair contexts.
It follows that l(F₁) = l(F₂) = 0 too.

Neither low pair context has any ordinary active choice, since
both ordinary active rays already occur twice in R. Its h cannot
be ordinary by the extra-neighbour requirement of §3. Hence
both low pair contexts have a private h with sole extra neighbour x.

Omit these two bases. An ordinary mate of x exists since
H = 34−n−2 ≥ 2. Both its occurrences remain. Select this mate
and colour the other eight bases by 027c, so x is zero. Now
restore each omitted basis if missed by selecting its h. The
two h are nonperpendicular and have no further extra neighbour.
This gives a colouring, the last contradiction.
