# Two descents need blockers on both sides

Take a finite family of distinct real rays in dimension three,
all perpendicularities and a list of orthogonal triples. Fix a
direction X which cannot receive zero. X can be external in an
uncolourable family. A horizontal is perpendicular to X. Every
other ray besides X is active. The triples are then

* untouched triples of active rays,
* sides (h,u,v) with h horizontal and u,v active,
* wings (X,h,k).

Orient active unit representatives y towards X. Use the height
c(y) = (X·y)² and the direction of their projection onto X⊥.
The two active choices in a side have opposite directions. All
active neighbours of h project along the same unoriented line.

Call a side **strong** if each of u,v has active perpendicular
neighbours z with h·z of both signs. The choice of sign of h is
immaterial. This needs four distinct blockers outside the plane
of X,u,v. If two sides at the same h are strong, they need
eight distinct blockers, since a blocker has only one common
perpendicular with h.

## 1. Six untouched triples

First suppose there are **no perpendicular horizontals**.
At each h with sides and for each of the two directions on its
line let

* a be the largest height of any neighbour of h in this direction
  occurring in an untouched triple, or zero when absent,
* b be the smallest height of the choice in this direction over
  all sides at h.

Write Δ(h) for the sum of (a−b)₊ over both directions, s(h)
for the number of sides at h and f(h) for the number of those
which are not strong.

**Theorem, computer-assisted.** With six untouched triples,

    Σ_h min(6.169 Δ(h), s(h)−f(h)/2) > 1.501,                (1)
    Σ_h Δ(h) > 0.243.

Thus count all sides at the horizontals with a strict descent,
meaning Δ(h) > 0.

* At least **two** sides are counted. At two, **both must be
  strong**. If they have different labels h, each of these
  labels has Δ(h) > 0.081.
* At three, at least one must be strong. In particular if every
  side has a private active choice of degree three, one needs
  **at least four** sides at labels with descents. Here private
  means occurring in just one triple, and degree counts all
  perpendicular neighbours.

With seven untouched triples the right sides in (1) become
0.543 and 0.088. In particular a sole side at the labels with
descents must be strong. Section 4 gives a version allowing
perpendicular horizontals and wings.

This sharpens the two-side condition in
[056au](../base-types/056au-active-angular-selections.md) in the unpaired
case. The counted labels need an actual descent from a ray of an
untouched triple. A descent between side choices alone is immaterial.
The theorem charges **one height drop per direction** even when
many sides need the same repair. There is no order bound.

## 2. Angular selections with no overlaps

Use the construction of
[027b](027b-eight-contexts.md) with the new [table](flanks.txt).
In a row of weight p the nondecreasing function w(c) has knot
values on the grid i/n with n = 108. The activation index e obeys
0 ≤ e < n/2. For e > 0 the function is zero up to e/n.
Choose a row with probability p/P, P being the total weight, and
a uniform azimuth on the circle of circumference 2 in units of π.
Take every active ray whose direction is within strictly less
than λ(c) = w(c)/p of this azimuth. Ignore endpoints throughout.

Here are the verified facts. In every row, when both widths are
positive and c+d ≤ 1,

    λ(c)+λ(d) ≤ D(c,d) = 1/2 + atan √(cd/(1−c−d)) / π,

using D = 1 at c+d = 1 for positive heights. Thus two selected
rays always have positive inner product. Indeed, a nonpositive
product requires c+d ≤ 1 and projected separation at least D.
In particular the probability of hitting an untouched triple is
the sum of its individual selection probabilities, likewise for
the active choices of a side.

Put U = Σ w. The minima L,B of Σ U over three and two
nonnegative heights summing to one, and the maximum slope H
of U, are as follows.

    L =  86784169238787          B =  86210633706120
    P = 100000000000012          H =  85066184569716

Run `python3 -B check_flanks.py` from this directory. The
[checker](check_flanks.py) uses the integer verifier of 027b
with Q identically zero. Since its individual row overlap
terms are nonnegative this proves the displayed width bound
for every row. The minima occur at grid vertices as in 027b.
In particular

    6L + (3/2)B > (13/2)P,         7L + (1/2)B > (13/2)P.

## 3. Combining height drops with repairs

Mark any subset of the horizontal labels with sides. Require an
active choice in every side at these marked labels. Pick at
most three of these sides which are not strong for the repair
below. Write t for the number of untouched triples, m for the
number of sides at marked labels, j for the number picked for
repair.

We claim the necessary inequality

    t(P−L) + (m−j/2)(P−B) + H Σ_unmarked Δ(h) ≥ P.             (2)

Use the angular selection of §2 on the active rays. Retain the
hits in the untouched triples and in the marked sides.
At **marked sides only**, when e > 0 allow width 1 at any
height at least 1−e/n. Such an addition cannot conflict with
a preliminary angular choice since any perpendicular ray has
height at most e/n. Two such additions are also compatible.
Call these enlarged choices preliminary as well.

At each unmarked h with sides, require the following for each
directed projection. If we have selected a neighbour in an
untouched triple, all aligned side choices there must be in the
original angular selection. The arcs are nested, so failure for
this direction costs at most

    (U(a)−U(b))₊ / P ≤ H (a−b)₊ / P.

An enlargement at a marked side cannot cause a new obligation
at an unmarked label, since each active ray has at most one
horizontal neighbour. Retain these aligned choices wherever
needed. The same uniqueness ensures this finishes every
unmarked side whose horizontal has a retained neighbour.

**Repair.** Apply the one-gap argument of
[056ae](../base-types/056ae-blockers-on-both-sides.md) to the
j picked sides. Here it uses strict independence of the initial
selection, without charging individual contacts. On a picked
side choose the endpoint u lacking blockers on a particular
side of its line. Any active ray perpendicular to u in the
plane of X,u is the opposite option v. Let a,b be the row
widths at u,v. If the pair has gaps, they have equal length
1−a−b and both heights exceed e/n by the enlargement above
(or by positivity for e = 0). The widths then agree with §2.
On the gap facing the missing blockers add u. Leave the opposite
gap unrepaired.

This cannot clash with a preliminary selection. The opposite
option v is absent. Any other blocker lies in the opposite
semicircle. Put u at azimuth 0, the blocker at D in (1/2,1)
and the free gap at −r, with a < r < 1−b. The blocker has
width c ≤ b by monotonicity, since its height is at most that
of v. Also c+a ≤ D when c > 0. Indeed its width cannot have
been enlarged, since the height of u exceeds e/n.
So the distances D+r and 2−D−r both exceed c.

For completeness consider clashes between two repairs. Join the
picked sides when their designated endpoints u,y are perpendicular.
Distinct sides on the same label cannot be joined, since y would
be the opposite choice in the side of u. On each edge the shorter
turn between u,y has length D in (1/2,1). It faces the blocked
semicircle at both ends. The signs of the turns to the blocked
semicircles are therefore opposite, giving a bipartite graph.
With at most three vertices this is a forest.

For two repaired pairs with gaps, let the widths be a,b and
c,d, with a,c at u,y. Their blocked gaps intersect in length

    |(a,1−b) ∩ (D−(c,1−d))|,

and the free gaps intersect by the same formula with 2−D
in place of D. The two unreflected intervals have midpoint
sum 1+(a+c−b−d)/2 ≤ 1 since a ≤ d and c ≤ b. Thus the free
intersection is no larger than the blocked one. At any point
the number of edges between pairs with blocked gaps there is
at most the number of such pairs minus one when nonempty.
Integrating shows the sum of blocked gap lengths covers the
union of blocked gaps **and** every repair clash. The bound
remains valid when a pair has no gap.

Each repaired side thus costs at most (P−B)/(2P) overall. Each
other marked side costs at most (P−B)/P. If the sum of these
and the other failure probabilities were less than one, take
a successful selection. Set X zero, each horizontal having a
retained active neighbour zero, and each other horizontal one.
All sides are met. This proves (2).

To deduce (1), choose the smaller term at each label and mark
those using s−f/2. If the resulting sum were at most 1.501,
at most three marked sides would occur, since each costs at
least 1/2. Repair every eligible marked side. This contradicts
(2) since H/(P−B) < 6.169 and (6L−5P)/(P−B) > 1.501.
At seven use (7L−6P)/(P−B) > 0.543 instead. The direct bounds
on Σ Δ follow by marking nothing in (2). For two sides at
distinct labels with descents, mark one and use (6L+B−6P)/H
> 0.081 at the other.

## 4. Perpendicular horizontals

The following version of (2) also works if X itself occurs in
bases. A horizontal pair h,k means two perpendicular horizontals,
whether or not (X,h,k) is required. Such pairs form a matching.
Choose labels to mark subject to two conditions.

1. If both h,k have sides, mark at least one.
2. On any required wing mark at most one.

For a wing with one marked label h, require the other k to
receive one. Drop any Δ(k) term in (2). Instead charge

    U(a₊) + U(a₋)

using the two largest directional heights at k from untouched
triples, with an absent direction contributing zero **cost**.
Indeed these terms pay to forbid preliminary hits of any such
neighbours of k. No repair or required addition on a different
label can use k.

For a wing with neither marked, retain the Δ terms if there
are sides. Let c,d be the maximum heights at h,k respectively
from untouched triples. With either absent no charge is needed.
Otherwise add to (2) the term

    Σ_rows p [min(1,2λ(c)) + min(1,2λ(d)) − 1]₊.

As in 056au, enlarge the angular events to both directions
at the maximum heights. Modulo 1 the resulting intervals
have centres half a circle apart. Their intersection pays
for using both labels in a wing.

With these charges an unfailed selection uses at most one
member of any wing. Give the unused member one. If neither
is used, at most one has sides, so give that one or either
when both lack sides. The same choice works on a horizontal
pair without a wing, where both used is also permitted and
both then get zero. This proves the claimed extension.

In any version one may omit from the blocker test the active
rays outside the following list, once the labels have been
marked.

* Rays in untouched triples and active choices at marked labels.
* At each unmarked label, side choices aligned with at least
  one neighbour in an untouched triple.

No ray outside the list is ever retained. In particular a strong
side needed in (2) needs blockers that can actually participate
in these selections.
