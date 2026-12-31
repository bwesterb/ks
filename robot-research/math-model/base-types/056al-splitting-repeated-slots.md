# Splitting repeated rays into independent slots

**Hand theorem.** Use a list of orthogonal triples of rays in
dimension three. Impose at most one selection on each perpendicular
pair and exactly one in each listed triple. Optionally prescribe
x at one. Then drop triples through x and discard the slots
perpendicular to x in all others.

The remaining lists of eligible slots are called contexts.
Join contexts to their eligible rays by incidence. Suppose there
is no simple cycle in this incidence graph with an **odd** number
of contexts. Then the original problem admits a colouring if
and only if the following easier problem does.

* Pick one eligible slot per context. Choices for different
  occurrences of a repeated ray are independent.
* Forbid simultaneous choices on **contacts**, meaning two
  perpendicular slots from **disjoint original triples**.

This applies with x prescribed whenever there are at most
**two full contexts**, with arbitrary numbers of binary contexts.
It works in real or complex dimension three. The second half of
the note gives an additional real bound on slot contacts at
two full and seven binary contexts.

## 1. Resolving ties between occurrences

A colouring gives a slot selection directly. For the converse
let each formal choice be the winner of its context, without
assuming these winners come from one order as in
[044](../winner-contact/044-simultaneous-winners.md). Use one
vertex per **distinct winning ray**. Join perpendicular winners.

If winners a,b are perpendicular, every triple won by a meets
every triple won by b. Their intersection must be a or b.
Indeed any other common ray would complete their basis, making
the two triples the same. We can assume all listed triples
distinct by first dropping repetitions or keeping one of the
choices per repeated triple.

Thus either a lies in every triple won by b, or b lies in every
triple won by a. For instance, if one triple won by a omits b,
every triple won by b must contain a. Orient a → b in the first
case and b → a in the second.

A directed simple cycle gives a cycle in the incidence graph.
For each vertex on the cycle take one context it wins. That
context also contains its predecessor. So no directed odd cycle
occurs.

The following elementary construction gives an independent set
of winners covering every other winner by an outgoing arrow.
Take a strongly connected component with no incoming arrows.
If it is a singleton, select it. Otherwise its vertices split
into two classes by parity of directed path length from a fixed
vertex. This is well-defined since we can append a common return
path, and a closed directed walk decomposes into directed cycles
of even length. Every arrow inside crosses the split. Select
one class. Every vertex of the other class has an incoming
arrow from a selected vertex, by strong connectivity.

Delete this component and all outside vertices reached directly
from the selected vertices. There is no edge from the selected
vertices to any vertex left. Repeat. Every context is met by
its winner or by a selected predecessor of its winner. We have
an independent selection, and with x prescribed we can add x
and assign all other rays zero. This proves the equivalence.

## 2. Two full contexts

With x prescribed, two eligible rays in one context span x.
The mate of either is uniquely determined by that ray and x.
Thus binary contexts are disjoint in **eligible** rays. On an
incidence cycle they cannot be consecutive. Three contexts
cannot make a cycle with three distinct joining rays either.
Those rays would be mutually perpendicular, forcing the three
original triples to be the same. An odd cycle therefore needs
at least five contexts, including at least three full contexts.

The argument also applies if there are more full contexts but
their incidence does not admit such odd cycles. For example
with exactly three full contexts the only obstruction to this
reduction is an incidence cycle on five contexts including all
three full ones.

## 3. Seven binary and two full contexts

Now work in real dimension three and suppose the slot problem
is impossible. Retain **any subset** of the contacts keeping it
impossible. Count retained contacts m by pairs of slots, even
if the same rays occur several times. We have m ≤ 31. Indeed two disjoint triples have
at most one contact, by uniqueness of the common perpendicular.
Among the seven binary contexts there are at most sixteen
contacts by the absence of a four-clique in
[027b](../zero-arcs/027b-eight-contexts.md) and the graph bound
in [056ae §1](056ae-blockers-on-both-sides.md). Add at most
fourteen between binary and full contexts and one between the
two full contexts.

**Theorem, computer-assisted.** All slots need a contact. For
all but at most one of the seven binary contexts, **both**
slots need retained contacts on **both** sides of the plane
of the context. Orient the eligible rays towards x when taking
sides. Even at an exceptional context one side has contacts at
both slots. If an exception occurs then m ≥ 15.

The first claim follows from
[027c](../zero-arcs/027c-nine-required.md). Omit the context
of an isolated slot. A colouring for x at one on the remaining
eight triples gives their slot choices. Restore the isolated
slot to obtain a contradiction.

For the other claims we sharpen 056ae by using **table 5** of
027b despite its nonmonotone widths. In the notation of 056ae
let f count the chosen repairs, one or two. Use one repair at
a slot lacking contacts on one side, with at most one repair
per gap of the binary context. We prove

    2L + (7−f/2)B − (8−f/2)P ≤ m C + [f = 2] E/2,                  (1)

with constants

    L = 87405088695,     B = 89216867955,     C = 314758474,
    P = 100000000012,    E = 215623562.

At f = 2 this contradicts m ≤ 31. At f = 1 it contradicts
m ≤ 14. Two deficient contexts would admit two repairs, as
would one deficient on opposite sides at its two slots.

## 4. Paying for the nonmonotone widths

Use units of π in a row of the arc table. Let λ(c) be the
normalised half-width at height c, the squared overlap with x.
As in 056ae at positive activation threshold e/48, change λ
to one from 1−e/48 up. This creates no new simultaneous
selection of perpendicular rays since their other height would
be below or at activation. Use 056ae §3 with **slot** contacts
throughout. An added slot is used in just that one context.
If every context receives a slot and no retained contact has
both ends used, an arbitrary used slot in each context works.

Here are the changes needed in that proof. For a row of weight
p > 0 restrict first to the central interval from e/48 to
1−e/48 with the original endpoints. Set

    w(c) = p λ(c),           g(c) = w(c)−w(1−c).

Let Ω and Γ be the largest drops from an earlier to a later
point in w and g respectively, allowing zero. Let J be the
largest downward slope magnitude of w, again allowing zero.
All are computed at knots or on single segments by linearity.
They bound downward changes on the whole interval [0,1] because
the extensions only jump upwards. The exact checks give

    4Ω ≤ p,        J Ω ≤ .58² p²,        Σ_rows Γ = E.

**One addition and an original slot.** For a contact involving
heights c,d let D be the separation in units of π and put
q = 1−c−d. We need the bound

    λ(d)−λ(1−c) ≤ 1−D.                                             (2)

The left side is at most min(Ω,Jq)/p, hence at most
min(1/4,.58√q). On the other hand by the separation formula
of 027b and 2√(cd) ≤ 1−q,

    1−D ≥ 2 arctan(√q)/π.

For q ≥ 1/4 this exceeds 1/4. For smaller q it is at least
.58√q by arctan t ≥ t−t³/3. This proves (2).

Add the slot of height c on its free gap. With its middle at
zero and the contact at D, this gap consists of angles −t
with λ(c) < t < 1−λ(1−c). The distance 2−D−t is strictly
greater than λ(d) by (2). Thus, exactly as in 056ae, only
the other path can cause an extra clash with the original
arc of the contact. Its price was already paid by the overlap
upper bound in 027b, via the containment argument of 056ae.

**Two additions.** A contact between added slots requires two
different binary contexts. The midpoint sum in 056ae §3 is

    s = 1 + (g(c)+g(d))/(2p) ≤ 1 + Γ/(2p),

since d ≤ 1−c and g(1−c) = −g(c). For s ≤ 1 the old comparison
of free and blocked intersections applies. For s > 1 the free
intersection can exceed the blocked intersection in length by
at most 2(s−1). Indeed the distance of the interval centres
changes from |D−s| to |2−D−s|. Any decrease is at most 2(s−1)
and intersection length is 1-Lipschitz in this distance. There
is at most one contact between the two contexts. Thus the
excess cost is at most Γ/2 in row weight units since the circle
has length two. Summing gives E/2 as in (1).

This completes the modification. As in 056ae the sum of blocked
gap lengths covers their union together with any simultaneous
blocked intersection, so (1) follows by the same union bound.
Run `python3 -B slot_arcs.py` here for the original table and
all extra checks. The [script](slot_arcs.py) gives positive
residuals 626400743 and 492121122 after doubling (1) at the
two excluded values of m.
