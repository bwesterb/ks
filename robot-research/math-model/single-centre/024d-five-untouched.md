# Every ray leaves five untouched bases on at most 30 rays

**Theorem.** In an uncolourable set of at most 30 distinct real rays
in dimension three, removing all neighbours of **any** ray v leaves at
least five bases. Count all orthogonal pairs and all orthogonal triples.

This is a computer-assisted strengthening of
[rule 1](../../notebook/22-colouring-rules.md) in the size range
relevant to the 31-ray conjecture. The vertical ray in Conway–Kochen
31 shows why the size cutoff matters. We do not assume criticality,
coverage by bases or any bound on the number of bases. The theorem
does not by itself prove a 31-ray lower bound.

There are two steps. The first is a short general rigidity lemma for
every order. The second extends the word argument of
[024c](024c-conway-kochen-rigidity.md) to one additional horizontal
pair. Its finite checks in [sectors.py](sectors.py) and
[sector_bounds.py](sector_bounds.py) use standard Python with exact
integer arithmetic. To check the entire chain run

    python3 -B paths.py
    python3 -B sectors.py

## The four untouched bases always form a single orbit

This section has **no size or multiplicity restriction**. Put v
vertical. Call its neighbours horizontal and a base avoiding v and
all horizontals untouched. Assume there are exactly four untouched
bases. For a nonhorizontal ray other than v write (b,1) for a
representative, with b a nonzero planar vector. Its direction is
**oriented**, so b and −b count separately.

Take a generic open sector of width 90° in the horizontal plane.
Select a nonhorizontal ray when its slope b points into that sector,
a horizontal ray when one of its two directions does, and give v
zero. These choices never conflict. Each base through v has exactly
one selected horizontal. In a base with one horizontal and two
nonhorizontal rays, the latter slopes are opposite in direction on
the line perpendicular to the horizontal. Again exactly one ray is
selected.

Consequently the sector meets at most three of the four untouched
bases. Each contributes at most one ray, since its three slopes
have pairwise dot product −1. Counting with multiplicity there are
twelve slopes, so a uniformly rotated sector contains **three on
average**. It follows that every generic sector contains exactly
three. As a boundary passes a direction the number leaving therefore
equals the number entering at its quarter-turn. The multiset of
twelve directions is invariant under the quarter-turn.

An untouched base cannot use two directions from the same
quarter-turn orbit. Perpendicular slope directions would have dot
product zero. Parallel directions would force the three rays of the
base into a plane, using the dependence Σaᵢpᵢ = 0 from 024c. Each
orbit thus occurs at most four times across the four bases and, by
invariance, exactly four times whenever it occurs. There are exactly
three orbits of directions, each used by every untouched base.

By [rule V](../../notebook/23-sharper-rules.md) every untouched ray
is perpendicular to a mate of v, since removing that ray would leave
fewer than four untouched bases. Thus the three direction orbits give
three actual horizontal pairs through v. The
[orbit lemma](../incidences/023-two-stars-impossible.md) applied to
these three pairs shows that the untouched bases are **E, RE, R²E,
R³E**, for R the quarter-turn about v. This also fixes the lengths
of all twelve slopes.

## At most one extra horizontal pair can matter

Use the nineteen core rays from 024c. A horizontal pair outside the
three just identified is called additional. When setting v to zero,
if only one member of an additional pair belongs to another base,
select that member. If neither does, select either. Such choices
cannot block an orbit ray, since it is perpendicular to just one
horizontal. Select all unpaired horizontals as well.

The only additional pairs still to consider have **both** members in
further bases. Such a pair uses two new horizontals. At each member
there is also a binary pair of slopes q and −q/|q|² on the planar
line perpendicular to that member. All four of these rays lie outside
the core. Binary pairs at different horizontals are disjoint, since
a nonzero slope determines its perpendicular horizontal. Each such
additional pair therefore consumes at least six further rays.

At most one fits on 30 rays. With none, the completion argument
of 024c applies unchanged to the original three pairs. No remaining
base at any additional pair needs attention, and at most eleven
noncore rays are available. This is impossible by 024c.

Assume one additional pair remains. Across its two lines and the six
original lines the sum of binary pair costs is at most **nine**,
after reserving the core and its two extra horizontals. Each
additional line costs at least two. As in 024c an orientation
activates one line from each pair. A simultaneous quarter-turn
activates the other four lines, so one of these orientations has
budget at most four.

## Four acute lines

Use the squared heights c₀ ≥ c₁ ≥ c₂ > 0, slopes and horizontal pairs
of 024c. Modulo 90°, the three original directions occur in the
cyclic order 0,1,2 after choosing the sense of rotation. Write φ_g
for the gap between the other two consecutive directions, from
u = g+1 to w = g+2 with indices taken modulo three. All gaps are
positive and sum to 90°.

Here we use **cyclic** orders, so the letters in Q and S differ from
024c.

    P = (0,1,2),    Q = (1,2,0),    S = (2,0,1).

For an order (i,j,k) activate the lines of pᵢ, Rpⱼ, pₖ as in 024c.
These are the letters 0,1,2 in this proof. In their acute
representatives the middle line lies between the others. Indeed
pⱼ has opposite scalar products with pᵢ and −pₖ, so the direction
perpendicular to pⱼ lies between them. The successive gaps are
φₖ and φᵢ. Thus

    D₀₁ = cos² φₖ,    D₁₂ = cos² φᵢ,    D₀₂ = sin² φⱼ,

where D is the squared dot product of unit directions. Using the
values of D from 024c gives

    tan² φ_g = cᵤ c_w / c_g.

Let the direction of the additional pair modulo 90° lie inside gap
g, at angle β forward from u. Therefore 0 < β < φ_g. Put

    x = tan β / tan φ_g,     0 < x < 1.

Activate one of the additional lines, letter 3, keeping all four
directions in an acute sector. When g = k or i the new direction is
between letters 0 and 1 or 1 and 2 respectively. When g = j both
placements are possible, just before 0 or just after 2. Call these
placements 0 and 1. We require both tests, each with its own choice
of cheaper orientation.

Define

    U = cos² β,   V = cos²(φ_g−β),   W = cos²(φ_w+β).

The three new D values are in this table. The subscripts in the
column headings refer to original indices, regardless of their
positions in the order.

| gap and placement | index u to 3 | index w to 3 | index g to 3 |
|---|---|---|---|
| g = k | U | V | 1−W |
| g = i | U | V | W |
| g = j, placement 0 | 1−U | V | 1−W |
| g = j, placement 1 | U | 1−V | W |

These follow by adding the successive angles. For example, when
g = k the angle from 3 to index g is 90°−φ_w−β.

## A sharper word cost

Use the four orbit-root choices of 024c and the shortest conflicting
projection paths there, now allowing letter 3 in the interior.
All active directions have positive mutual dot products, so exactly
the same argument applies. The endpoints stay in letters 0,1,2.
In the half case c₀ = 1/2 we use P and Q only, with the mixed
choices. Index 0 is respectively letter 0 or letter 2. The
corresponding intrinsic pair is already represented by a root.

We can assume **all interior positions cost two except possibly
a first or last interior position next to an endpoint by a step
02 or 20**. Here is why. An interior binary pair of cost one contains
a core slope q. If q itself was selected as a root, a visit to it
can be shortened to the root, and a visit to its opposite creates
an earlier conflict. Otherwise its untouched base contains a selected
root b perpendicular to q in space. The lines of b and q must be
0 and 2 in some order. They are distinct in that base and the odd
bases have only letter 1 active.

Treat the opposite option q′ of every such unselected q as an
additional starting slope. It is forced and equals the projection of
b onto its line. Any reached q already conflicts with q′, so one
may stop there. Equivalently, start with the original roots and these
forced options, then project only into binary pairs still unfilled.
A conflict-free closure completes by shorter options as before.
Choose shortest paths from the enlarged roots. Every new interior
projection now uses a cost-two pair, since every binary pair
containing an orbit ray is already filled. Append the step from b
to q′ at any endpoint that used a forced option.

For clarity about the append operation, a same-line conflict of two
enlarged roots cannot involve a forced q′. Its opposite q was
unselected and cannot itself be a forced noncore option. Same-line
conflicts with a projection shorten as in 024c. The two paths have
opposite signs, so cannot start at the same forced option. Appended
pairs are distinct from each other and from the cost-two pairs.
Every occurrence therefore represents a distinct pair, and the
claimed discount rule follows. At a half index an interior step from
the other even line into that index would project to a unit option,
so is forbidden.

For a word with endpoints s,t and interior letters b, the tests are

    G_s G_t ∏ D = 1,      X_b = G_s ∏ D up through position b,

with G₀,G₁,G₂ = Hᵢ,Hⱼ,Hₖ from 024c. The second expression is indexed
by position even when a letter repeats. If the starting root has
positive sign, the squared length of the positive member of the
pair at b is X_b. For a negative start it is 1/X_b.

Charge two for each interior position, allowing the indicated
boundary discount of one. If 3 is absent add two for its unused
but mandatory pair. There are only **31 candidate words** up to
reversal before the equation tests at budget four in the nonhalf
case. The extra line has no discount.

## Testing simultaneous choices

The end groups for the two uniform choices are 00, 01, 11 and
11, 12, 22. Either sign can start a word. For each of the two mixed
choices the group is 01, 11, 12. For positive mixed roots on 0,2
the starting sign in 01 is positive and in 12 negative. Reverse both
for the other mixed choice. Either sign works for 11. The half case
requires just the two mixed choices.

In one orientation take a word and start sign for each required
choice. They must be feasible simultaneously. On each line form a
list of their interior positions, with positive-member squared
lengths as above. Two positions require distinct pairs if they are
in the same word occurrence, or if their positive-member squared
lengths cannot agree. Take the largest sum of costs over pairwise
distinct positions certified this way, separately on each line. On
3 take at least two. The sum of these four lower bounds must fit the
budget. If a word 11 at the ends already fits by itself, the
preliminary check can simply pass that order.

The equations to test here are monomial equalities. Within a group of
simultaneous words we may also test that products and quotients of
any two required left sides equal one. This can only reject an
impossible group.

## The exact box calculation

Use r = c₁/c₀ and t = c₂/c₁ as in 024c. Write N = (1,r,rt),
F = 1+r+rt and Mᵢ = F−Nᵢ. Define

    A₀ = F N_g + x² Nᵤ N_w,      B₀ = F N_g + x Nᵤ N_w,
    C  = F − x Nᵤ,               D₀ = N_g + x N_w.

The additional cosines and their complements have these numerators
over the indicated common denominator.

| value | numerator | numerator for complement | denominator |
|---|---|---|---|
| U | F N_g | x² Nᵤ N_w | A₀ |
| V | B₀² | (1−x)² Nᵤ N_w F N_g | Mᵤ M_w A₀ |
| W | C² N_w N_g | Nᵤ D₀² F | Mᵤ M_g A₀ |

These follow from the tangent formulas and tan φ_w tan φ_g = cᵤ.
For g = 1,2 cancel a common r from A₀ and B₀ and for g = 2 also
from D₀. All resulting factors increase weakly with each variable,
except 1−x and C which decrease with x.

Start with the closed unit cube or, at half height, the unit square
in t,x with r = 1/(1+t). In each box discard words by the monomial
corner tests of 024c, then use the simultaneous choices test above
at budget four. In nonhalf boxes also discard an equality equivalent
by taking powers to H₀ = 1. Bisect each coordinate and repeat.
After thirteen bisections all survivors lie in the following larger
boxes. All intervals are in **thousandths** and include the listed
endpoints, subject to the original domain.

| box | g | r | t | x | dyadic boxes |
|---|---:|---|---|---|---:|
| A | 1 | 700–710 | 990–1000 | 990–1000 | 13 |
| B | 2 | 700–710 | 990–1000 | 0–10 | 81 |
| C | 2 | 990–1000 | 0–1 | 0–10 | 45 |
| D | 2 | 0–10 | 0–1 | 0–10 | 2 |
| E | 2 | half | 0–1 | 0–10 | 12 |
| F | 0 | half | 914–918 | 781–785 | 5 |
| G | 2 | half | 279–283 | 397–401 | 11 |
| H | 2 | half | 498–502 | 331–335 | 6 |
| I | 2 | half | 498–502 | 616–620 | 8 |

Redo the tests from full word lists on the larger boxes. Except
in F the checker additionally tests signs of polynomials. For each
equality, expand the numerator minus denominator. On a coordinate
interval [l/w,h/w], substitute

    z ↦ (l+h z)/(w+w z),      0 < z < ∞,

and clear the denominator to the degree in that coordinate. This
covers the open interval. Coefficients of one sign, with a nonzero
one, prove strict inequality there. For each allowed endpoint test
the face using the constant or top-degree coefficients, including
all intersections of faces. Exclude only the inadmissible endpoints
r=0, t=0, x=0, x=1. The half-slice polynomial substitutes r first
and has just two variables. This check is useful close to degenerate
directions.

For boxes A through E repeatedly remove any word whose equation L=1
leaves some order and placement with no simultaneous choices. For
this test retain a word with equation K=1 only if L K and L/K can
both equal one in the box. In E also test L² K, L²/K, L K² and L/K².
A true witness to uncolourability survives each removal, since
all its orders have the same r,t,x.

## Closing the boxes

**A, C, D and E.** No choices survive the preceding check.

**B.** The only possible mixed word for P is 1231. In Q both
placements require 1031. Compare P with placement 0 of Q. The three
D factors in the two products are identical, since both use the same
squared angle between original indices 1 and 2, and V and 1−W.
Consequently H₁² = H₂², giving t = 1. Comparing the two placements
of Q gives V(1−W) = (1−V)W. But φ₁ = φ₂ and 0 < β < φ₂ imply
V > W. This rules out B.

**F through I.** For the two mixed choices the following table gives
the possible pairs of words and lower costs on letters 0,1,2,3 in
budget **five**, ignoring the order of the two words. An entry with
a single word uses it twice.

| box | order and placement | words | lower costs |
|---|---|---|---|
| F | P | 031 | 0004 |
| F | Q | 102 | 2002 |
| G | P | 031 | 0004 |
| G | Q, 0 | 132 | 0004 |
| H | Q, 0 | 1231 | 0022 |
| H | Q, 0 | 1202 and 1231, or 1231 and 1302 | 1022 |
| H | Q, 1 | 031 | 0004 |
| H | Q, 1 | 031 and 1202 | 1022 |
| I | Q, either | 132 | 0004 |
| I | Q, either | 1202 and 132 | 1022 |

Every row costs at least four. Thus for each listed order and
placement, the orientation of budget at most four actually costs
four. Its complementary orientation has budget at most five and
also appears in the table.

In F the two P orientations alone require eight on the two
additional lines. The Q test needs two more on an original line.

In G the P and Q tests each require four on **each** additional
line. The unordered squared lengths prescribed by 031 for P and
132 for Q are different. This uses (2) of 024c, checking both
equality and reciprocal equality by the same polynomial test.
Thus these costs cannot share any pair.

In H both Q orientations at placement 0 require two on the active
line of letter 2. Placement 1 has the same two choices for this
original line. Its cheaper orientation would require four on the
additional line alone, exceeding its budget when letter 2 is counted.

In I each placement has a cheaper orientation requiring four on
an additional line. As in G the two placements prescribe different
unordered squared lengths, checked in the script. So together they
use eight, with at most one remaining for all original lines. This
rules out the rows of cost 1022 for the other orientations. Thus
each placement requires its distinct four on both additional lines,
again impossible.

These contradictions prove the theorem.

## Scope and formalisation

The size-independent sector lemma uses only a finite sweep of
directions. The average can equally be taken by summing the counts
in four consecutive generic quadrants, which partition the twelve
directions. The geometric word lemma is the same as in 024c with
a fourth line and enlarged roots. The remaining checks are integer
polynomial identities and finite enumeration. These scripts have
not been formalised in Lean.

The argument covers arbitrary multiplicity at v up to 30 rays.
For 31 rays [024c](024c-conway-kochen-rigidity.md) still gives
rigidity at multiplicity three. The present budget argument makes
no classification claim for higher multiplicity on 31 rays.
