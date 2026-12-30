# Four untouched bases force Conway–Kochen on at most 31 rays

**Theorem.** Let a finite set of at most 31 distinct real rays in
dimension three be uncolourable. Include every orthogonal pair and
every orthogonal triple. If a ray v in exactly three bases leaves
exactly four bases untouched, then the set has **31 rays** and is
orthogonally equivalent to the Conway–Kochen set. The equivalence
can send v to its vertical axis (0,0,1).

Here a base is untouched by v if it contains neither v nor a ray
perpendicular to v. A colouring selects one ray per base and never
selects a perpendicular pair. The theorem needs no assumption of
criticality, coverage by bases, or bounds on other multiplicities.

Thus in a system of at most 30 rays **every ray of multiplicity at
most three leaves at least five bases untouched**. This follows from
the four-base lower bound in [rule 1](../../notebook/22-colouring-rules.md)
and the argument below that equality requires at least three bases
through the ray. The 31-ray example really attains equality, as
verified by [equality.py](equality.py).

This is a computer-assisted proof. Its finite part in
[paths.py](paths.py) uses integers and closed boxes in one or two
real variables. The geometry, the reduction to words and the final
case distinctions are proved below. Run both checkers with

    python3 -B paths.py
    python3 -B equality.py

## Nineteen fixed rays

We recall the orbit argument of [024b](024b-four-untouched.md).
Call rays perpendicular to v horizontal. The bases through v give
three orthogonal pairs of horizontals. Every ray w in an untouched
base is perpendicular to a member of one such pair. Otherwise
[rule V](../../notebook/23-sharper-rules.md), applied to v,w,
would still require four untouched bases after removing w.

A base disjoint from another sends at most one orthogonal pair to it.
Indeed two zeros in a 3 by 3 orthogonal matrix force a common axis.
So each untouched base uses three distinct horizontal pairs, which
explains the multiplicity threshold. Since there are precisely three,
the [orbit lemma](../incidences/023-two-stars-impossible.md) gives
the four untouched bases as

    E, RE, R²E, R³E

where R is a quarter-turn about v. Use unit representatives with v
vertical and write

    E = (e₀,e₁,e₂),    aᵢ = v·eᵢ > 0,    cᵢ = aᵢ²,
    c₀ ≥ c₁ ≥ c₂ > 0,    c₀+c₁+c₂ = 1,    pᵢ = eᵢ − aᵢv.

The horizontal pairs are hᵢ along Rpᵢ and hᵢ′ along pᵢ. We have

    |pᵢ|² = 1−cᵢ,     pᵢ·pⱼ = −aᵢaⱼ,     |pᵢ·Rpⱼ| = aₖ

for distinct i,j,k. Thus the six horizontal directions are distinct.
Represent a nonhorizontal ray by its slope b in the plane, so the
ray is spanned by (b,1). Its perpendicularity test against slope q
is b·q = −1. The orbit gives two slopes of opposite sign on each of
the six directions, of squared length

    Hᵢ = (1−cᵢ)/cᵢ

on pᵢ and Rpᵢ. These twelve rays are distinct. Together with v and the
six horizontals they give a core of 19. At most **12 further rays**
are available.

## Choosing the horizontals

Give v zero. Select one horizontal in each pair and every other
horizontal outside the pairs. These choices are mutually compatible,
since any two perpendicular horizontals form a base with v. Apart
from the core bases already described, every base has one horizontal
and two nonhorizontal options. Only those at unselected horizontals
need completion.

At a horizontal h the two options have slopes q and −q/|q|² on the
planar line perpendicular to h. We call this a binary pair on that
line. A given nonzero slope can occur in just one binary pair, since
it determines the horizontal and its opposite option. Its ray can
also occur in an untouched base. Charge each binary pair the number
of its rays outside the core. The costs over **all six lines** sum
to at most 12, including pairs on lines inactive for a particular
choice. Only pairs at the six paired horizontals are counted.

A binary pair on a line of index i has cost two unless one option
is a core ray, of squared length Hᵢ. A cost-zero pair is possible
only for Hᵢ = 1. In that case the two opposite unit slopes form
this pair, which we call intrinsic. Fullness of the base list
ensures its presence.

Use any of these orderings of the original indices.

| order | i | j | k |
|---|---:|---:|---:|
| P | 0 | 1 | 2 |
| Q | 0 | 2 | 1 |
| S | 1 | 0 | 2 |

Leave hᵢ,hⱼ′,hₖ unselected. The active lines for binary completion
are numbered by **position in the order**, as follows.

| letter | line | squared length of orbit slopes |
|---|---|---|
| 0 | pᵢ | Hᵢ |
| 1 | Rpⱼ | Hⱼ |
| 2 | pₖ | Hₖ |

There are two orientations for each order. Shifting the start of E's
orbit by a quarter-turn exchanges h and h′ simultaneously. This
uses the complementary three lines with identical formulas. Write
the budget of an orientation for the sum of costs on its three active
lines. **For every order some orientation has budget at most six.**

Give the three lines unit directions with pairwise positive dot
products. One may take pᵢ and −pₖ rescaled on letters 0 and 2, then
the appropriate sign on Rpⱼ. Indeed pᵢ and pₖ have opposite projections
on Rpⱼ since Σaᵢpᵢ = 0. For the squares of the dot products we get

    D₀₁ = cₖ / ((1−cᵢ)(1−cⱼ)),
    D₀₂ = cᵢcₖ / ((1−cᵢ)(1−cₖ)),
    D₁₂ = cᵢ / ((1−cⱼ)(1−cₖ)).

Each lies strictly between zero and one.

## Four choices of orbit roots

In the two odd bases select index j, giving the two opposite roots
on letter 1. In the two even bases take any of the following.

* Select i twice, giving opposite roots on letter 0.
* Select k twice, giving opposite roots on letter 2.
* Select i once and k once, giving positive roots on letters 0 and 2.
* Exchange the even choices, giving negative roots on letters 0 and 2.

These are compatible with all selected horizontals. The last two
choices are called mixed. If c₀ = 1/2, use only orders P,Q and the
mixed choices. Then the intrinsic pair on letter 0 is already met by
one chosen root. In all cases used, there is no conflict on the same
line between initial roots.

## A conflict must give a short word

Starting from the four roots, project repeatedly onto the active
lines **only when the projection is an actual option in a binary
pair**. This reaches a finite set. If no two reached slopes have dot
product −1, select them all. For each binary pair still unfilled
choose its shorter option, breaking a tie arbitrarily. A conflict
with an earlier reached vector would have put the opposite option
in the reached set, by orthogonal projection. Two shorter options
can conflict only if both are opposite unit vectors, in which case
they belong to the same pair. This would give a colouring.

Consequently there are two projection paths from roots to conflicting
vectors. Choose them with the fewest total projection steps. Drop
projections onto the current line. Each step now strictly decreases
length and preserves sign in our chosen directions. The two paths
have opposite signs. The conflicting vectors are on distinct lines,
since otherwise replacing the last projection on either nonempty
path by its predecessor retains the conflict. Two roots on the same
line were already checked.

Read the first path, cross the conflict edge, then read the second
path backwards. This gives a word

    w₀ w₁ ... wₗ

with consecutive letters distinct. Each interior letter represents
an actual binary pair. They are **all distinct pairs**. Within one
path sign is fixed and length strictly decreases. Across paths, two
occurrences of the same pair would give a conflict earlier, because
the two signs are opposite and the terminal lines are distinct.
In the half case no interior letter can use the intrinsic pair.
One of its options was already a root, so reaching that option would
shorten the path and reaching its opposite would give an earlier
conflict. Hence every interior letter costs at least one, and in
budget m there are at most m+2 letters.

Let G₀,G₁,G₂ denote Hᵢ,Hⱼ,Hₖ in this order. Squaring the final conflict
and including the projection factors on both paths gives

    G(w₀) G(wₗ) ∏ D(wₐ,wₐ₊₁) = 1.                         (1)

For an interior position b put

    X_b = G(w₀) ∏_{a<b} D(wₐ,wₐ₊₁).                       (2)

The pair there has squared lengths X_b and 1/X_b. On the forward
path the reached option has squared length X_b. On the reverse path
the reached option has squared length 1/X_b by (1). In particular
**the option of the starting root's sign always has squared length
X_b**. This remains true if we reverse the entire word. Thus we can
use the lexicographically smaller of a word and its reversal.

The cost at b is two unless X_b equals G(w_b) or its reciprocal.
In the half case letter 0 cannot have X_b = 1 and always costs two.

For the first uniform choice of roots the possible unordered endpoint
labels are 00, 11, 01. For the other they are 22, 11, 12. For a
mixed choice only 11, 01, 12 work because the roots on 0 and 2 have
the same sign. Every choice we use must have a word in its group.

## The finite check

Set r = c₁/c₀ and t = c₂/c₁. Thus 0 < r,t ≤ 1 and the heights are

    (c₀,c₁,c₂) = (1,r,rt)/(1+r+rt).

The left side of (1), every X_b and both cost tests X_b G(w_b) and
X_b / G(w_b) are monomials with signed integer exponents in

    r, t, 1+r, 1+t, 1+rt, 1+r+rt.

If c₀ = 1/2, substitute r = 1/(1+t) and use instead

    t, 1+t, 2+t, 1+2t, 2.

All factors are nondecreasing. To test whether a monomial can be one
in a closed box, compare its numerator at the lower corner with its
denominator at the upper corner, and vice versa. This uses only
multiplication of nonnegative integers after clearing denominators,
even for boxes touching zero. Dividing the exponent vector by a
common integer and reversing its sign preserve the equality in the
positive domain. An inconclusive cost test always allows the cheaper
cost. These checks only discard impossible words.

Here are the full instructions for reproducing the certificate.

1. Enumerate words of length 2 through 8 with the restrictions above,
   up to reversal. Discard a word if (1) is impossible or its lower
   cost bound exceeds six. In the half case also discard any word
   forcing an intrinsic interior option identically by (2).
2. In the nonhalf case require at least one surviving word in each
   of the three endpoint groups for each order P,Q,S. For the half
   case require only the mixed group for P,Q. This tests the
   orientation of budget at most six for each order.
3. Start with the closed unit square or interval. Bisect each
   coordinate of each surviving box and repeat. At the indicated
   depth every surviving dyadic box lies in one of the larger boxes
   in the table. All endpoints in the table are **thousandths**.

| box | r | t | depth | surviving dyadic boxes |
|---|---|---|---:|---:|
| I | 666–667 | 499–501 | 15 | 7 |
| II | 707–708 | 999–1000 | 15 | 4 |
| III | 999–1000 | 618–619 | 15 | 5 |
| IV | 999–1000 | 839–840 | 15 | 7 |
| V | half | 499–501 | 16 | 2 |
| VI | half | 780–781 | 16 | 1 |

The following checks are on the **whole larger boxes**, using a
fresh word list of length up to budget+2 each time. The digits in
parentheses are successive lower bounds on interior costs. Only the
mixed group is listed except in I.

| box | order | budget | possible words |
|---|---|---:|---|
| I | Q | 6 | 202 (1), 0201 (12), 10202 (211) |
| II | P,Q | 8 | 1021 (22) |
| II | S | 6 | 101 (2), 121 (2) |
| III | Q | 6 | 10201 (222), 12021 (222) |
| III | P,S | 8 | 101 (2) |
| IV | P,S | 6 | 10121 (222) |
| V | P | 6 | 01, 101 (2), 102 (2) |
| V at t = 1/2 | Q | 6 | 0201 (12) |
| VI | Q | 6 | 10201 (222) |
| VI | P | 8 | 1021 (22) |

At the exact point t = 1/2 the intrinsic interior test uses equality
there. The script also checks the few monomial identities and strict
bounds used below.

## Eliminating the first four boxes

**I.** In order Q take the orientation of budget at most six. The
left side of (1) for 202 is H₀⁻², impossible in this case. So the
two uniform choices need 0201 and 10202 respectively. The ratio of
the left sides for 10202 and 0201 is again H₀⁻².

**II.** For P the cheaper orientation requires 1021, at cost at
least four. The other orientation therefore has budget at most
eight, so requires the same word. Likewise for Q. Thus both lines
of every original index carry cost at least two, exhausting all
twelve rays. Each line contains exactly the one cost-two pair just
required there. In particular on indices 1 and 2 this pair came from
the second interior letter of 1021 for Q or P. Formula (2) there
excludes X₂ = 1 throughout the box. But S now has budget six in
either orientation, and 101 or 121 requires a unit pair at index 1
or 2. Indeed the middle pair of a palindromic word of odd length has
X = 1 by (1).

**III.** For Q the cheaper orientation already costs six. Hence both
orientations require one of 10201,12021. In each, one line of index
0 or 1 has two cost-two pairs, one on each side of the central unit
pair on the other line. Neither of the two outer pairs is unit,
since X strictly decreases along the word. No cost remains for
index 2. Each line of indices 0 and 1 costs at most four, so both
orientations of P and S have budget at most eight. They require
101, hence a unit pair on **each** line of indices 0 and 1. This
contradicts the two nonunit pairs already exhausting one such line.

**IV.** For P the cheaper orientation costs six and hence so does
the other. Each line has exactly one cost-two pair, since 10121
uses all three letters in its interior. Both orientations of S
must now use 10121 as well. In both orders, (2) has X₁ > 5/4 and
4/5 < X₂ < 5/4 on the whole box. Index 0 is the first interior
letter for P and the second for S. Its unique pair would have
smaller squared length both below and above 4/5.

## The half-height boxes

**VI.** The two orientations of Q each require 10201 and cost six,
using four on a line of index 0 and two on a line of index 1. There
is nothing left on either line of index 2. Yet P has budget at most
eight in either orientation and requires 1021, which uses index 2.

**V.** All three possible P words reduce (1) to 2t = 1. Hence

    (c₀,c₁,c₂) = (1/2, 1/3, 1/6).

Take the cheaper orientation of Q. At this exact point only 0201
can witness either mixed choice. Its two interior positions have
X₁ = 1/2 and X₂ = 1/4. The first is on original index 1, where
the opposite option of squared length 2 is a core ray. The second
is on index 0, where both options are outside the core.

The two mixed choices give opposite signs to the starting root on
letter 0. By the signed version of (2) the two choices therefore
require **distinct pairs at each interior position**. They cost
three rays each. The other orientation now has budget at most six
and the same reasoning applies. This forces exactly twelve further
rays, leaving no freedom for any others.

To identify the result, send v to (0,0,1) and choose E along

    (1,0,1),    (−1,1,1),    (−1,−2,1).

The unit representatives have the required positive components along
v. Any other such frame with v is orthogonally equivalent, since
the coefficients of v in E are fixed. The sign of the quarter-turn
does not affect the whole orbit. On the two horizontal coordinate
axes the forced additional slopes are ±1/2, ±2. On each diagonal
they are the two slopes of length 1/√2. Together with the nineteen
core rays these are exactly the lines of the repository's
[Conway–Kochen list](../../experiments/local-minimality/ck31.txt).
This proves the theorem.

## Formalisation boundary

The geometric input up to the orbit is shared with 024b. A useful
separate finite lemma takes three planar lines of positive pairwise
cosines, disjoint binary option pairs and a list of roots. Failure
of a completion gives the shortest word, distinct pairs and (1)–(2).
The last ingredient is a rational box checker. Its input consists
of the factor vectors, two depths, the six containing boxes and the
small word tables above. No transcendental estimates or algebraic
root solver are needed. The supplied checker is Python, not a Lean
proof. The result does not settle systems with five or more bases
untouched at every threefold ray.
