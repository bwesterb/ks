# Implication takes three bases, equality takes six

Use distinct real rays in dimension three. A colouring selects an
independent set in the perpendicularity graph meeting every required
orthogonal triple. The **type** of x,y is the set of values on x,y
that extend, in this order. The lower bounds below allow arbitrary
lists of required triples. Every upper example imposes all geometric
triples.

| Type on nonorthogonal x,y | Minimum triples | Rays at that minimum, least | Other perpendicular pairs at that minimum, least | Terminal overlap at that minimum |
|---|---:|---:|---:|---:|
| {00,01,10} | 2 | 8 | 5 | 0 < p ≤ 1/3 |
| {00,01,11} | 3 | 10 | 6 | √8/3 ≤ p < 1 |
| {00,11} | 6 | 17 | 10 | √8/3 ≤ p < 1 |

Here p is the absolute dot product of unit representatives. Each
displayed interval is attained in full. Other pairs count all
perpendicularities outside the required triples. For equality the
claims on rays, other pairs and the necessary overlap use the
[computer-assisted classification](057b-six-base-equality.md).
The three minima in the first numerical column have hand proofs.

More generally if 10 is forbidden, at least three triples **missing
x** are required, even if x = 1 is itself impossible. If there are
just three such triples and x,y are nonorthogonal, they contain
the construction in §2. For the type {00,11} the two triples through
the terminals must share a mate at minimum cost, by 057b.

The eight-ray entry corrects a slip already noted in
[round 16](../../notebook/16-minimal-systems.md#two-remarks-on-the-paper)
in the [paper's type table](../../../paper/main.tex#L693).
The nontrivial type forbidding just 11 occurs below ten rays.

## 1. Two selections

A triple not already met by a selected ray has at most one slot
perpendicular to it. Otherwise that ray would itself be in the
triple. We use two elementary consequences.

* Any two nonorthogonal rays can be selected while meeting one
  triple. To fail on two triples, each triple must have two
  different slots blocked by the initial selections and the two
  remaining slots must be perpendicular. Indeed, if one triple
  still has two available slots, solve the other first and then
  meet this one.
* Two distinct disjoint triples have at most one perpendicular
  contact across them. Two contacts could not use the same slot,
  and contacts on different slots would give a four-cycle. Two
  different rays have just one common perpendicular. If the
  triples share a ray, no two of their other slots can have a
  contact, by the same uniqueness.

Call a triple **forced by r,s** if it is unmet and has distinct
slots blocked by the two selections r,s. The remaining slot z is
the output. For unit representatives,

    r·s = (r·z)(s·z).                                         (1)

On two triples, failure for nonorthogonal r,s requires two
disjoint triples missing both selections. A shared ray would either
clear both triples or leave two outputs that cannot conflict.
This gives eight rays and five outside perpendicularities. The
sharp overlap bound p ≤ 1/3 follows from (1) on the two perpendicular
outputs by [027f](../zero-arcs/027f-two-terminals.md).

## 2. One implication

Suppose 10 is impossible on x,y. All triples through x may be
dropped when selecting x. If at most three triples remain, x
can be selected by [027c](../zero-arcs/027c-nine-required.md).
Thus y is nonorthogonal to x and must occur in a remaining triple
Y = (y,a,b), since otherwise y could be switched off. At least
one mate a is nonorthogonal to x, since x differs from y. Selecting
x,a already meets Y and must fail on the other triples. This
requires two others by §1.

At equality both others are forced by x,a. If b too is
nonorthogonal to x, the same two triples must also be forced
by x,b. They can share neither a nor b with Y. Each
must touch both a and b, so by §1 it shares y with Y. Its slot
blocked by x is then the common perpendicular of x,y. This
would make the two triples share both y and this slot, impossible.

Thus b is perpendicular to x. The triples forced by x,a cannot
contain b since both selections would block that same slot.
Neither can contain y, since their x-blocked slot would then be
b. Thus the three required triples are disjoint, x is outside
them, and there are at least six further contacts. Also

    |x·a| ≤ 1/3,          |x·y|² = 1 − |x·a|² ≥ 8/9.

## 3. Equality by hand

Suppose the type is {00,11} with at most five triples. Both
terminals occur in required triples or one could be switched off
in a colouring with both selected. They are nonorthogonal. Choose

    X = (x,c,d),             Y = (y,a,b)

and put R equal to the remaining at most three triples. We may
choose the names so a is nonorthogonal to x and c to y.

For **each** nonorthogonal pair x,a or x,b there must be a triple
in R forced by that pair. Otherwise all unmet triples of R would
have at least two available slots. They admit an independent
selection by the [four-context lemma](../zero-arcs/027e-propagating-margins.md).
This contradicts equality. The same holds for y,c and y,d
when nonorthogonal.

### A terminal has a mate perpendicular to the other terminal

After swapping the terminals and choosing the triples if necessary,
suppose b is the common perpendicular of x,y. Choose X through x
and b if such a required triple exists. Take C in R forced
by x,a. As in §2, C is disjoint from Y and therefore has no
contact with y.

If C shares a mate of x in X, call it c. This c is nonorthogonal
to y, since C misses b. If C is disjoint from X, keep either c
nonorthogonal to y. In that case C cannot touch c because it
already touches x.

In either case selecting y,c must fail on R without C. Indeed C
is either met, or has no slot blocked by y,c. In the latter case
solve the other at most two triples first, adding at most two
selections. C can always be met afterwards. By §1 we conclude
that R has three triples and **both** other triples are forced by
y,c.

If d too were nonorthogonal to y, no required triple would
contain both x and b by our choice of X. Some triple would have
to be forced by y,d. It cannot be C, which has no contact with y.
Neither can it be either of the other two, since being forced
by both y,c and y,d requires sharing x with X and containing b,
as in §2.

Thus X and Y can be taken to share b. Both triples forced by y,c
are disjoint from X and have no contact with x. Reversing the
argument from C, one of these two triples then requires both
others to be forced by x,a. This is impossible for the second
triple with no contact with x.

### No terminal has such a mate

All four nonorthogonal pairs x,a and x,b and y,c and y,d need
forcing triples. A triple forced by x,a and x,b would have to
share y with Y and contain the common perpendicular, excluded
here. Similarly no triple works for both y,c and y,d. Thus among
the at most three triples of R one, say C, must be forced by
both x,a and y,c after a possible relabelling of mates.

C touches both y and a and contains neither, hence shares b
with Y. Similarly it shares d with X. In particular b is
perpendicular to d. Now selecting x,b meets C, so by §1 both
other triples of R must be forced by x,b. One of them must also
be forced by y,d, since C contains d. Repeating the argument
would give a perpendicular to c. This is a second contact
between the disjoint triples X,Y, impossible.

## 4. A single family of sharp examples

Choose 0 < a ≤ 1/√3. Write

    b = √(1−a²),       k = b/(1+a²),       t = ak.

Use these unnormalised rays, with s ranging over +1 and −1.

    A = (0,0,1)      B = (1,0,0)       C = (0,1,0)
                     D = (1,t,0)       E = (−t,1,0)

    Fₛ = (0,1,sa)    Gₛ = (−1,−t,sk)   Hₛ = (−sb,sa,−1)
    Lₛ = (−1,0,sa)   Mₛ = (−t,1,−sk)   Nₛ = (sa,sb,1)

There are three nested examples.

* Take B,E and Fₛ,Gₛ,Hₛ. The two triples FₛGₛHₛ force H₊ and
  H₋ if B and E are both selected. They conflict. With just B
  selected take both G's, and with just E or neither take both
  F's.
* Add A,D, imposing ADE. Selecting B rules out A and forces
  D by the previous example. All remaining patterns on B,D
  occur, selecting E when both terminals are zero.
* Add C and Lₛ,Mₛ,Nₛ, imposing ABC and LₛMₛNₛ. Symmetrically
  selecting D rules out A and C, forcing B. Selecting B,D with
  both G's and both L's works, as does selecting C,E with both
  F's and both M's. This gives equality.

For a direct check, projection into the first two coordinates
distinguishes the rays up to the displayed signs and heights.
The ten contacts outside the six triples in the last example
are BFₛ, EGₛ, CLₛ, DMₛ, H₊H₋ and N₊N₋, with only the following
possible additions. Across the two rows FGH and LMN the nine
absolute dot products with signs allowed are

    a²            |1 ± ak|       |b ± a|
    |1 ± ak|      k²             |a+tb ± k|
    |b ± a|       |a+tb ± k|     1.

Only a+tb = k can give extra contacts. This requires a = 1/√5,
and adds only GₛNₛ and HₛM₋ₛ. They form no new triples and do
not interfere with the two displayed colourings. At a = 1/√3
all three counts and endpoint angles are attained without extra
contacts. As a varies, t ranges over (0,1/√8], giving absolute
overlaps t/√(1+t²) on B,E and 1/√(1+t²) on B,D.
