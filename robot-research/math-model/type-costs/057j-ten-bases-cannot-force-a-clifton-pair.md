# Ten bases cannot force both ends of a Clifton pair

**Theorem, computer-assisted.** Suppose a finite system of
distinct real rays in dimension three has exactly **ten geometric
bases**. A colouring selects one ray from each base and never two
perpendicular rays. If x,y are two distinct rays selected in every
colouring, then their unit representatives satisfy

    |x·y| > 1/3.

There is **no bound on the number of rays**. We use every
geometric triple and every perpendicular pair.

**Corollary.** In every ray-critical real KS family with
**twelve bases**, deleting the vertices of any pentagon leaves
a connected graph. Indeed [055b](../pentagon-types/055b-twelve-bases-and-a-clifton-gadget.md)
would otherwise give a ten-base side forcing both ends of a
Clifton pair, whose overlap is at most 1/3. This finishes the
case at every order, extending [055c](../pentagon-types/055c-ten-bases-cannot-force-a-clifton-pair.md)
and [057e](../frame-cliques/057e-seven-dense-frames.md).

The new ingredients are the upper bounds on contacts between
disjoint bases in [057i](../frame-cliques/057i-nine-disjoint-bases.md)
and a choice of comparisons at the two forced rays. The latter
lets us combine the virtual contact of [057d](057d-virtual-contact.md)
with the marked comparisons of [042c](../three-bowties/042c-marked-comparisons.md).

## 1. The last three cases

Suppose d = |x·y| ≤ 1/3. A colouring exists by
[036](../frame-average/036-ten-bases-always-colour.md). Discard
rays outside the ten bases, which can always receive zero and
thus cannot include either terminal x,y. By 057e at least 29
rays remain. There are just 30 incidences. Thus either all
bases are disjoint, or one ray occurs twice, called the centre,
and all others occur once, called private. Let h be the number
of centres and e the number of terminal centres.

Two disjoint bases are in contact if they have a perpendicular
pair across them, necessarily unique. Let U count disjoint
pairs of bases with no contact. There is no triangle supplied
by three pairwise disjoint bases since that would require three
shared rays. With no centre apply 057i to all ten bases. With
one centre take nine disjoint bases. This gives

    U ≥ 8 if h = 0,          U ≥ 6 if h = 1.                   (1)

At each ray v let m be its number of extra neighbours,
perpendicular rays with no base in common with v. The two
terminals have only private neighbours by 057d §1. The octant
inequality of 055c §1 gives m ≤ 6 at a private ray and m ≤ 5
at the centre, improved by one in either case at a terminal.
Every extra pair of private rays supplies one contact, and
every extra pair with a centre supplies two. Conversely, every
contact arises in one of these ways. A contact across two bases
using mates in a third would require two shared rays. Therefore

    Σ_private m + 3 Σ_centres m = 2(45−h−U).                (2)

## 2. Comparisons at ordinary and exceptional rays

As in 057d §1, choose a uniform direction and use absolute
projections as strengths. Select the centre if it wins either
base and the private winners in all still unhit bases. A failure
is a selected extra pair or a simultaneous selection of x and y,
called their virtual contact. Some failure must occur.

Compare the strengths on each such pair with the weights below.
Charge a failure to its weaker end. Write P(v) for 10⁷ times the
probability that v wins at least once and loses a comparison to
some blocker. The blockers are its extra neighbours, plus the
opposite terminal for a terminal. They need no win themselves.
Then Σ P ≥ 10⁷.

Use the angular correction of 042c §1. In its notation, with a
symmetric reserve b on real extra pairs, let

    A(v,w) = [18000 D(v,w)−b(v,w)]₊,
    B(v) = maximum sum on a matching of real blockers of
           [18000 G(|w·z|)−b(v,w)−b(v,z)]₊,
    C(v) = P(v) + Σ_w A(v,w) + 3000 L(v) − B(v).

Here G(t) = (1−2t)₊. For a base at v let β be the angle from
w to the nearer mate in that base. Take D to be the minimum
of (1−√2 tan β)₊ over such bases. For each contact at this
end add j(cos² 2β) to L, with

    j(t) = (−77+210t+35t²)/64,

and at a centre add (7+35 cos² 2α)/8 for the rotation α between
its mate frames. Real blockers in a matched pair cannot be
orthogonal because that would make another geometric base.
The virtual blocker enters only P. Thus 042c (2) gives, with
ten diagonal terms,

    10⁷ ≤ 78750 + 15850 U + Σ C.                              (3)

For each **nonterminal private ray** with m = 3 mark the pairs
to any two blockers in a common quarter between its mate
directions, working modulo π. With m = 4 mark all four. With
m ≤ 2 mark none. These choices do not depend on other marks.

At a **terminal, centre, or private ray with m ≥ 5** only mark
a pair if its other end marked it by the preceding rule. This
makes such a pair doubly marked. In particular these exceptional
rays have no singly marked comparison. The virtual contact
remains unmarked.

On a singly marked pair multiply the strength of the marking
ray by 39/40 for that comparison, then transfer 20644 of its
cost to the other ray. On doubly marked pairs use reserve 5700.
All other reserves vanish and all other weights are one.
No changes are made to winners.

At a private extra neighbour of a centre one contact is counted
twice in L, since the centre appears in two bases. Leave just
one copy at the private end and allow 7875 for the other at
the centre. This is safe because 3000 j ≤ 7875. Write Ĉ for the
resulting prices including the transfers. The changes preserve
an upper bound on the sum.

## 3. Private rays

We prove the following affine prices.

| Type | Upper bound on Ĉ |
|:---|---:|
| Private nonterminal | 199220 + 44920 m |
| Private terminal | 445500 + 44920 m |
| Ordinary centre | 300000 + 134760 m |
| Terminal centre | 586000 + 134760 m |

At a private nonterminal with m ≤ 4 every blocker has just one
harmonic term left and behaves as an ordinary private blocker
in the comparison. Thus the local bounds from 042c §5 apply
with the labels n,r,t,d there. For m = 1,2 use n,r and all
pairs of them. At m = 3 the two marks in one quarter have labels
t or d and the other label is n or r. At m = 4 every label is t
or d. These checks use only the indicated local marks and angles.
In particular they require no bound on the degree of the other
endpoint. In order m = 0 through 4 they give

    0, 152100, 289060, 333980, 378900.

The additional cases m = 5,6 have ordinary strengths and no
transfers. Drop all reserves in A and drop B entirely, both
changes increasing the bound. A calculation with the ordinary
gap sums of 057d §5 gives 409780 and 435655 respectively. See
the common numerical details below. All these estimates give
the first row.

### Private terminal estimate

At a private terminal all comparisons use ordinary strength.
Write q = √((1−d)/(1+d)) and use the half-circle bounds of
057d §2 with its functions H and B, denoting the latter here by
B₁(m,s,z) = B(1,m,s,z). For m = 0 the raw bound 373127
suffices. For m = 1 through 5 put s₊,s₋ equal to the cutoffs
of [virtual.py](virtual.py), first row of `CUT` indexed by m.

* For q ≥ 19/20 apply 057d (2) with both cutoffs s₋ and allow
  25875 m for the positive corrections. Evaluate at the two
  endpoints by the rule of 057d §2.
* For 1/√2 ≤ q ≤ 19/20 use 057d (5) with no change in P.
  Write R = Ĉ−P and P₀ for P omitting the virtual blocker.
  The bound is

      Ĉ ≤ 10⁷ [B₁(m,s₊,q)/2 + H_(1/q)(1/√3)] + (P₀+2R)/2.

  Again test the endpoints. Here R allows all the terminal
  reserves with the matching correction below.

| m | P₀+2R ≤ | Upper bound at q ≥ 19/20 | Upper bound at q ≤ 19/20 |
|---:|---:|---:|---:|
| 1 | 148346 | 383814 | 458138 |
| 2 | 294067 | 417826 | 535084 |
| 3 | 360279 | 456884 | 570140 |
| 4 | 423907 | 493595 | 603030 |
| 5 | 475657 | 526104 | 629559 |

This gives the second affine price. The row m = 2 needs some
turn saving even when both comparisons have reserves.

### Gap calculation

Use the ordinary gap function

    f(t) = 2 asin(sin(t/2)/√2)/π.

In each quarter take 10⁷ times the sum of f over the gaps between
blockers and endpoints, minus 10⁷/3. Add the positive allowances
18000 D and the harmonic term 3000 j at each blocker, using
two copies of the corrections for P₀+2R. Ignore all matching
savings except in that doubled calculation at m = 2 with one
blocker per quarter. At positions t and π/2+v subtract at least

    [13200−72000 |sin(t−v)|]₊.

Indeed in twice the matching reward we can lose at most 4·5700
to reserves, leaving 36000−22800 = 13200 as the constant term.

On a grid of step δ = π/480 maximise each quarter sum by keeping
for each number of blockers the largest sum ending at each knot.
Try all splits over the two quarters, and all knot pairs for
the exceptional two-blocker case. Use the same common random
rounding as 057d §5, adding a uniform offset before rounding
down. Endpoints are fixed. Every gap and every difference
rounds to one of the two neighbouring knots preserving its mean.
With at most eight gaps and six blockers the interpolation cost
apart from the turn term is at most

    8·10⁷ δ²/120 + 6·318000 δ²/8 < 40

by the second derivative estimates there. The turn correction
is 72000-Lipschitz. The expected absolute rounding error of a
difference is at most δ/2, so add 236 for that case. This also
covers a change of branch within a grid interval.

## 4. The centre

All its neighbours are private. At a centre, allow 15750 for
the pair of bases sharing it. Per blocker allow at most

    18000 + 2·7875 + 7875 = 41625

for D, two harmonics and the additional term transferred from
the private end. Subtracting the slope 134760 m leaves the price
P + 15750 − 93135 m. At a nonterminal centre use the raw U
bounds of [046f §2](../winner-backup/046f-both-mates-and-high-rays.md)
with no shared mate. In order m = 0 through 5 the resulting
prices after subtraction are

    15750, 157553, 299355, 299270, 265306, 212188.

At a terminal centre use the raw bounds of 057d §2 with r = 2.
Only m = 2 needs an improvement.

If the two D values add to at most 8/5, the allowance saves
at least 7200. Otherwise both D values are positive. Let β₁,β₂
be the two blocker angles to the nearer mate, each maximised
over the two incident bases. Then

    β₁+β₂ ≤ tan β₁+tan β₂ < 2/(5√2).

For one base and one blocker at angle β, the loss from that
blocker alone is

    10⁷ [f(β)+f(π/2−β)−1/3] ≤ 420000 β.

Indeed the function is concave, vanishes at zero and has initial
slope 10⁷(1/√2−1/√3)/π. By a union bound the real blockers
contribute at most 2·420000(β₁+β₂) < 238000. Add the m = 0
bound of 448723 for the virtual blocker alone. This improves the
raw m = 2 bound 763588 by more than 7200 in this case too.

The resulting terminal centre prices after subtraction, in order
m = 0 through 4, are

    464473, 578207, 585868, 557296, 550025.

This proves both centre prices.

## 5. Conclusion

In (3) use the affine bounds of §3. Since 134760 = 3·44920,
equation (2) pays for all the slopes. This gives

    10⁷ ≤ 78750 + 15850 U + 2·44920(45−h−U)
          + (28−2h+e)·199220 + (2−e)·445500
          + (h−e)·300000 + e·586000.

Use (1), since the coefficient of U is negative.

| h | e | Minimum U | Upper bound |
|---:|---:|---:|---:|
| 0 | 0 | 8 | 9998790 |
| 1 | 0 | 6 | 9958490 |
| 1 | 1 | 6 | 9998210 |

All three contradict the lower bound. This proves the theorem.

For the new numerical checks run `python3 -B marked_virtual.py`
from this directory with assertions enabled.
[The script](marked_virtual.py) uses the interval routines from
057d. The private estimates through m = 4 and the turn inequality
with reserves use the existing verifications of 042c. The contact
bounds in (1) use the separate check of 057i.
