# Five more bases after any of the rigid seven-base patterns

**Theorem, computer-assisted.** Consider an uncolourable list of
at most twelve required orthonormal bases of real rays in dimension
three. Impose at most one 1 per perpendicular pair.

Take any seven bases with no orthogonal triple assembled across
three pairwise disjoint bases. Join two of the seven if they share
a ray or if they are disjoint without a perpendicular contact.

* With at most **34 rays** in the list there must be **at least
  two edges** among the seven.
* Without a ray bound, the graph cannot consist of just one edge
  representing a shared ray. Nor can it be empty.

The cases with eleven or fewer bases are covered by
[057g](057g-four-more-bases.md) and
[057h](057h-two-missing-contacts.md). We handle twelve bases.
The classification of [057e](057e-seven-dense-frames.md) and
[057f](057f-almost-all-contacts.md) leaves three possible
seven-frame configurations. Call the seven frames old and the
five remaining frames new. Case 0 is the one-sharing pattern of
057g. Cases 1 and 2 are the disjoint patterns of 057h, in order.

The basic events are clashes between winners as in 057g. The
new ingredients for five additional bases are a fourth harmonic
bound on those five together, a count of the repeated slots, and
lower bounds on intersections of old-against-new clash events.

## 1. The ten new pairs

Put

    A = 0.01556,       P = 2A,       b = 0.0623,       d = 0.012.

A single disjoint pair clashes with probability at most P by 057g.
For frames F,G use the harmonic

    J = (35 Σᵢⱼ Rᵢⱼ⁴−63)/8,        R = FᵀG.

Charge every pair the price

    P − 0.00248 (J+77/32).

This is at least d since J ≤ 21/4. It bounds clash probability.
Indeed for a contacting pair write X,Y for the two squared cosines
of twice the contact angles of
[044](../winner-contact/044-simultaneous-winners.md). That note
gives cost at most P−0.0095(X+Y). By
[040b §2](../turn-count/040b-turns-and-the-fourth-harmonic.md),

    J+77/32 = (105(X+Y)+35XY)/32 ≤ 122.5(X+Y)/32,

and 0.00248·122.5/32 < 0.0095. If there is no contact the clash
is impossible, allowing a full d rebate.

The sum of J over the ten pairs is at least −5·21/8 by positivity
over all ordered pairs, as in 040b. Thus the prices sum to at most

    10P − 0.00248 (10·77/32 − 5·21/8) = 0.284075.              (1)

We keep a rebate of d per disjoint pair of new frames certified
to have no contact by the numerical test below.

## 2. Sharing and old clashes

Let I be the probability of at least one old clash. For a new
frame F write E(F) for the event that it clashes with at least
one old frame while the old frames have no clash among themselves.
Write C(F) for its probability. Let h(F) count slots of F occupied
by old rays. Use the provisional bound

    b(F) = b                      in case 0,
    b(F) = b−d h(F)               in cases 1 and 2.

We will isolate all potential exceptions. In cases 1 and 2 the
old frames use 21 distinct rays. Every geometric triple on those
rays is already old, so h ≤ 2. Let H be the sum of h over the
five new frames and V the number of pairs of new frames sharing
a ray. The 15 new slots introduce at most 13 new rays through
order 34. A new ray occurring r times contributes r−1 to the
repeated-slot count and binom(r,2) ≥ r−1 to V. Hence **H+V ≥ 2**.
Every sharing pair is eligible for the d rebate in (1), separately
from any disjoint pairs. Thus the five provisional bounds and (1)
together cost at most

    5b + 0.284075 − 2d             in cases 1 and 2.

Case 0 has no such deduction and needs no ray bound.

## 3. Listing frames whose provisional bound might fail

Use the actual coordinates of 057g and 057h. For any direction p
let S(p) be the set of old rays perpendicular to it. Follow the
finite construction in [057k §§3–4](057k-eight-frames-and-four-more.md).
Count contacts to old frames only when disjoint from F.

### F contains an old ray p

Two old rays in F determine it. With only one old ray p, a
contact through another slot determines that slot as the common
normal of p and its old partner. All such frames are in group 0
below. When every contact uses p, pick one old frame containing p.
For F to clash with no old clash, either p wins F but loses that
old frame, or the frame with which F clashes shares a ray with
the chosen old frame. The first event costs at most 2A by the
two old mates of p. Only in case 0 is a sharing pair possible
among the old frames, and even there at most one pair can supply
the second event, at cost P. These prices suffice since
2A < b−d and 2A+P < b.

### F contains no old ray

At most two contacts cost at most 2P < b. A possible repetition
in case 0 also merits a separate bound. Write x for the ray in
both old frames 5 and 6. Suppose F contacts both through x and
has at most one more contact. The two contacts through x use the
same slot y of F, as x is outside F. When y is weaker than x
use cost A once. When x is weaker, x must win at least one old
frame and have strength at most 1/√2, with no old clash.
The area calculation gives probability at most **0.0081** for
this latter event. Thus even with one other contact the total is
at most A+0.0081+P < b.

Consequently any still unpriced F has at least three distinct
old contact ends. Use these possibilities.

* **Group 0.** Some slot p has at least two old perpendiculars,
  and another slot contacts an old ray q. Then F is determined
  by p and q. As in 057k, try every common normal of two old rays
  as p and every old ray q ≠ p. Complete F using the common
  normal of p,q. Omit old frames and deduplicate by the sets S
  of the three slots. Keep every frame with at least three
  contacts or at least one old ray. This also covers the
  determined frames containing old rays described above.
* **Group 1.** Each slot has exactly one old perpendicular.
  The three are distinct and pairwise nonorthogonal by the
  common perpendicular argument of 057k. Solve the homogeneous
  quadratic there for every such triple and keep exactly the
  frames with the specified three singleton sets S.
* **Group 2.** All contacts use one slot p, with at least two
  old perpendiculars. Test all such non-old normals giving
  at least three contacts. The other slots can rotate. Test
  the 48 orientations per p from 057k §4, with the same extra
  allowance 0.0018. These bounds cover all rotations.

The counts and bounds are as follows. A frame in group 0 or 1
is called expensive if its computed upper bound exceeds b(F).

| Case | Group 0 | Group 1 | Rotation tests | Largest rotation bound before allowance | Expensive |
|---:|---:|---:|---:|---:|---:|
| 0 | 841 | 396 | 240 | 0.0604565392 | 32 |
| 1 | 1082 | 485 | 48 | 0.0604275772 | 56 |
| 2 | 1061 | 461 | 96 | 0.0604048929 | 45 |

## 4. Paying for the expensive frames

Use the order in which the checker generates the expensive frames.
Try each subset of up to five. For each F in the subset add the
computed upper bound on C(F) less b(F), with two deductions.

1. Deduct d for each earlier frame G in the subset such that all
   nine entries of FᵀG are certified nonzero. These are disjoint
   no-contact pairs eligible for the reserved rebate in (1).
2. Deduct the **largest** certified lower bound on
   Pr(E(F) ∩ E(G)) among earlier G in the subset, using zero if
   there is none. This is safe because the increment in the
   union of the events excludes every earlier event.

One can skip F if its net increment is nonpositive. Omitting it
can only increase later increments. The maximum sum of these
increments is the excess below.

| Case | Old clash I at most | Excess at most | Total at most |
|---:|---:|---:|---:|
| 0 | 0.3734018951 | 0.0245155871 | 0.9934924822 |
| 1 | 0.3976238830 | 0.0277749961 | 0.9969738791 |
| 2 | 0.3790007691 | 0.0405650236 | 0.9911407927 |

The total includes I, the excess, 5b and (1), with the deduction
of 2d in cases 1 and 2. Each total is less than one, proving
the theorem.

## 5. Verification

With assertions enabled run from this directory

    set -o pipefail
    g++ -std=c++17 -O3 seven_more.cpp -o /tmp/ks-seven-more
    python3 -B seven_more.py 0 | /tmp/ks-seven-more
    python3 -B seven_more.py 1 | /tmp/ks-seven-more
    python3 -B seven_more.py 2 | /tmp/ks-seven-more

[seven_more.py](seven_more.py) uses the fields and coordinates
of [seven_exact.py](seven_exact.py) or [near_exact.py](near_exact.py),
clearing denominators. Each quadratic uses the one-square-root
arithmetic of [eight_exact.py](eight_exact.py). For a diagonal
metric (a,b,c) the ordinary cross product multiplied componentwise
by (bc,ca,ab) gives the common normal. The numerical upper
bounds of [seven_more.cpp](seven_more.cpp) follow 057k §6.
In case 0 the common ray x is vertical. The extra height test
in §3 compares the squared vertical coordinate with the sum of
the other two squared coordinates using their intervals on the
chart. The disjoint no-contact test uses the same error 6·10⁷ on
scaled dot products as in 057k.

For the new lower bounds on intersections, count only squares
where both new frames are forced to clash with old frames by
singleton winner masks and no old clash is even possible.
Subdivide to depth corresponding to n = 512, charging forced
squares at n ≥ 64. Use the notation of 057g §3 with

    D = n² + (|u|+1)² + (|v|+1)².

The mass is at least 2n/(π D^(3/2)). Replace π by 3.142,
√D by an integer upper bound from bisection and round down to
units of 10⁻¹⁰.
