# Three forced ones on 24 rays need a degree-five mate

Use every perpendicularity and geometric basis of a
colourable set of at most 24 distinct real rays in
dimension three.

**Theorem, computer-assisted.** If at least three rays are
forced to one, some forced one has a mate of degree five.
A mate is another member of an incident basis.

In particular, under the hypothesis that all mates of
all forced ones have degree at most four, **at most two**
rays are forced to one. The reduction from
[051j](../connectivity/051j-five-horizontal.md) could
remove that hypothesis if its outstanding cases close.
No such cases are assumed closed here.

## Reduction and check

By [057zzg](057zzg-always-assign-zero-on-23.md) we may
assume order 24. A neighbour of any forced one has degree
at most five by [037](../prescribed/037-horizontal-choice.md).
Suppose all mates have degree at most four. Each forced
one occurs in a basis since otherwise it could be set to
zero. By [057zzi](057zzi-one-wing-and-two-pairs.md) each
occurs at least twice.

The case of at least four forced ones was excluded in
[057zzn](057zzn-four-ones.md). Apply the same proof to
**exactly three**, still allowing twofold and threefold
centres by [051k](../connectivity/051k-degree-four.md).
The first hand argument of 057zzn §1 about the number
of selected rays is not used. Neither is the stronger
twofold conclusion of
[057zzh](057zzh-two-wings-suffice.md).

For b threefold centres there are 6+b star bases and
at least 12+2b−3 distinct mates, since two centres
share at most one mate. Thus there are at most 12−2b
residual vertices. That is the only change in the size
estimates of 057zzn. The [same checker](four_ones.cpp)
now accepts f = 3. At this value it applies squared-cosine
interval tests at depths 1, 8 and 34 to terminal graphs
passing the strict comparisons. The original runs with
f ≥ 4 use exactly the previous tests.

From this directory use C++20 with assertions enabled.
The renamed old entry point may generate a warning and
is never called.

    g++ -std=c++20 -O3 -march=native four_ones.cpp -o /tmp/four-ones
    /tmp/four-ones 3 3

Here are cumulative counts, through each indicated b.

| Through b | Shapes | Passing initial good test | Nodes | Final strict tests | Left |
|---:|---:|---:|---:|---:|---:|
| 0 | 1827995 | 1059173 | 32545620 | 874 | 0 |
| 1 | 1926268 | 1131370 | 40715790 | 976 | 0 |
| 2 | 1928975 | 1133719 | 41991247 | 992 | 0 |
| 3 | 1929024 | 1133767 | 43496174 | 992 | 0 |

The full run took about five minutes on one core.

## A deletion consequence at order 25

Suppose there are at least four forced ones on 25 rays and
all their mates have degree at most four. **Every vertex
has degree at least three**, including any private forced
one. Indeed the degree assertion outside the forced ones
is proved in [057zzp](057zzp-four-ones-on-twenty-five.md)
§1 without using their multiplicity. For a forced one u
of degree two, delete it. Every colouring extends by giving
u the value dictated by its two mates. Thus at least three
forced ones remain on the 24 vertices. No new ones are
forced there, since every original colouring restricts to
the smaller system. This contradicts the present theorem.

More generally, deleting any vertex on 25 rays under these
hypotheses leaves at most two forced ones. Thus every
vertex outside the forced ones is essential to at least
two of their individual obstructions.
