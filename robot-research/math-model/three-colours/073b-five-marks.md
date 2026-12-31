# Two selections on five marked rays

Take at most **seventeen** distinct real rays in dimension
three with all geometric perpendicularities and bases.
A colouring is a KS zero-one assignment. Coverage by bases
is optional.

**Theorem, computer-assisted.** There is a distribution on
colourings selecting each ray with probability at most **2/5**.
This is sharp. Except for one system up to rotation, **3/8**
suffices.

Equivalently the first bound guarantees that for any nonnegative
weights we can select at most 2/5 of the total weight while
hitting every basis. The reverse implication uses the elementary
separation of a compact convex hull from the downward box.
Only the direct implication is needed here.

**Sharp case for five marks.** Given a list of five rays,
repetitions allowed, we can select at most one entry, counting
multiplicity, with just the following exception. Use all thirteen
Yu–Oh rays, the nonzero triples in {−1,0,1} up to sign, and add

    (2,1,1)    (2,1,−1)    (1,−2,−1)    (1,−2,1).

Mark these four and (0,0,1). Every colouring selects at least
two marks. In particular **with a repeated mark there is no
exception**. The assertions are up to isometry and relabelling.

## Proof

Give any ray outside the bases zero. The remaining system is
covered. If it has a proper three-colouring, select a uniformly
random colour class. Every ray then has selection probability
at most 1/3. By [073](073-seventeen-to-need-four.md) the only
other possibilities are the six covered systems of order 17
there. There are then no outside rays.

Run the exact [check](five.py) with `python3 -B five.py`.
It uses the integer coordinate list of 073. Enumerate colourings
by picking one unblocked member of a still unhit basis until
all are hit. Every ray is covered, so all remaining bits are
zero. Each of the six systems has 24 colourings. For five of
the systems the code gives a list of eight colourings with each
ray selected at most three times. For system 0011 it gives
five with each ray selected at most twice. Sample uniformly
from these lists, allowing repetitions.

Where 3/8 suffices, the expected number of selected marks is
at most 15/8, even with repetitions. For 0011 the check tries
all 20,349 multisets of five marks on seventeen rays and retains
only the one displayed above. This proves sharpness of 2/5 as
well by averaging on that multiset.

## Application to cuts

In a ray-critical system through 31 rays, suppose no basis crosses
a cut with sides of sizes 17 and at most 14. There must be at
least eight crossing pairs. Indeed choose colourings independently
on the two sides. Each pair causes a conflict with probability
at most (2/5)(1/3), and there must be a conflict. The bound rises
to nine when the side of order 17 has a proper three-colouring.
No restriction on repeated endpoints is needed. The five-mark
version also applies to the contact masks of
[072g](../rigid-pieces/072g-twelve-unknown-rays.md), where the
same contact may block more than one vertex.
