# Three forced supports and a missing old selection

Use \(Y,C,Z,P\) from
[049zq](049zq-fourteen-and-beyond.md). Work with all geometric
bases and perpendicularities on distinct real rays in dimension
three. For X containing Y, close \(P=X\cap Z\) within X under
taking the common perpendicular of any two positions already
present, whenever that perpendicular lies in X. Write Q for
this closure and K for \(Q-P\).

**Theorem, partly computer-assisted.** Suppose
\(|X|\le31\) and \(|X-P|\le14\). If X is uncolourable, either
X is Conway–Kochen or Q contains a basis lying entirely in K
on which some slot has **no neighbour in P**.

In particular, this is a necessary new type of basis for any
alternative completion of a covered seventeen-ray obstruction
from [073](../three-colours/073-seventeen-to-need-four.md).
All three slots of this basis are rational. No hypothesis is
imposed on the coordinates or supports of positions outside Q.

## 1. Reducing the last triangle

Retain P and delete other positions until every remaining
outsider is essential. Generation steps on the smaller set
are also generation steps on the original one, so it suffices
to find the required basis after this reduction. Use the same
notation for the reduced set and its closure.

Suppose every basis entirely within K has a support in P at
each of its slots. By [049zn](049zn-ten-active-positions.md)
we have \(k=|K|\ge10\), and every member of K is on a basis
of Q. Either \(Q=X\) or \(X-Q\) consists of three rays in
one basis. The former case is covered by 049zq, since all
members of K are rational by generation.

In the latter case each of the three remaining rays has
one support in Q. The three supports in Q are distinct and
must all be selected on every colouring of Q. No basis
crosses the cut. In particular Q itself is colourable by
essentiality. Each member of K has a neighbour in P. Indeed
it is on either a supported basis within K or a pair with a
pole in P.

We have \(10\le k\le11\). Pad P by adding old terminals if
necessary so that \(c=|P\cap C|=15-k\), keeping the same k
positions of K. This makes \(|P\cup K|=28\). All original
generation steps still work within this set, and every
colouring must still select the same three supports.
The added terminals are used only for the test on these
28 positions.

## 2. Tracking a missing old position

We prove by finite search that the three forced selections
on \(P\cup K\) are impossible. The nineteen-position exception
of [049q](049q-nineteen-fixed-vertices.md) may be omitted.
Indeed if present on the padded 28 positions, adjoining the
three further rays gives an uncolourable system of size 31
with the nineteen positions, hence Conway–Kochen. Its
ray-criticality then gives the same conclusion for the
original system.

If any ray of \(P\cup K\) is always selected, at least one
member of P is never selected. A ray of K has a neighbour
in P, and a member of P has a neighbour even in Y. We
carry a set B of candidates for such a missing old position,
starting with \(B=P\).

Start L at the union of all bases contained in K as in 049zq.
Even at the outset at most eleven positions are unknown.
For any colouring of \(P\cup L\), let S be its selections
within P. If the missing position is in \(B\cap S\), that
colouring must fail to extend. Branch over all its projection
options as in 049zq §3, keeping \(B\cap S\) as candidates in
the children. For the other branch keep \(B-S\) at the same
set L. Continue until B is empty or no colouring selects a
member of B. The checker uses any one extending colouring per
old choice, preferring choices that cover many candidates.

If B is still nonempty, use generation. Unless L already
equals K, some new ray a has two neighbours in \(P\cup L\).
It has a support in P and lies on a pair. With two or more
supports in P it belongs to the list D of 049zq. With just
one, it is the common normal of its support and a member of
L. In either case try all such positions, including a mate
at an old pole. This is the initial growth rule of 049zq,
now guaranteed directly by generation. We use no exclusion
for positions all lying in W.

At the full size k, intersect the selections over colourings
of \(P\cup K\). It suffices to find colourings whose
intersection has fewer than three members. In each old
choice we branch on an unmet basis, selecting one available
slot and blocking its neighbours. Stop once all bases are
hit, setting unused slots to zero. This supplies a family of
valid colourings. If more than three vertices of K have
degree two within \(P\cup K\), we can discard the case
immediately. Each such vertex must have acquired at least
one neighbour on the last triangle by essentiality, and the
triangle has only three contacts with Q. Padding can only
increase the degree within \(P\cup K\).

## 3. Verification

The [checker](yu_marks.cpp) shares the integer
[projection code](yu_walk.hpp) with 049zq. From this directory
run the [driver](yu_walk.py) as follows.

~~~sh
python3 -B yu_walk.py marks
~~~

| c | k | Terminal orbits | Initial unions | Projection calls including sources | Full lists | Growth calls | Surviving triples of forces |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 11 | 27 | 80,542 | 12,813,544 | 264,673 | 72 | 0 |
| 5 | 10 | 38 | 162,937 | 17,996,329 | 295,743 | 2,761 | 0 |

No complementary triangle is left. The conclusion describes
an obstruction **inside** the closure, and allows additional
bases with unsupported positions outside it.
