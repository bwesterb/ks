# Completing a dominating Yu–Oh thirteen

Let Y be the thirteen rays through nonzero triples in {−1,0,1}³.
Its three axes, six plane diagonals and four body diagonals are
called poles. Use the full orthogonality graph and all geometric
bases of the given real rays in dimension three.

**Theorem, computer-assisted.** Suppose X contains Y and every
ray in X outside Y has a neighbour in Y. Through order 31 there
are exactly **six** uncolourable possibilities with Y fixed.
These are the signed coordinate permutations of the
[Conway–Kochen set](../../experiments/local-minimality/ck31.txt).
They form one congruence class.

More strongly, in every other such X through order 31, there
is a colouring selecting **one body diagonal**. No criticality,
coordinate-field condition on X, or assumption on the number of
geometric bases is needed.

This is a graph condition. If one sees Y as a subgraph, choose its
three axes as the reference frame. Each of the other three bases
specifies two plane lines, with slopes \(a,-1/a\) and similarly
for b,c, using cyclic coordinate ratios. The slopes are nonzero
and finite because the axes are already taken. Each body label
is orthogonal to one line in each plane. Thus its three cyclic
ratios are drawn from the three pairs and have product one.
The four sign rows for the logarithms of their absolute values
are the four rows \((\pm1,\pm1,\pm1)\) of one parity, up to
column signs. Indeed label the lines in each pair by the signs of
their slopes in the original Y graph. The three line labels
prescribed at a body have product one by the coordinate ratios
of its height-one representative. Relabelling which line is first
in any one pair flips that column uniformly. The three columns are orthogonal,
so all three absolute slopes are one. This proves rigidity even
when extra edges are allowed in X.

## 1. Three kinds of outside requirement

Write an outsider's **support** for its set of neighbours in Y.
A ray in no basis can always be restored with value zero, so
remove such outsiders for now. There are at most 18 outsiders.

* A ray completing two poles is one of twelve C positions, signed
  permutations of (1,1,2). These are all the outsiders with two or
  more supports, by [049r §2](049r-six-independent-pairs.md#2-finite-reduction).
  They each have two perpendicular supports. No two C are perpendicular.
* A basis with exactly one pole is a pair at this pole. Each
  endpoint has just that support. Distinct pairs are disjoint by
  uniqueness of each mate.
* An entirely outside basis has one of **twelve** possible
  positions, four rational and eight over \(\mathbb Q(\sqrt5)\).
  The 36 individual positions are distinct.

For the third assertion, if the three supports are p,q,r for rays
x,y,z, they are distinct and pairwise nonperpendicular. A common
support would have to be the third outsider. Perpendicular supports
would make a square. As in [049m §1](049m-dominating-nineteen.md#1-three-kinds-of-new-bases),
use \(x\perp p\), \(y\parallel x\times q\), \(z\parallel x\times y\)
and solve

\[
 (x\cdot q)(x\cdot r)-(x\cdot x)(q\cdot r)=0 .
\]

This has no root at \(x=p\times q\). Thus the chart
\(x=t(p\times q)+p\times(p\times q)\) suffices. Trying each
unordered triple of supports in one order already includes every
basis by renaming its three rays. The [generator](yu_completion.py)
uses both real roots when distinct, removes repeats, and verifies
the counts above.

## 2. Selecting a body diagonal

The graph on Y has four bases. Fix any one body diagonal and
one axis as selected. In each of the two plane pairs which
remain to be met, exactly one line is compatible with the body.
The two forced lines are compatible with one another, since
they have overlapping nonzero coordinate in precisely one
position. Thus there are twelve choices. Conversely, another
body would switch at least one of these two choices, so these
are all colourings of Y selecting a body.

The twelve choices are permuted transitively by signed coordinate
permutations. Each body occurs in three, and every other pole
in four. In any one choice, pairs at selected poles need no new
selection. Call a pair active if its pole was not selected.

**Key property.** Any subfamily of at most six active pairs,
with both endpoints available, admits an independent transversal
by [049r](049r-six-independent-pairs.md). Its poles omit the
selected body diagonal.

## 3. Generating new positions

Start a known set K with all the positions in the actual outside
bases. K counts only outsiders. Until no colourings remain,
colour \(Y\cup K\), selecting a body diagonal. Every additional
requirement has one of two forms.

1. A singleton w completes p,a with p a pole and a a known
   perpendicular ray in \(Y\cup K\).
2. A whole pair lies outside \(Y\cup K\).

No outsider can occur in two such requirements, by §1. Ignore
inactive pairs and singletons whose known neighbours already
satisfy their basis. A selected pole cannot block an active
pair, because its endpoints have a unique support. Likewise
a singleton that must be selected has no selected support.

Suppose at most six whole pairs are active. Take the selected
members of K as sources. For each prospective singleton with
both defining rays unselected, take its known position
\(p\times a\) as an optional source, mandatory if present.
Whenever a selection u blocks one endpoint x of a remaining
active pair at p, the positions of that pair must be

\[
 x\parallel p\times u,\qquad v\parallel p\times x .
\]

Take v. If there is no conflict after exhausting such steps,
the remaining active pairs have both slots available. The key
property of §2 completes the selection. Thus failure forces
a conflict between sources or their descendants.

Use the single-path certificate proved in
[049m §3](049m-dominating-nineteen.md#3-pairs-with-unknown-positions).
The forced selections form a forest. For two conflicting
selections follow the first branch down and the second branch
backwards, ending at their common ancestor or the other root.
Reversal is valid because blocking v of the displayed pair forces
x, which is perpendicular to u. One path of at most six steps
therefore suffices, using distinct whole pairs and ending at
a conflict with a source or an earlier step.

An **option** consists of the two endpoints of every pair on
such a path together with any optional sources needed at its
ends, paid once each. If two sources conflict directly the
path has length zero. All added positions are distinct and
outside \(Y\cup K\). To find options try all possible unselected
poles at each step. The two endpoints must have that pole
as unique support. Stop at a conflict with a mandatory source
or a previous step. For an optional source, also try continuing
as if it were absent.

Whenever X admits no required colouring, at least one option
is present for the chosen colouring of \(Y\cup K\), provided
it has at most six active whole pairs. Include this option in
K and start again. All positions generated in this way have
coordinates in \(\mathbb Q(\sqrt5)\), even though unknown pairs
in X may initially have arbitrary real positions.

## 4. Finding a suitable colouring at every step

Put \(k=|K|\).

* **k ≥ 5.** At most thirteen positions remain, hence at most
  six whole pairs. Take any extending colouring.
* **k = 3 or 4.** There may be seven whole pairs. In every
  such case encountered, the computation finds a family of
  extendible choices whose selected poles jointly cover Y.
  Choose one extension for each and branch over the union
  of their lists of options. If seven pairs are present, at
  least one of these choices selects one of their poles. If
  fewer pairs are present any will do.
* **k = 0.** There are at most nine pairs. For m such pairs
  a uniformly chosen colouring of §2 selects at least \(m/4\)
  of their poles on average, counting repetitions. Hence some
  choice leaves at most \(\lfloor3m/4\rfloor\le6\) active.
  By symmetry we may rotate the whole configuration by a signed
  coordinate permutation so this choice is the first in the
  list. This reduction applies here because the set of outside
  bases is empty. The first step has 421 options, each of size
  at least four. Indeed the only sources are optional C positions,
  no two of which are perpendicular. Using one pair ending at
  a different C costs four. A single projection cannot end
  perpendicular to its own source since the projection is nonzero.

Sizes one and two never arise. No choice of a particular unknown
pole or placement is made in this argument.

## 5. Verification

In this directory run with assertions and overflow checking

```sh
g++ -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
    -fno-sanitize-recover=all yu_completion.cpp -o /tmp/yu_completion
python3 -B yu_completion.py | /tmp/yu_completion
```

The [checker](yu_completion.cpp) tries every subset of up to
six of the twelve outside bases. At each step the known graph
is the full geometric graph. If more outside bases have appeared
than were chosen initially, the branch is discarded, since all
actual outside bases were included from the start. Within one
initial choice repeated known sets of size at most nine are
merged. Larger repeats are harmless. Every ray of K is in a
basis of \(Y\cup K\), so branching on an unmet basis suffices
to find extensions. On a branch with no extension selecting
a body, the checker verifies that K coincides with one of
the six target position sets. It also checks directly that
each target is uncolourable without any restriction on the
colouring of Y.

| k | Initial sets | Nodes | After checking outside bases |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 3 | 12 | 12 | 12 |
| 4 | 0 | 2 | 2 |
| 5 | 0 | 3 | 3 |
| 6 | 66 | 100 | 100 |
| 7 | 0 | 202 | 202 |
| 8 | 0 | 85 | 85 |
| 9 | 220 | 331 | 331 |
| 10 | 0 | 469 | 469 |
| 11 | 0 | 1,445 | 1,445 |
| 12 | 495 | 2,052 | 2,052 |
| 13 | 0 | 4,631 | 4,631 |
| 14 | 0 | 10,019 | 10,019 |
| 15 | 792 | 23,881 | 23,881 |
| 16 | 0 | 43,275 | 43,275 |
| 17 | 0 | 96,211 | 96,190 |
| 18 | 924 | 170,509 | 170,504 |
| Total | 2,510 | 353,228 | 353,202 |

The 45 leaves with no extension all give the stated targets.
The run took about eleven CPU seconds. Since each leaf uses
all eighteen outside positions, there is no room to add any
of the initially discarded rays. This proves the theorem.
