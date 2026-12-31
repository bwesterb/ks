# Ten active positions or more in the Yu–Oh closure

Let X contain the thirteen Yu–Oh rays Y with
\(|X|\le31\), using distinct real rays in dimension three.
Let C be the twelve terminal completions from
[049zd](049zd-fourteen-rays.md), put \(Z=Y\cup C\) and
\(P=X\cap Z\). Assume at most fourteen members of X lie
outside P. In particular this holds when X contains a
covered seventeen-ray obstruction from
[073](../three-colours/073-seventeen-to-need-four.md).

Generate Q from P by adjoining rays of X having two
neighbours already obtained. Call a member of \(K=Q\setminus P\)
active if it lies on a basis of Q.

**Theorem, partly computer-assisted.** If X is uncolourable,
there are at least **ten active members of K**. This count is
sharp for Conway–Kochen. In particular at any of the covered
seventeen-ray obstructions at least **27 rational positions**
are generated in its coordinate frame.

Retain P and delete rays outside it while preserving
uncolourability until every remaining outsider is essential.
On the resulting system either all rays are generated, or
the graph on the rays outside Q is a single triangle. In
the latter case each vertex of the triangle has a different
support in Q, and every colouring of Q selects all three
supports.

## 1. What a further triangle or two would force

Use [049zm](049zm-nine-active-rays.md) on the minimised X.
All of K is active and \(k=|K|\ge9\). The conclusion on
unminimised X will follow since generation steps and old
bases are preserved under enlarging a family. The nineteen
fixed vertices of [049q](049q-nineteen-fixed-vertices.md)
already force Conway–Kochen, giving ten active positions
as in [049zg §2](049zg-two-new-bases.md). Exclude this
case in what follows.

Write \(H=X\setminus Q\), \(h=|H|\), \(c=|P\cap C|\).
As in 049zm the graph on H may be empty, a triangle, or
two triangles sharing a vertex. There are no bases crossing
this cut. A vertex of H has at most one neighbour in Q,
its support. Vertices of H of degree two within H have
such a neighbour by essentiality.

* At \(h=3\) the supports are distinct since any two
  vertices have a common neighbour. If any support could be
  omitted on Q, one could select its neighbour on H.
  Thus all three supports must be selected on every colouring
  of Q.
* At \(h=5\) write z for the common vertex. It must have a
  support always selected on Q, since otherwise one could
  select z. The four leaves have four further distinct
  supports. Each pair of leaves on different triangles could
  be selected if both supports were omitted, so all four
  corresponding pairs of supports are unavoidable on Q.

Assume \(k=9\). If every member of K has degree at least
three within Q, §3 shows that Q is colourable and every
single vertex can be omitted. This excludes all three cases.
Otherwise there is a vertex b of K of degree two in Q.
Its degree in X is at least three, so \(h=3\) or \(5\).
For \(h=5\) we also have \(c\le4\).

## 2. Removing one or two vertices of degree two

Since b is active, it lies on one basis of Q and any
colouring after deletion of b extends across b. The other
eight members of K are still generated, by the observation of
049zm §2. Write D for their set. Between six and eight
members of D are active in \(P\cup D\). Each inactive
position may be left at zero when extending a colouring
of the active ones.

The following tests will give one of two conclusions. A
bound on unavoidable pairs is needed only for \(h=5\).

1. Every vertex of \(P\cup D\) is omittable and at most
   three pairs are unavoidable.
2. There is a second vertex e of degree two, active in D,
   such that in \((P\cup D)\setminus\{e\}\) every vertex
   is omittable and at most one pair is unavoidable.

Either suffices. Extend the indicated colourings across the
deletions. In the first case b alone might be forced, in
the second only b and e. This rules out \(h=3\). For \(h=5\),
one exceptional position has to be the support of z, leaving
at least four unavoidable pairs outside b in case 1.
In case 2 at most one of the four leaf supports is exceptional,
so at least two of the four crossing pairs lie outside
both exceptional positions. This is also impossible.

Here are the tests, with the number a of active vertices in D.

* For \(a=6\) use the table in
  [049zj §4](049zj-eight-active-rays.md). It gives all single
  omissions and at most three unavoidable pairs at budget four,
  proving case 1.
* If \(a=7\) or \(8\) and some active e in D has degree two
  within \(P\cup D\), delete it as well. There are now seven
  generated positions outside P, between four and seven
  active. With five to seven active, use 049zm §2.
  With four active use 049zj §4. These give case 2.
* If \(a=8\) and every member has degree at least three,
  the last test in 049zm §3 gives case 1.
* Suppose \(a=7\) and each of the seven has degree at least
  three in \(P\cup D\). The claim on single omissions follows
  from 049zj. At budget four, count how many of the seven can
  be generated using just P and these seven. If all, 049zj
  already suffices. For counts 1, 2, 3, 5 and 6 repeat its
  active-position test, retaining only assignments of these
  counts with at most four required C positions. It gives
  at most one unavoidable pair. For counts 0 and 4 use
  all eight generated positions, allowing the eighth to
  be selected as well. This gives no unavoidable pair.

This proves the deletion step.

## 3. Nine generated positions without a deletion

Use the generator of [049zh §1](049zh-six-generated.md)
on the nine active positions, with support in P, mixed
edges M and support counts truncated at two. Each vertex
must have degree at least three within Q. Since every
vertex has some neighbour in K, the truncated count suffices
for this test.

Recall the set D of [049zg](049zg-two-new-bases.md), now
reusing the letter for the 72 positions outside Z obtained
as common perpendiculars of two members of Z. We use two
finite lists to shorten placement.

**The first list.** A vertex with two or more supports lies
in D. Every member of D has at most three neighbours in Z
and at most three in D. At most one of the neighbours in D
shares a support in Z with it. These bounds are verified by
dot products. In particular any vertex with two or more
incident M edges lies in D and has at most one neighbour
of this same kind along M. Also two leaves of the graph
on K cannot have a common neighbour. A leaf must have two
supports by degree and its sole edge must be in M. Such
a common neighbour would itself have two incident M edges.

**The second list.** A rational triangle outside Z having
a support in P at each slot occurs on a list of **88**
unordered triangles. Indeed at each slot use its neighbour
in Y if there is one, otherwise some support in P. A slot
cannot have two neighbours in Y since that would place it
in Z. No two slots have a common support, since the third
slot would equal that support. Thus among Y and the three
chosen labels each slot has exactly the specified support.
This is the test of [049zd §3](049zd-fourteen-rays.md).
Take the rational rows there and forget the labellings.

Form W from D and all members of these 88 triangles by
also adjoining each of their mates at every support in Z.
Here the mate of x at p is the common perpendicular of
x and p. The union W has 468 positions. It is disjoint
from Z by the description of perpendicular pairs within Z.

Mark every vertex with two or more supports and every
vertex in a triangle in K with all three slots supported.
Then mark all their neighbours along M. All marked
positions belong to W. Use the same greedy generation as
in 049zh. At marked positions one can use the finite list
and precompute its perpendicularities. In particular the
checker restricts the second group above to the members
of the 88 triangles.

Positions outside these lists are still allowed at unmarked
vertices, by taking cross products as usual. Such a vertex
has zero or one support. This precludes membership in Z
because every member of Z has at least two neighbours
in Y. Test exact contacts with all earlier positions and
use the support consistency tests of 049zh throughout.
The first vertex is placed up to signed coordinate permutations.
These permutations leave W invariant.

As in 049zj, test all 24 old choices and independent
subsets of K, retaining every colouring compatible with
the specified contacts and bases. Every case apart from
the nineteen-ray exception has a colouring, and in fact
allows omission of every single position. This establishes
the assertion used in §1.

## 4. Reproduction

In this directory run

```sh
python3 -B yu_active.py --delete
python3 -B yu_large.py
```

The [deletion driver](yu_active.py) and [checker](yu_active.cpp)
give the last two tests of §2. For the eight-position
test the resulting graph and types determine exactly how
many positions are generated when the inactive one is not
used. No restriction is needed on the degree of that
inactive position.

| Positions | Assignments after nineteen-ray test | Failures of single omission | Maximum unavoidable pairs at budget four |
|---:|---:|---:|---:|
| 7 | 45,795,372 | 0 | 1 |
| 8 | 175,715 | 0 | 0 |

The [second driver](yu_large.py) and [checker](yu_large.cpp)
implement §3, using the common [position data](yu_positions.hpp).
The input contains 879 graphs of order nine. There are
5,056,324 assignments before the nineteen-ray exclusion
and 4,523,342 after it. None fails a single omission.
The output rows beginning with F count assignments by the
number of required terminal completions and the number of
positions forced to one.
