# Two perpendicular forced zeros need 23 rays counting the terminals

**Theorem, computer-assisted.** Suppose a finite system of real
rays in dimension three forces both v,w to zero, with v
perpendicular to w. Then there are **at least 23 distinct rays
counting both terminals**. In particular at least 21 other
rays are needed regardless of the number of required bases.

Here a forced zero means that the value one is impossible.
The result applies with all geometric constraints or any
sublist. A terminal outside the system can be adjoined with
its perpendicularities. The conclusion counts the union of
the original rays with the terminals.

Equivalently, on at most 23 rays a forced one must occur in
**at least two required bases**. This follows by deleting
the forced one and considering its two mates in a single
required basis. If either mate could be one, setting the
deleted vertex to zero would work. With no required basis
there, use [037b](../prescribed/037b-forced-one.md) on the
other rays.

## 1. Five pairs at a degree-four mate

Here and below impose every perpendicularity and geometric
triple, except for any specified omissions of triple
requirements. Suppose u cannot receive zero on 23 rays.
Every mate v of u has degree at most four by
[037](../prescribed/037-horizontal-choice.md).
Every ray other than u must be in a required basis, since
we could otherwise delete it, give u zero by 037b and restore
it at zero.

**Claim.** If the degree of v is four, at least five required
bases consist of two active rays and a horizontal. Here
horizontals are the four neighbours of v, and active rays
are the eighteen remaining rays other than v. This also
holds with some triple requirements omitted, provided one
at v,u remains required.

Indeed v cannot receive one. There is a contradiction on the
active rays using all active triples and the perpendicular
pairs whose completion is a horizontal in a required basis.
Use [051g §2](../connectivity/051g-low-degree-mates.md)
with the following restriction. If there are at most four
such pairs, the order-eighteen search only needs its part
through four pair contexts, already used in
[056bi](../base-types/056bi-two-zero-cost.md).

For clarity, take a smallest contradictory subset of active
rays. Its size must be seventeen or eighteen by
[051b §1](../connectivity/051b-twenty-three-on-one-side.md).
Retain every active triple there, a minimal list of pair
contexts, and a minimal collection of further active
perpendicularities. At least three distinct horizontal labels
occur on the retained pair completions.

* With at most one label, giving the label zero is possible
  on the subset together with it by 037b, meeting the active
  requirements. If no label occurs, take a colouring of the
  subset alone.
* With two labels the subset together with those labels
  forbids simultaneous zeros. By [051c](../connectivity/051c-sharp-two-zeros.md)
  this takes twenty rays. By [051f](../connectivity/051f-two-zero-equality.md)
  the common perpendicular of the labels would be perpendicular
  to a third ray of this subsystem. That common perpendicular
  is v and all remaining rays are active, a contradiction.

Use the four-horizontal test of 051g. The order-seventeen
enumeration of [030c](../active-extension/030c-eighteen-nonorthogonal.md)
gives 1386 grouped inputs. At eighteen the enumeration through
four pairs gives 2878 grouped inputs. Assign the retained
pairs to the four horizontal labels, with p = 1 or 2
perpendicular pairs of labels. We apply the
[squared-cosine test](../squared_intervals.hpp) after assigning
labels, without the preliminary depth-34 filtering of the
grouped inputs.

| Active subset | p | Assignments | Depth 1 | Depth 8 | Depth 34 |
|---:|---:|---:|---:|---:|---:|
| 17 | 1 | 8868 | 152 | 24 | 6 |
| 17 | 2 | 1426 | 4 | 0 | 0 |
| 18 | 1 | 24478 | 1224 | 180 | 61 |
| 18 | 2 | 6229 | 80 | 26 | 0 |

For a subset of seventeen, the eighteenth active ray belongs
to a required basis. Enumerate such a basis as in 051g.
Of the 130 trials, 30 survive depth 34. On these 30 graphs
and the 61 in the third row, test all further possible edges
individually at depth one, keeping even mutually incompatible
successes. There are 647 and 1057 trials with 27 and 23
successes respectively. As in 051g the resulting enlarged
graphs each have a colouring with v zero giving any specified
horizontal zero. Taking u as the specified horizontal gives
the contradiction proving the claim.

## 2. Two perpendicular forced zeros

Suppose now that v,w are perpendicular and both forced zero
on at most 22 rays including them. Adjoin their common
perpendicular u with the required basis (u,v,w). It is forced
one, so by 037b u is new and the new order is 23. Apart from
the one basis at u impose just the geometric bases of the
original system.

Each of v,w is in a second required basis by the single-basis
argument of [056bi §4](../base-types/056bi-two-zero-cost.md).
Indeed each has at most two contacts among the twenty other
original rays, and their contact sets are disjoint. If at most
one had a second basis, any colouring of the twenty missing
all contacts of one side would allow a choice of v or w.
If both sides are missed, choose the side having a second
basis when present. Both contact sets would therefore have
to forbid simultaneous zeros, contradicting 037b or the
uniqueness in 051f.

Write the two further bases as (v,a,b) and (w,c,d).
Call a,b,c,d the labels and write P for the sixteen other
rays. No label in the first pair is perpendicular to one in
the second. Indeed in the frame (v,w,u) their only common
nonzero coordinate is along u. All rays of P are active at
both v,w.

A **mark** at a label is a perpendicular pair of P completing
a basis with that label. At v the required pairs of §1 are
(c,d), completed by w, and all marks at a or b. Consequently
there are at least four marks at a,b together. Both labels
are used by the three-label conclusion of §1. The same holds
at c,d.

## 3. At most four intersections

The marks at a,b form a matching and so do those at c,d.
A vertex in both matchings belongs to a cell of a two by two
array with rows a,b and columns c,d. Each cell has at most one
vertex by uniqueness of the common perpendicular of its labels.
Also **no mark contains two cell vertices**. In the first
matching they would have to be in the same row and different
columns. Their projections on the plane normal to w would be
perpendicular, while their components along w are nonzero.
The second matching is symmetric.

Thus if the two matching sizes are L,R and the number of
occupied cells is I,

    L,R ≥ 4,    2(L+R)−I ≤ 16,    I ≤ 4.

Take L ≥ R, order the mark counts within each side, and use
lexicographically greatest cell occupancy among remaining
symmetries. Each occupied cell accounts for its vertex and a
separate partner on each side. All unassigned marks use fresh
vertices. There are just 47 initial graphs in this test.

## 4. A single selection among the four labels

With u zero exactly one of v,w must be one. Equivalently
select exactly one of a,b,c,d. A selection of a or b
requires w one and v zero, and similarly c or d requires
v one and w zero. This handles every basis at v,w.

All remaining required bases are the marks with their labels
and triples on P. Each vertex of P must be covered by one
of these bases by the restoration argument in §1. Starting
with the marks, enumerate the complete list of triples on P.
The three corners of a new triple have current pairwise
distance at least four. A shorter path would repeat an edge,
give the edge an existing completion or create a square.
Similarly after all the triples are present, any omitted edge
on P and the labels has endpoints at distance at least four.

For each pattern form the independent selections on P and
the labels meeting every required triple and the four-label
requirement. Every such selection must contain some additional
edge. Branch on all the possible additional edges of one
surviving selection, choosing a selection with fewest
possibilities. If these are exhausted the pattern has been
excluded. If no selection remains, test the graph including
the imposed edges at interval depth one.

The test covers 61,015 triple patterns, 1,181,248 initial
selections and 644,255 search nodes. All 42,186 interval tests
exclude the graph. This proves the theorem.

## Reproduction

Use assertions and a C++20 compiler. The first log for
[few_pairs_23.py](few_pairs_23.py) is the order-18 log
through four pairs used in 056bi. The remaining argument
or arguments are the order-17 log or logs of 030c. The
first two commands regenerate the first log if necessary.
The [two-terminal test](perpendicular_zeros.cpp) uses no
logs.

    g++ -std=c++20 -O3 -march=native -DKS_ENUM18 ../active-audit/classify.cpp -o /tmp/ctx18
    /tmp/ctx18 18 0 4 > /tmp/k04
    python3 -B few_pairs_23.py /tmp/k04 /tmp/ks-ctx17
    g++ -std=c++20 -O3 -march=native perpendicular_zeros.cpp -o /tmp/ks-pz
    /tmp/ks-pz
