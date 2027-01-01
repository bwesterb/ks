# Six independent choices among sixteen rays

Take a multiset of W real rays in dimension three. An independent
selection consists of pairwise nonorthogonal rays, counting **all
copies** of a selected ray. There is no requirement to meet bases.

**Theorem, computer-assisted.** For W ≤ 16 there is an independent
selection of weight at least ⌈W/3⌉, with **exactly one exception**
up to isometry. It has W = 16, no repeated rays and independence
number five.

The exception consists of the thirteen [Yu–Oh](https://arxiv.org/abs/1109.4396)
rays Y, represented by the nonzero triples in {−1,0,1} up to sign,
together with the three cyclic permutations of

    (1,t,1+t),             t = (√5−3)/2.

In particular the first obstruction even with integer weights has
total weight sixteen. This is different from asking for the
smallest **support** of a weighting that beats one third.

## 1. The exceptional geometry

In Y call the three coordinate axes, six face diagonals and four
body diagonals axes, faces and bodies. Each face rules out two
bodies. Two independent faces come from different coordinate
planes and together rule out three bodies. There is at most one
choice per plane among its two faces, and taking an axis loses
one plane. Thus with one face there are at most four choices,
and with two or more faces at most three axes and faces combined
and at most one body. The only independent fives in Y consist
of all four bodies and an axis.

The three new rays are mutually perpendicular by t²+3t+1 = 0.
Each is perpendicular to just one ray of Y, respectively one
of the three bodies

    (1,1,−1),          (−1,1,1),          (1,−1,1).

Indeed a dot product with the first new ray can vanish only if
its constant and linear terms in t both vanish. A sixth choice
is impossible. The system still has a KS colouring. Select an
axis, a face in each of the two planes containing it, and any
of the three new rays. There are exactly five geometric bases,
four in Y and the new one.

**Uniqueness for these contacts.** The thirteen original rays
are forced up to isometry even if one of the pairs of faces in
a coordinate plane is missing, by [073 §3](073-seventeen-to-need-four.md).
The three new rays have no zero components. A zero together
with their respective body contact would give a face already
in Y. Therefore they have representatives

    (1,t,1+t),      (1+s,1,s),      (r,1+r,1).

Consecutive perpendicularities give s = f(t), r = f(s),
t = f(r) with f(t) = −(1+t)/(2+t). The denominator cannot
vanish in the equation (2+t)s = −1−t. The matrix M of f has
rows (−1,−1) and (1,2), satisfying M² = M+I. Thus M³ = 2M+I has
exactly the same invariant lines as M. It follows that
t = s = r and t²+3t+1 = 0. Interchanging the first two
coordinates interchanges the two roots, whose product is one.

## 2. A small exhaustive check on the support

Take a failure of least total weight. We need W = 3k+1 with
maximum independent weight at most k, since deleting one copy
at any other residue preserves failure. The simple graph on the
support is connected by additivity. Its minimum degree is at
least three. Otherwise lower the weight by one on a vertex v
of degree at most two and on each neighbour. There is an
independent set of remaining weight at least k by minimality.
If any lowered vertex is used, restore its weight. If none
is used, add v. Both give weight at least k+1. The small
case W = 1 is immediate.

Write w for the multiplicities. At every vertex v,

    Σ_{u perpendicular to v} w(u) ≥ 2w(v)+1.

Otherwise take v together with an independent selection on
the non-neighbours, whose total available weight is at least
3(k−w(v))+1. If w(v)>k, v alone suffices. This proves the
inequality.

There is no four-cycle, since two rays have a unique common
perpendicular. Hence the at least six non-returning length-two
walks from any vertex have different endpoints, so the support
has at least seven vertices. Generate connected square-free graphs
of minimum degree three. Six independent vertices already suffice
at every W under consideration. For the other graphs distribute
the extra copies in all ways, testing the displayed inequality
and the exact maximum independent weight. Keep a graph if any
weighting passes. Then apply the necessary
[determinant signs](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md)
and [squared-cosine intervals](../squared_intervals.hpp) at depth 12.
The intervals may leave extra candidates.

| Support | Graphs | No six | Weight test | Signs | Intervals |
|---:|---:|---:|---:|---:|---:|
| 7–9 | 0 | 0 | 0 | 0 | 0 |
| 10 | 5 | 5 | 0 | 0 | 0 |
| 11 | 9 | 9 | 0 | 0 | 0 |
| 12 | 57 | 57 | 0 | 0 | 0 |
| 13 | 503 | 483 | 1 | 0 | 0 |
| 14 | 6,059 | 3,680 | 5 | 1 | 0 |
| 15 | 91,433 | 5,888 | 57 | 2 | 0 |
| 16 | 1,655,659 | 518 | 518 | 51 | 2 |

From this directory use nauty geng and [sixteen.cpp](sixteen.cpp).

    c++ -std=c++20 -O3 -I.. sixteen.cpp -o "$HOME/tmp/sixteen"
    for n in 7 8 9 10 11 12 13 14 15 16
    do
        geng -cqfd3 "$n"
    done | "$HOME/tmp/sixteen"

The two outputs below are in graph6, with a row of zero-based
labels under each. All weights are one.

    O?AA@AOEBCH_aWhCAw@`G
    12 0 8  7 4  5 13  15 3  14 11 2 9  6 1 10

    O?AAD?oEEG@WChYGCqAa_
    3 8 12  15 9  2 13  6 11  7 14 1 4  0 5 10

Read the labels as the three unit axes in order, then faces

    (0,1,1), (0,1,−1), (1,0,1), (1,0,−1), (1,1,0), (1,−1,0),

then the three displayed bodies of §1 followed by (1,1,1), then
the three new rays in order. The first graph omits only the pair
of the first two faces. The second has all the contacts of §1.
Thus both force the same unique geometry. The first cannot
be the full graph of a real placement.

## 3. Application to repair at seven or fewer bases

Take **all geometric bases** in any real system. Fix a partial
independent selection S missing t bases. Mark every slot in these
bases perpendicular to at least one choice. Count the occurrences
of a ray separately, even at intersecting bases, and count a slot
only once regardless of how many choices block it.

**If S cannot be extended to hit all but at most one basis, at
least six slots are marked whenever t ≤ 7.**

Indeed t ≥ 2. With at most five marks there are at least
3t−5 = 3(t−2)+1 unmarked slots. Apply the theorem to any
3t−5 of them. A selection of weight t−1 hits at least t−1
different vacancies, since different members of a basis cannot
both be selected. It can be added to S. In the exceptional case
t = 7 and all sixteen selected slots for the test are distinct
rays. If any unmarked ray occurs twice we can include both
copies to avoid the exception. Otherwise the four intersecting
bases of Y are impossible. They must be unhit since their
members are available, so some unmarked axes occur twice.

The accounting of [090](../matching-cuts/090-three-independent-neighbours.md)
becomes particularly simple. With k(x) counting bases missing x
that have a neighbour of x, d(y) counting neighbours of y in S
and r(y) the total number of bases containing y,

    Σ_{x∈S} k(x) = number of marked slots + Σ_{y : d(y)>0} r(y)(d(y)−1).

Indeed a basis containing y contributes d(y) counts at y if
unhit, and d(y)−1 if hit. A basis missing x cannot contain
two neighbours of x. In particular for a matching of ordinary
rays as in 090 §2 with b other edges inside its endpoints,
the lower bound on Σ k(x) rises to **6+2b** under the
nonextension hypothesis. This bound needs the failure of every
extension missing one basis. Uncolourability alone forbids only
a full extension.
