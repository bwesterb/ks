# Four independent parity bits across every balanced cut through order 31

**Theorem, computer-assisted.** Let G be a ray-critical KS set
of at most 31 distinct real rays in dimension three, with every
geometric basis and perpendicular pair required. Suppose
G = A ∪ B, each side has at most eighteen rays including
the common rays R, and there is no perpendicular pair between
the two exclusive parts. On R at least four bits can be
specified independently in the linear system of basis parities.

Consequently any cut of the frame sites of
[082b](../tensor-geometry/082b-the-code-of-unselected-rays.md)
with at most eighteen rays on each side has code matrix rank
at least **sixteen** over every field. This extends
[082d](../tensor-geometry/082d-four-bits-across-a-cut.md) to
arbitrary numbers of bases, including rays in three or more
bases. Its Gaussian average bound applies with the same change.
Here we count separator rays. The seven-edge bound of
[084d](../spherical-mixtures/084d-seven-across-every-balanced-cut.md)
counts crossing perpendicular pairs for disjoint parts of at
most sixteen rays each.

## 1. Parity relations on common rays

Use all geometric constraints within each side. The two sides
are proper since sets of size at most eighteen are colourable.
Their sets of boundary strings on R must be disjoint or the
colourings would glue. Every unmarked ray, meaning one outside R,
lies in a basis on its own side and has degree at least three
there by criticality. By
[054d](../small-cuts/054d-balanced-three-ray-cuts.md) we have
r = |R| ≥ 4.

A relation is a set of rays whose indicator is a binary sum of
basis incidence rows. Write K, K_A, K_B for the spaces of
relations supported in R, using G, A, B respectively. Then

    K = K_A + K_B.

Indeed assign each contributing basis to one side containing it.
Every unmarked ray cancels within that side. The two resulting
relations add up to the original one.

Suppose fewer than four bits are independent. In the dual of the
binary incidence kernel the labels on R span dimension at most
three. By [057zzbh](057zzbh-two-columns-through-thirty-one.md)
all labels are nonzero and distinct. Thus the dimension is three,
R is a subset of the seven nonzero points in binary three-space
and dim K = r−3. We use the following Fano plane facts.

* A nonempty relation is a line (three points summing to zero),
  a complement of a line (four points) or all seven. Indeed all
  seven sum to zero and one or two points cannot sum to zero.
* Distinct lines meet once, distinct quartets meet twice,
  and a line meets a quartet twice unless they are complementary.
* On five or six points there is a line. Each point belongs to
  three of the seven lines and two points belong to one common
  line. Thus omitting two points still leaves two full lines.

Call a relation **local** if in K_A or K_B. A geometric triple is
an actual basis. Being contained in R, it then lies on both sides.
A geometric quartet consists of the four other rays in two
bases with common ray u, all in one side. It consists of two
perpendicular pairs in the plane normal to u.

## 2. Local relations of size three and four

By [057zzaz](057zzaz-the-prism.md), a side containing any
nongeometric relation of size three or four must contain the
seventeen-ray subdivided prism of that note. Indeed a shortest
exception of either size satisfies §1 there. A triple requires
the rigid eighteen-ray extension, and a quartet uses (3t+4)/2
rays with t even, so at most seventeen rays here.

On the prism the only possible additional perpendicularity
is 0–3. Thus if the side has an eighteenth ray covered by a
basis, it must be H = 17 completing that pair. Call this the
**rigid side**. An uncovered eighteenth ray can take bit zero,
contributes to no relation and must be marked.

The [small checks](cut_checks.py) use the numbering and exact
polynomial arithmetic of 057zzaz. They give the following
details, also allowing the exceptional 0–3 edge.

* Without H the sole nongeometric relation of size three or four
  is Q = {0,1,2,3}. No two members occur in a basis together or
  share a mate in the bases. In particular no geometric quartet
  **of this side** can meet Q twice.
* On the rigid side the unique nongeometric triple is
  P = {1,2,H}. Each nongeometric quartet is P plus a geometric
  triple through one of these rays, with addition by symmetric
  difference. All three rays in P have degree two, so all are
  marked. Their respective bases are pairwise disjoint.
* Put q = 2/ρ³ where ρ³ = ρ+1 and ρ > 1. Within the rigid side P
  is the only triple with all three absolute unit dot products
  equal to q. No other ray of that side is coplanar with any pair
  from P. The check tests the squared overlaps and determinants
  modulo the irreducible cubic of 057zzaz §3.

We also use [057zzbg](057zzbg-odd-cover.md). On either side
each subset admits some colouring selecting a number of its
members congruent to its size modulo two.

## 3. Five to seven marks without a rigid side

First suppose there is no geometric triple in R. Then every
short local relation is a quartet. At five or six marks these
cannot generate the odd relation from §1. At seven marks one
side must contain the all-seven relation. It can contain no
quartet since their sum would be a local triple. The other
side would need three independent quartets. A nongeometric
quartet precludes any other quartet on the same side by §2.
Geometric quartets together have dimension at most two.
Indeed any two share two rays, so all are coplanar. In their
plane there are at most three disjoint perpendicular pairs
among the marks, and quartets use two pairs at a time.

Now let T be a geometric triple. A local nongeometric quartet Q
must be disjoint from T by §2, so r = 7 and Q is its complement.
No second geometric triple is then possible since it would meet
Q twice. Nor can there be a different local quartet. If geometric,
it would meet T in two rays. These form one of its perpendicular
pairs, so the third ray of T is the plane normal. Adding T to the
quartet gives a second geometric triple. If nongeometric, the
quartet must again be the complement of T. Thus K has dimension
at most two, a contradiction at r = 7.

It remains that all short local relations are geometric. Every
quartet meeting T twice is a sum of two geometric triples by the
same plane argument. If there are at least two geometric triples,
a quartet disjoint from one meets the other twice.
Geometric triples are concurrent when there are two or more.
Indeed three with distinct pairwise intersections would have
their three intersection rays pairwise perpendicular and thus
would coincide by unique completion. So at most three geometric
triples exist on seven rays. If there are three, their sum gives
all seven. If fewer, adjoining the all-seven relation still leaves
dimension at most three. With just one geometric triple a disjoint
quartet would already be its complement, again leaving dimension
at most two.

Thus seven marks are impossible. At five or six marks all local
relations are generated by geometric triples, of which at most
two can occur. Six marks require dimension three. At five marks
we need two triples, and these meet at one ray. Select that ray on
each side by [051e](../connectivity/051e-integer-forced-zero.md).
The other four bits are zero, contradicting disjointness.

## 4. Five to seven marks with a rigid side

Take A rigid. The marked triple P is a local relation. Any
nongeometric local triple, even one coming from B, must equal P
by the overlap calculation of §2. Any geometric triple in R
meets P once and is one of its three terminal bases. Since
these are disjoint, at most one such triple T can be present.
Any geometric quartet in R must be the complement of P at r = 7.
Otherwise it would contain two rays from P and a third coplanar
ray in A, excluded in §2.

Nongeometric quartets from a rigid side are generated by P and
T, since if P and P plus a terminal basis are both supported
in R then the basis lies in R too. Hence the local relations
together are generated by P, any T, possibly all seven marks,
and possibly the exceptional quartet Q from a nonrigid prism
on B. Such a Q must be disjoint from T if T occurs, so in
that case r = 7 and Q is already generated by T and all seven.
These generators give dimension at most three at r = 7 and
at most two at r = 6, both insufficient.

With five marks we need T or Q. For T the marks are P ∪ T.
The twelve colourings of A realise every string with odd sum
on P and exactly one on T, checked in [cut_checks.py](cut_checks.py).
On B some colouring has odd sum on P by 057zzbg, so it glues.

For Q the marks on B are the four prism terminals and one
other ray. Use all fifteen generic prism colourings or the
twelve special colourings in the presence of the 0–3 edge.
If the fifth mark is outside the prism, give it zero. The
check tries each fifth mark, each choice of two marks outside
P on A and every identification respecting the known edges
on the prism marks. There is a common string except possibly
in the special prism with P contained in Q. This placement
is impossible. Any three of these four terminals either
include the perpendicular pair 0,3 or include 1,2 and one
of 0,3. The latter ray is perpendicular to H, even when H
is not itself present. The absolute overlap with ray 1 is
therefore at most √(1−q²) < q, using ρ < 4/3 and q > 6/7.

## 5. Four marks

Now K has dimension one, generated by one local relation.

* For a geometric triple give the fourth mark zero. On each
  side at least two of the three basis choices are possible.
  Otherwise give zero both to the fourth mark and to the
  only possible choice, using
  [051c](../connectivity/051c-sharp-two-zeros.md). The two
  sets of choices therefore meet.
* A geometric quartet can be given four zeros on each side.
  Adjoin the plane normal where necessary and select it by
  051e on at most nineteen rays.
* For a nongeometric quartet there is no rigid side, since
  that would already provide the independent triple P. The
  prism side has only the seventeen prism rays since Q uses
  all marks. Its terminal strings include every even string
  respecting any 0–3 edge. This follows by the colouring check
  of 057zzaz. On the other side some colouring has even total
  on the marks by 057zzbg and respects the same edge if present.

Suppose the unique relation is a nongeometric triple. Let A be
the rigid side, R = P ∪ {x}. Then B has at most seventeen rays.
List the strings on R with odd sum on P respecting shared edges.
The twelve colourings of A realise every one except in these
six cases, checked directly in [cut_checks.py](cut_checks.py).

| x | 5 | 8 | 9 | 14 | 15 | 16 |
|---:|---:|---:|---:|---:|---:|---:|
| j | 2 | H | 1 | H | 1 | 2 |

In each case all four marks are pairwise nonperpendicular.
Write P = {j,k,l}. The unique missing string selects j,x
only. By 057zzbg there must be a colouring of B with odd
sum on P. Thus only these six cases require further work.
In **every** colouring on B we now have

    j+k+l odd   implies   j=x=1, k=l=0.                         (1)

Both x and j are covered by bases on B. Otherwise x could
always be switched off, contradicting (1) and 057zzbg, or
j could be deleted and restored at zero. The latter gives
k=l in every colouring on at most sixteen rays. Both values
are attainable by 051c and 051e, impossible by
[054e](../small-cuts/054e-equality-on-seventeen.md).
Only k,l can therefore be uncovered.

## 6. Checking (1)

Use the [covered graph generator](../connectivity/low_degree_mates.cpp)
of 054d through order seventeen. The
[marking check](cut_opposite.cpp) applies (1) to all colourings
of each covered graph, extending any uncovered marks by zero.
Require all marks independent in the graph.

* If k,l are covered, choosing exactly one requires j, choosing
  both forbids j, and choosing neither makes j imply x. All
  degree-two vertices must be marked.
* With only k covered of these two, k implies j, and j without
  k implies x.
* With both uncovered, j implies x.

Apply the path signs of 054d and [restore](cut_glue.py) any
uncovered marks. Their neighbours are unmarked and at pairwise
graph distance at least three, by absence of a basis through
the mark and the four-cycle rule. Every unmarked degree-two
vertex must gain a neighbour. For l alone uncovered, its
neighbours must hit every colouring with j=k, since otherwise
one could select l in violation of (1). When both k,l are
uncovered, each neighbourhood must hit all colourings with j
zero, and their union must hit all with j one. Otherwise one
could select one of them in the first case or both in the
second. Try all such neighbourhoods, allowing at most one
common neighbour for k,l.

For each surviving side use all six choices of (x,j) in A
and both orders of k,l. Reject four-cycles. Only the following
cases reach restoration or assembly, with zeros elsewhere.
Here m counts the covered rays on B, u the uncovered marks.

| m | u | After path signs | Restored sides | Assembled unions |
|---:|---:|---:|---:|---:|
| 11 | 2 | 3 | 0 | 0 |
| 12 | 2 | 12 | 0 | 0 |
| 13 | 2 | 106 | 0 | 0 |
| 14 | 2 | 883 | 0 | 0 |
| 15 | 2 | 8,324 | 1 | 12 |
| 14 | 1 | 14 | 0 | 0 |
| 15 | 1 | 189 | 0 | 0 |
| 16 | 1 | 2,960 | 7 | 36 |
| 16 | 0 | 3 | 3 | 12 |
| 17 | 0 | 48 | 48 | 276 |

The [union checks](../small-cuts/three_separation.cpp) of
054d exclude 312 unions by path signs and the remaining 24
by squared-cosine intervals at depth eleven. This completes
the proof.

Run in this directory with assertions enabled.

```sh
set -eo pipefail
python3 -B cut_checks.py
g++ -DKS_ENUM18 -std=c++20 -O3 ../connectivity/low_degree_mates.cpp -o /tmp/cogen
g++ -std=c++20 -O3 cut_opposite.cpp -o /tmp/opposite
g++ -std=c++20 -O3 ../small-cuts/three_separation.cpp -o /tmp/unioncheck
/tmp/cogen --list 17 | /tmp/opposite | python3 -B cut_glue.py | \
  /tmp/unioncheck --glued | sort | uniq -c
```
