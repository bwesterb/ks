# A threefold ray must share a base with a twofold ray

**Theorem.** Consider 29 distinct real rays in dimension three,
covered by exactly eleven orthogonal triples. Include **all** triples
and impose the pair prohibition on **all** perpendicular rays. If the
system is uncolourable and a ray v lies in three bases, at least one
of its base mates lies in two bases.

This rules out two more incidence patterns. By
[019](../four-bases/019-no-four.md), [023](../incidences/023-two-stars-impossible.md)
and [023b](../incidences/023b-joined-stars-impossible.md), v would be
the only ray of multiplicity three or higher. Since 33−29=4, there
are exactly two other shared rays x and y, each in two bases.
Here we exclude both cases in which v has six private mates, called
its leaves. Four shapes with a shared mate at v remain open by this
argument. The full-list hypothesis is used below in counting
neighbours. In particular this argument does not automatically apply
to eleven chosen triples of a larger list.

The proof combines two bounds. The first pairs up edge ends as in
[021](../transversals/021-matching-extra-ends.md) and asks for
**distinct partners for the neighbours of a single centre**. The second
measures the loss of private winners whenever v wins another base.
The arithmetic is finite, with ten integer price vectors and a
two-dimensional angular calculation. Run `python3 -B check.py` in
this folder. It uses standard Python with assertions enabled.

## The local counts

Call v,x,y centres. Write r(p) for the number of bases through p.
An edge is extra if it lies in no base. Put

    k(p) = Σ_base mates q (r(q)−1) + Σ_extra neighbours q r(q).

Exactly r(p)+k(p) bases meet the neighbours of p. Indeed a base
missing p cannot contain two neighbours, since their common normal
would be p. By [rules 1 and 1′](../../notebook/22-colouring-rules.md),
k ≤ 4 at each centre and k ≤ 5 at each private ray.

For an extra edge pq we have

    k(p) + k(q) ≤ 7.                                           (1)

The touched bases at p and q have just the bases through p or q
in common. A further common base would give either a common neighbour,
making a triple, or a square. Both are impossible. Apply rule 2,
which leaves at least four bases outside the union.

Let d(p) count **private** extra neighbours of a private ray p.
We call the edges counted this way PP edges. For t = 4,5, (1) gives

    Σ d(p) [k(p) ≥ t] ≤ Σ d(p) [k(p) ≤ 7−t].                 (2)

Here and below sums over p run over private rays. For a fixed centre
c let N be its private neighbours, including its private mates.
Then we also have

    Σ_{p∈N} d(p) [k(p) ≥ t]
      ≤ #{q outside N with d(q)>0, k(q) ≤ 7−t and
             the base of q untouched by c}.                   (3)

Indeed the other endpoint q cannot be perpendicular to c, since that
would give a triple on a PP edge. Nor can q have a base mate perpendicular
to c. That would give a square through p and c, with the mate distinct
from p since pq is extra. Most importantly, q can serve at most once.
Two distinct neighbours of c have c as their unique common normal.
We will use upper bounds for the right side of (3) by groups.

## Accounting for the winners

Use the winner procedure of [011](../twelve-bases/011-bowtie-bound.md)
and 019. Select every centre winning some base, then the private
winners of uncovered bases, using absolute projection on a uniform
direction. If the system is uncolourable, some selected ray is beaten
by a selected neighbour. For a private winner this must be an extra
neighbour. For a centre it may also be a shared base mate. Thus the
probabilities of these events, one per weaker endpoint, must sum to
at least one. We allow all such beaters, even unselected ones.

For private extra degree m use the upper bound

    J(m) = A min(2,m) + B max(0,m−2),
    A = 0.0155524,      B = 0.002624.

For k bases through a centre and n possible beaters use

    F(k,n) = ((2k+n)G(2k/(2k+n)) − 2k G(1))/2,
    G(u) = (4/π) asin(sin(πu/4)/√2).

Improve F(k,1) to F(k,2)/2 by 023b, and F(2,3) to 0.05556
by 011. The latter proof bounds the intersection with any three
beating arcs, allowing a shared mate as one of them. If a centre has
one shared mate, also take the minimum with F(k,n−1)+A using the
improved values. Here k=2, so the mate can only beat the centre when
it wins the other base. The probability for this single beater is ≤ A.

One extra estimate, proved below, is used only when v has exactly
two extra neighbours. We can **subtract 0.006** from the total if
we add 0.0017 max(0,2−m) at each of its six leaves.

## Finite bookkeeping

Write h for the set of centres in a base. A group consists of all
bases with the same h, with N_h bases and (3−|h|)N_h private rays.
A dot denotes the empty set.

| configuration | v | x | y | xy | . |
|---|---:|---:|---:|---:|---:|
| x,y apart | 3 | 2 | 2 | 0 | 4 |
| x,y joined in one base | 3 | 1 | 1 | 1 | 5 |

[contacts.py](contacts.py) first tries each subset of the possible
extra edges among centres. They cannot form a triangle with any
centre edges already present, since v shares no base with x or y.
For each private ray record h and the set U of its extra centre
neighbours. This suffices up to taking a multiset in each group.
The following restrictions are used.

* No c in U can be adjacent to another centre in h or U, since a
  triple would result. Two centres have at most one common neighbour,
  counting both private and shared neighbours.
* Let E(h,c) count private rays in h with c in U. Then E(h,c) ≤ N_h.
  For adjacent c,e one has E(h,c)+E(h,e) ≤ N_h, since two such
  contacts in one base would give a square or a triple.
* The centre values of k and their extra degrees are now fixed.
  Check their k bounds and (1) on extra centre edges. A private ray
  of type (h,U) has
  k = d + Σ_{c∈h}(r(c)−1) + Σ_{c∈U} r(c).
  Try all integers d ≥ 0 giving k ≤ 5 and satisfying (1) against U.

Here are bounds for PP edge ends from group h to group j. Add them
over j to get a bound D_h for the sum of d in h. Within one group
the bound is zero except for the loose group, where it is N_h(N_h−1).
For two distinct groups it is zero if h and j intersect or contain
adjacent centres across the two groups. Indeed two disjoint bases
have at most one cross edge, and bases meeting in one ray have no
other cross edge.

Otherwise put n=N_h, l=N_j, a=Σ_{c∈j} E(h,c), b=Σ_{c∈h} E(j,c).
We have at most nl−al−bn available pairs of bases. Each of the a
contacts occupies all l pairs from its base, and likewise each of
the b occupies n. They must occupy disjoint slots. If h is a
singleton, also bound the number by (3−|j|)(l−b). Each outside ray
is perpendicular to at most one leaf, and a base touching the
centre sends nothing to the leaves. Use the symmetric bound as well.

When both groups are singletons take also twice the smaller of n−a
and l−b, **minus one if they are equal and positive**. The remaining
leaf pairs are complete orthogonal pairs. A perfect matching between
two equal positive sets would give the dilation contradiction of
[020](../threefold/020-two-stars.md). In the case of one pair on
each side the only possible invariant lines are the two axes, forcing
a common leaf along the intersection of the planes. The leaves here
are private and distinct.

Two preliminary upper bounds save time. First sum private costs
pooling the degrees in each group, using the bound D_h + Σ_c E(h,c)
for total extra degree. The two slopes A then B give this pooled bound
by concavity. Second, use the largest allowed degree in each type.
Skip the pattern if either total including the centres is below one.

## The ten price vectors

The remaining constraints have the form Σ w(p) ≤ b. The names used
in [check.py](check.py) are as follows.

* `gh` bounds the d sum in h by D_h. For instance `gxy` covers the
  private ray of the base shared by x,y.
* `kt` is (2) with the right side brought to the left.
* `ct` is (3), dropping the untouched-base requirement in groups
  with some untouched bases. Exclude groups with none. Bring the
  resulting count to the left. An optional list of groups, as in
  `v4x,y,.`, replaces the count in those groups by a fixed upper
  bound on the right, the number of private rays in untouched bases.
  In group h this is zero if c is in h or adjacent to any centre
  there. Otherwise it is (3−|h|)(N_h−E(h,c)).

Give the rows nonnegative integer prices λ, in units of 10⁻⁸.
For each private type maximise its charge minus Σ λw over the local
choices of d. Multiply by its multiplicity, sum, then add Σ λb and
the centre charges. This is an upper bound since the total price
subtracted was at most Σ λb. The prices came from linear programming.
The check uses only integers once the angular constants are enclosed.

| case | patterns after preliminary checks | price vectors | using the extra estimate | largest upper bound |
|---|---:|---:|---:|---:|
| apart | 468 | 3 | 0 | 0.99987265 |
| joined | 204 | 7 | 11 | 0.99991790 |

Every charge is below the required one. It remains to justify the
extra estimate for the joined case.

## The centre and its six leaves

Assume v has exactly two extra neighbours. First measure angles in
units of 90°. The three bases at v give three points on a circle of
circumference one, with successive gaps a,b,c. Put c largest.
At height parameter u as in 011, winning azimuths have period one,
with three intervals of length l=1−u per period. Their union has
length Σ min(l,a), summing over the three gaps. One beater has
length u. Its complement of length l in a period can meet at most
one gap of the winning region in positive length, since two gaps
are separated by at least l of winning region. The complement thus
covers at least l−min(l,(c−l)₊) of the winning region.

Subtracting this and simplifying gives an intersection bound

    min(l,a) + min(l,b) + 2 min(l,c/2) − l.

For the two beaters add the bounds. Integrating against −G″(u)/2
as in 011 gives a centre charge at most

    C(a,b,c) = G(1−a) + G(1−b) + 2G(1−c/2) − 3G(1).

Now use radians. At a private leaf each of the two quarters between
its mates, with k blockers in it, has charge at most

    (k+1) f(π/(2(k+1))) − f(π/2),      f(t) = G(2t/π)/2.

This is the equally spaced upper bound of 011. Allocate A+(k−1)B
per quarter when k ≥ 1 and 0.0017 when k=0. If exactly one quarter
is empty and the other has k≥2, this allocation is below J(k),
since A−B > 0.0017. With the other quarter containing one blocker
the total is J(1)+0.0017. With both empty it is J(0)+0.0034.
Thus the allocation fits the stated extra allowance in all cases.
An empty quarter saves at least 0.0017, as does a quarter with
k≥3 by concavity of the increments and the check at k=3.

For k=1,2 let θ be the first blocker angle measured from v.
By concavity the spacing loss is at least

    D(k,θ) = (k+1) f(π/(2(k+1))) − f(θ) − k f((π/2−θ)/k).

There is additional loss because a private winner is never selected
if v wins a different base. This uses the suppression idea of
[017](../flat-eleven/017-bowtie-wings.md) on **both** sides of the leaf.

Use the leaf, v and the other mate as coordinate axes. The blocker
is (0,cos θ,σ sin θ) with σ a sign. Try directions (1,ε y,εσ t)
with 0<y,t<1 and ε either sign. Pick the next base about v on the
side with its two private strengths

    |cos s − t sin s|,     sin s + t cos s.

Here s is one of the two adjacent gaps at the leaf's base, in radians.
Changing ε gives the gap on the opposite side. These sign regions
are disjoint and the opposite quarter uses the other two regions.

The blocker beats the leaf while v wins the other base whenever

    y > max((1−t sin θ)/cos θ, sin s + t cos s, |cos s−t sin s|).

For the first two bounds, at height y=1−z the available t interval is

    L + z cot θ  <  t  <  H − z sec s,
    L = tan(θ/2),    H = tan(π/4−s/2).

Throughout this interval 0 ≤ cos s−t sin s ≤ cos s−L sin s.
It suffices to take z below 1−cos s+L sin s. Put

    w = H−L,     a₀ = cot θ + sec s,
    d = min(w/a₀, 1−cos s + L sin s).

For w>0 the resulting loss is at least

    R(s,θ) = d(w−a₀d/2) / (2π(2+H²)^(3/2)),

by integrating the width w−a₀z and using the lower bound for
projective area density on y≤1,t≤H. Use zero for w≤0.

## Directed check of the angular minimum

[wings.py](wings.py) uses half-degree cells for s and θ. The spacing
loss D is minimised at the point nearest π/(2(k+1)). For R evaluate w and a₀
at the upper endpoints of the angle cells, giving
a lower bound on w and an upper bound on a₀. Use the lower endpoints
for 1−cos s+L sin s and for s in the denominator. This integrates
a smaller positive region against a lower density. Cells incident
to θ=0, s=0 or s=π/2 can simply use zero for R.

For each pair of adjacent gaps s,t, take the least lower bound

    W(s,t) = min(0.0017, min_{k=1,2 and θ} D(k,θ)+R(s,θ)+R(t,θ)).

Each adjacent pair occurs in four quarters, two on each leaf of the
base. The three gaps sum to 90°. Bound C by its tangent at the lower
corner of the box. In half-degree units the remaining total increment
in the three gaps is an integer from zero to three. Each coordinate
can grow by at most one, so assigning the increment to the least
costly slopes bounds the tangent from above.

Across 10,980 boxes the saving against the rounded-up F(3,2) is at
least 0.00619074, including the twelve quarter losses. This proves
the 0.006 used in the arithmetic. No lower bound on smaller KS sets
or enumeration of their graphs enters the proof.
