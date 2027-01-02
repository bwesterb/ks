# Two disjoint selections that both generate through fifteen bases

Consider an uncolourable family X of at most thirty distinct
real rays in dimension three with all perpendicularities and
all T geometric bases imposed. Call a basis exceptional if its
three rays each belong only to it and have degree three.

**Theorem, using finite rational bounds.** There are disjoint
independent selections, each missing just one basis, with
**none of these misses exceptional**. We can obtain

* **three** such selections at T ≤ 13,
* **two** at T ≤ 16.

In particular when X is ray-critical, the three selections
through T = 13 and the two through **T = 15** each generate X
by common normals, by [107zzf](107zzf-generation-at-fifteen.md).
Each separately generates the full squared-cosine field by
[107r](107r-the-field-of-any-generating-choice.md).

The new ingredient over [107zj](107zj-weighted-erasures.md)
is the following probability bound. For three arbitrary rays
perpendicular respectively to the axes of a frame, assign each
its largest absolute coordinate index in a uniform random
frame. The probability of **three equal indices is below 4/25**.
The axes of the two frames have no prescribed relation.

## 1. Postpone the exceptional bases

Write e for their number. Each axis of an exceptional basis has
one external neighbour, its contact. By
[107zze §2](107zze-many-misses.md) different exceptional bases
have no edges between them and have disjoint contact sets.
Thus the e groups of three axes and three contacts are disjoint
and e ≤ 5. This uses the order bound of
[093](../forced-one/093-two-wings-at-twenty-four.md).

Remove these e bases with their axes. On the n ≤ 30−3e rays
covered by the remaining bases use the weighted partial
three-labelling of 107zj, with weights equal to the numbers of
remaining occurrences. A labelled ray always retains its initial
largest-coordinate index. Let L be the sum of weights of holes,
which counts missing labels in these bases. Leave any uncovered
rays unlabelled.

For each exceptional basis forbid at each axis the label of its
contact if labelled. All three labels can be placed distinctly
on the axes unless the contacts have one common label. Indeed
each axis allows at least two labels, so the union of the three
lists being full suffices. In the exceptional event place the
other two labels and leave one hole. Let Z count such events.

The cost L+2Z charges every missing label once off the exceptional
bases and twice on them. Each of the three label classes misses
at least one basis by uncolourability. A class that fails the
conclusion therefore costs at least two. Cost below four suffices
for three good classes and cost below five for two.

Use 107zj §§1–2 on W = 3(T−e) with

    m ≤ M(n)+D(W−n,n),          u ≥ max(0,2n−W).

Here M bounds the number of perpendicular pairs, D sums those
bounds on weight layers and u counts weight-one rays. The
probability bound below charges at most 8e/25 for the expected
2Z. The maxima of this combined upper bound over 0 ≤ e ≤ 5,
1 ≤ n ≤ min(W,30−3e) are

| T | Upper bound on mean cost |
|---:|---:|
| 12 | 3.625238221780 |
| 13 | 3.933506268300 |
| 14 | 4.263978647528 |
| 15 | 4.580848860402 |
| 16 | 4.922719073276 |

There are at least twelve bases by
[056x](../base-types/056x-twelve-through-thirty.md).
This proves the assertion once we bound the common-label event.

## 2. A restriction on the three angles

Use degrees. Let the acute projective angles between the contacts
be a ≥ b ≥ c. Then

    a+b+c ≥ 180.

Indeed in the frame of the exceptional basis each contact has
one specified zero coordinate. Every pair of contacts has just
one coordinate left in common. Choose signs of the individual
entries so the three new dot products are all nonpositive,
leaving their absolute values unchanged. The new spherical
distances are 180−a, 180−b and 180−c. Their sum is at most 360
by the triangle inequality applied with one point replaced by
its antipode.

For two oriented unit vectors at distance d let F(d) be the
probability of a common largest index with the same sign.
This is nonincreasing and convex on [0,180]. On a random great
circle the positive cell of each largest index cuts a single
arc, possibly empty, by convexity of the corresponding cone.
Its length l is less than 180. For uniform start the contribution
of this arc and its antipode is (l−d)₊/180. Average and sum
over indices. Consequently F(d)+F(180−d) is nonincreasing for
d between zero and ninety.

* If a ≥ 76 use the pair bound F(76)+F(104).
* Otherwise a common index with opposite signs for even one
  pair of acutely oriented representatives costs at most
  3F(104) by the union bound. In all remaining events orient
  the vectors to make the winning coordinate positive. All
  three mutual distances are then acute, namely a,b,c. Bound
  this probability by the three-vector calculation in §3.

These bounds also allow right angles or repeated contact
directions in the probability statement.

## 3. A finite bound by circular arcs

Fix a prospective positive coordinate axis u. For the pair
or triple of oriented vectors choose the one having least
projection z on u. If all win with this positive coordinate,
then

    z ≥ h(φ) = cos φ / √(1+cos² φ),

where φ is the distance of its projection in the other two
coordinates to the nearer coordinate line. Conditional on u
this angle is uniform on [0,45], since the choice of vector
depends only on u. Thus we can upper bound the probability by
requiring **all** projections to exceed h(φ), using a single
independent uniform φ. Null boundaries do not matter. Count
all six possible signed coordinate axes.

Split φ into five-degree bins, using h(q) at the right endpoint q.
Use polar angle t about the first vector. Only t ≤ arccos h(q)
is needed, always below 55. For a second vector at distance d
from the first, the permitted azimuths are an arc of half-width
w determined by

    cos t cos d + sin t sin d cos w ≥ h(q).

For fixed t the permitted arc decreases as d increases. Indeed
the derivative in d of the lower bound on cos w has the sign
of cos t−h(q) cos d. For a pair take d = 76 or 104.

For a triple use the vertex incident to the two largest angles.
Take i = floor a and j = floor b. Then 60 ≤ i ≤ 75 and
floor((179−i)/2) ≤ j ≤ i. Use the two arc bounds from i,j.
The separation γ of their centres satisfies

    cos γ = (cos c−cos a cos b)/(sin a sin b)
          ≤ 1−2 cot a cot b
          ≤ 1−2 cot(i+1) cot(j+1).

The first inequality uses c ≥ 180−a−b. For upper half-widths
w,v at most ninety and a lower bound g on γ, the common length
is at most min(2w, max(0,w+v−g)). If v is larger, use 2w alone.

Take one-degree bins [t,t+1] in polar angle, stopping after the
bin containing arccos h(q). Upper bound each arc half-width by
testing whole degrees from zero to ninety. For each test angle
use sin(t+1) and either cos t or cos(t+1) according to the sign
of cos d. Use 180 when cos d ≥ h(q). If L is the resulting
bound on azimuth length in degrees, the contribution after
counting both signs and all indices and averaging over q is

    L (cos t − cos(t+1)) / (120 · 9).

The [verifier](contact_probability.py) uses rational sine and
cosine enclosures, Machin's identity and alternating series.
With denominator 1,080,000,000,000,000 the respective upper
numerators for F(76), F(104) and the acute triple event are

    168603985591590,    3843576212680,    156721912611805.

Both combinations in §2 are strictly below 4/25. Run
`python3 -B contact_probability.py` for this check and the
table in §1.
