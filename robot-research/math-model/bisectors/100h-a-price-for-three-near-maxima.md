# Three near-maximal islands cost twelve rays per scale

In [100g](100g-two-largest-islands.md) exact equality in
three sectors was impossible at any order. Here is a quantitative
version, still by hand. It applies also to selections specified
without reference to islands.

Use a finite uncolourable family of N distinct real rays with
required bases and all right angles. Fix a required basis F,
the coordinate frame. Write Dᵢ for the sign vector with a minus
at i and two pluses. Any three of the four sectors can be put
in this form. Put L = 3/√2.

**Theorem.** For each i = 1,2,3 suppose an independent selection
Sᵢ hits every required basis except F. Orient its unit members
towards Dᵢ. Assume each member has dot product at least L−ε
with **all three** permutations of (1,2,2) signed according to
Dᵢ. For any positive integer k,

    ε ≤ 7·10⁻⁶ / 7^(k−1)    implies    N ≥ 9 + 12k.                (1)

For example **ε = 10⁻⁶
forces at least 33 rays**. The hypothesis on the three selections
is very restrictive.

In area terms, through order 32 at most two islands missing F
can have area above F(1) − 10⁻¹²/6400, using the normalized
area and F(1) of [038](../islands/038-sharp-island-area.md).
The numerical loss is small. The structural conclusion is
that approaching three maxima requires rays on both sides
of an explicit angle, in each of three planes up to small
errors, at successively smaller distances from that angle.

## 1. Corners with an error

Discard rays in no required basis. In its own sector write the
signed coordinates of any selection member as u,v,w, with the
signs absorbed. They have sum at least √2−ε and minimum at
least −ε/2. Indeed, if w is negative, the other two coordinates
satisfy

    L−ε ≤ (3/2)(u+v) − |u−v|/2 + 2w ≤ L + 2w.

The maximum m of the coordinates is then at least
√(1−ε²/4)/√2, using also u+v ≥ 2(L−ε)/3. Now use
2(u+v+w)−m ≥ L−ε. For nonnegative coordinates the same
argument works for m ≥ 1/√2, and otherwise
m(u+v+w) ≥ 1.

Consider a mark in S₁ ∩ S₃, writing it as (−a,b,c) in
the orientation of S₁. Its orientation in S₃ is opposite.
Indeed D₁+D₃ has length 2. Thus |b| ≤ ε/2, and the corner
tests in the two sectors give

    L−ε ≤ (3/2)(a+c) − |a−c|/2 − 2|b|.

So |a−c| ≤ 2ε. Such a mark has sine of angle at most 1.5ε
to M₂ = (1,0,−1). Permute this statement for the other
intersections. No mark belongs to three selections.

For q = (−a,b,c) in S₁ outside S₃, its basis has another
member from S₃ perpendicular to q. Thus

    a−b+c ≤ √(3−(√2−ε)²) ≤ 1+√2 ε,
    a+b+c ≥ √2−ε,       b ≥ 1/5.

The same perpendicularity test at the corner (2,1,−2)
gives 2a−b+2c ≤ L+ε, while 2a+2b+c ≥ L−ε. We will use

    (c−a)/b < 1.98.                                             (2)

Indeed for x = a/b, y = c/b we have y ≤ 3+10ε. If
y ≥ x+1.98, then −3ε ≤ x ≤ 1.021. The expression
2(2x+2+y)² − 9(x²+1+y²) decreases with y in this range
and is at most 12x−13 + 0.02(6x+20) − 7(0.02)² < −0.2.
The first corner inequality for q bounds it below by
−4Lε/b² > −0.002, a contradiction.

Call a required basis through a mark in Sⱼ ∩ Sₗ a basis
of label i, for {i,j,l} = {1,2,3}. The two other members
are its pair. As in 100g §2, if q is in a basis with three
different marks, then

    4 + 4bc + 4(b+c) ≥ 4(√2−ε)².

Consequently b+c > 0.82 and a < b+c. If q itself belongs
to S₁ ∩ S₂, we have |c| ≤ ε/2 and |a−b| ≤ 2ε. Thus

    a ≤ b+c+3ε                                                  (3)

unless **every** basis containing q is of label 1. This
conclusion is for q in S₁ outside S₃.

## 2. Two intervals at each label

Suppose N ≤ 8+12k. Work at any of the k scales

    d = 0.0049 / 7ʲ,     j = 0,…,k−1.

We have ε ≤ d/700 and 10⁴(N+1)ε² < d. For the latter use
d ≤ 0.0049 and ε ≤ 0.0049/(700·7^(k−1)), bounding one factor
ε by d/700.

For a pair of label i project both members onto Mᵢ⊥, and
in cyclic coordinates with i first write the projected rays as

    (−s,1,1),     s = √2 tan θ,     θ modulo π.

The axis corresponds to infinite parameter. The angle θ
is measured from (0,1,1) towards the negative axis. In each
label **both** of the following parameter intervals must occur
among its projected pair members,

    high    [2+d, 2+6d],
    low     [2−6d, 2−d].                                        (4)

We prove this by a colouring contradiction. By permutation it
suffices to exclude a missing high interval at label 1 (case H)
or a missing low interval at label 2 (case L).

Here are error bounds used below.

* Any unit pair member at label i has component at most 1.5ε
  in absolute value along the unit Mᵢ. Thus its last two
  coordinates differ by less than 3ε in absolute value.
* For **any** two perpendicular pair members at the same label,
  possibly from different bases, their projected angles differ
  from a right angle modulo π by less than 4ε². Indeed the
  absolute normalized dot product after projection is at most
  2.25ε²/(1−2.25ε²). When ε = 0 read all angular errors as
  zero, or apply the proof with a positive admissible ε.
* In particular, if 1.9 ≤ s ≤ 6 the mate has projected
  representative (w,1,1) with |w−2/s| ≤ 20ε². This follows
  by differentiating √2 tan θ near the mate, whose ideal
  absolute parameter is at most 2/1.9.
* When choosing a cutoff in a parameter interval of length
  0.2d inside [1.9,2.1], we can keep its angle more than
  20ε² from all projected pair members of that label.
  The available angular length is at least 0.04d by
  dθ/ds = √2/(2+s²), and at most N forbidden intervals
  remove at most 40Nε².

Choose two cutoffs t,u by the following rule. Use the angular
avoidance just proved wherever a range is given. The fixed
cutoffs also have that avoidance by the missing interval.

    case H    t = 2+3d,                 2−2.6d ≤ u ≤ 2−2.4d,
    case L    2+2.4d ≤ t ≤ 2+2.6d,     u = 2−3d.

## 3. Exchange near the first bisector

Begin with S₁ and drop S₁ ∩ S₃. All remaining q = (−a,b,c)
satisfy (2) and b ≥ 1/5. For each of these in a pair of
label 1, use its projected parameter s = 2a/(b+c), with
|b−c| < 3ε. If s > t, replace q by its mates in **all**
bases containing it. These are all pairs of label 1, since
a−b−c > 1.2d(b+c) > 3ε and (3) applies. We have s < 6.
Write s₊ for the parameter of such a replaced q. In case H
we have s₊ > 2+6d and in case L we have s₊ > 2+2.4d.

Each new choice has representative

    (w,1+η,1−η),     |w−2/s₊| ≤ 20ε²,      |η| ≤ 3ε.

Indeed its projection before rescaling has length at least
√(1−2.25ε²), so the common coordinate after projection
has absolute value greater than 1/2 before rescaling.
The new choices are positive, with w ≤ 1−d.

Check compatibility with a retained q. If q occurred in
a pair of label 1, its parameter was below t and its
projected angle differs from that of the replaced ray by
more than 40ε². Both parameters lie between −3ε and 6.
Perpendicularity to the new choice would force the two
angles to differ by at most 8ε², by comparing both with
the projection of that choice. Otherwise (3) holds and

    −wa + b+c + η(b−c) ≥ d(b+c) − 3ε − 3√2 ε > 0.

For future use, write R = (a−c)/b on retained q. Then

    R ≤ 1+1.01d in H,       R ≤ 1+2.61d in L.                    (5)

For rays covered by (3), use R ≤ 1+15ε. For the remaining
rays use R = 1 + (s−2)(b+c)/(2b), with |b−c| < 3ε.
Here s ≤ 2+d in H by the missing interval, and s ≤ 2+2.6d
in L.

## 4. Fill near the second bisector

Add e₂. Every previous choice has nonzero second coordinate.
It remains to hit bases of label 2, the ones through the
dropped marks. In each pair choose the projected angle in
the open interval of width π/2 starting at θ(u). In original
coordinate order the projections chosen have representatives

    (1,p,1),       p ≤ −u or p ≥ 2/u,

or are the axis e₂. This chooses exactly one pair member.
Indeed no member lies within 20ε² of the starting endpoint
and hence none within 16ε² of the far endpoint, by the
mate estimate on angular errors. The same margins prevent
any two choices being perpendicular across different pairs.

More precisely, for a finite p we have

    H    p ≤ −2+2.6d   or   p ≥ 1+1.2d,
    L    p ≤ −2+d      or   p ≥ 1+3d−40ε².

In L the negative case follows from the missing low interval.
For 2/u ≤ p ≤ 1.1 the mate has positive parameter within
40ε² of 2/p by the angle estimate and differentiation.
It must be below 2−6d. This gives the displayed lower bound
on p, which is immediate also for p > 1.1.


All choices have nonzero second coordinate. For |p| > 8,
including the infinite case, the unit vector has second
coordinate of absolute value above 0.98 and norm on the
other two below 0.18. It cannot be perpendicular to any
retained or exchanged unit vector since their second
coordinates are at least 1/5 in absolute value.

For |p| ≤ 8 the actual representative is

    (1+κ,p,1−κ),      |κ| ≤ 13ε.

Indeed before rescaling the absolute common coordinate of
the projection is above 0.12. Test the dot products.

* On a retained q the result differs from c−a+pb by at most
  19ε. For negative p the latter is below −0.006b by (2).
  For positive p it is at least 0.19db by (5). In either
  case the error cannot close the gap.
* On an exchanged choice the result differs from 1+w+p
  by at most 50ε. For p positive there is no problem.
  In H, w ≤ 2/(2+6d)+20ε² < 1−2.9d. In L,
  w ≤ 2/(2+2.4d)+20ε² < 1−1.18d. Thus for negative p
  the expression 1+w+p is below −0.17d in either case.

This completes the colouring contradiction in both cases,
proving (4).

## 5. Counting the forced rays

Take one representative in each interval in (4), for each
label and each scale, together with its actual mate. Within
one label all 2k intervals are disjoint. The representatives
are distinct, as are the mates. Indeed equality of mates
would put the projected angles of the two representatives
within 8ε². Distinct intervals are separated in parameter
by at least the smallest scale, hence in angle by at least
one fifth of that scale.

Every representative has the sign pattern of its label,
with all three coordinates nonzero. Its mate has all
coordinates positive up to sign. Mates at different labels
are distinct as well. In the unit mate at label i the other
two coordinates differ by less than 3ε, but coordinate i
differs from their mean by at least 0.2d. Indeed in projected
coordinates

    |w−1| ≥ d/(2+6d) − 20ε²

and the common coordinate before rescaling is above 1/2.
Having two labels would make all three pairwise differences
less than 6ε. This accounts for 12k different interior rays.

Finally the three axes belong to the family. Each selection
needs a blocker at each axis to prevent adding that axis.
The corner tests on a blocker with one zero coordinate force
the other two signed coordinates positive and within 2ε of
each other, by the first estimate in §1. At each axis there
are both relative sign patterns among the three selections,
so at least two distinct blockers occur there. This adds
nine rays, contradicting N ≤ 8+12k.

## 6. Passing from area to corners

Use k = 2 and ε = 10⁻⁶. In one sector take a corner with
coordinates (2,2,1)/3 after reflection. In the coordinates
(t,θ) of [038](../islands/038-sharp-island-area.md) the
first coordinate t is largest and θ₀ = arctan(1/2) is
the angular coordinate of that corner. Consider the patch

    2/3 − ε/40 < t < 2/3,
    θ₀ + 0.16ε < θ < θ₀ + 0.20ε.

Here the full angular slice is allowed in the one-blocker
upper bound of 038. The patch lies in the slice since
w′(t) ≤ 5.4 up to 2/3 and the lower endpoint at 2/3 is
θ₀. Every point of the patch is within Euclidean distance
ε/4 of the corner, by the speed bounds 2 in t and 1 in θ.

If a selected ray fails the corresponding corner test,
the island cannot meet this patch. Orient the ray towards
the points of the island, which is connected. Its dot
product at the corner is below 1/√2 − ε/3 and no point
of the patch can raise it to 1/√2. The normalized loss
against the slice upper bound is at least

    (ε/40)(0.04ε)/(2π) > ε²/6400.

The same applies at every corner in every sector. Two
islands above the area cutoff cannot share a sector.
To see this use the union of **two** disjoint
such patches, one by each of two different corners. Its
normalized area exceeds twice ε²/6400. Each island misses
at most ε²/6400 of that union by the same slice bound, so
they would intersect. Consequently three islands above
the cutoff supply the three sectors and all the tests
in (1). This proves the claimed area consequence.
