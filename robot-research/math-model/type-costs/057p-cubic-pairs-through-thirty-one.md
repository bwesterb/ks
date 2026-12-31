# No two cubic rays in a base through order thirty-one

**Theorem, computer-assisted.** In an uncolourable family of at most
31 distinct real rays with precisely eleven geometric bases, each
base contains at most one ray of degree three. All perpendicular
pairs and geometric bases are imposed. The same holds after
discarding any rays outside all bases.

This extends [057o](057o-one-cubic-per-base.md) by one ray.
Two refinements are useful independently. Seven or eight nearly
horizontal exclusions on eight bases admit a larger angular margin
when two contacts are already missing. Also, two centres on the
remaining ten bases give a higher conflict cost than the individual
centre maxima predict. We finish by keeping **one fixed orientation
of a mate frame** in part of the angular integral.

## 1. Notation and conflict costs

Use all the notation of 057o. We need only the case of 31 covered
rays. Of the 33 occurrences in bases, two are repeats, giving two
centres by [027c](../zero-arcs/027c-nine-required.md). Delete the
base E containing the two private cubic rays e₁,e₂ and keep the
other ten bases B. Both targets x₁,x₂ are forced to one and at
least one horizontal yⱼ perpendicular to the third axis e₃ must
be selected.

Write e,z for the numbers of centres among the x and y rays
respectively. Let J count in units of 10⁻⁷ the probability of both
x rays winning and at least one y winning, each in some base of B.
As in 057o orient and index so

    x₁ = (0,c,b),     x₂ = (d,0,f),     0 < c ≤ d,     bf > 1/3.

Here b = √(1−c²) and f = √(1−d²). All the frame and angle rules
used in 057o apply. In particular the k bounds of
[056i §1](../base-types/056i-two-pairs-of-centres.md) hold at any
order with eleven bases. For clarity write m_B(v) for extra
neighbours counted in B, and similarly for q_B,k_B.

Use inequality (2) of 057o. Its inputs still hold for one centre,
with the correction for a pair of centres now zero. They depend on
the k bounds, the number of bases and the events forced when the
winner selection is conflict-free.

* If e₃ is a centre there is **one** centre in B. Nine disjoint
  bases miss at least six contacts by
  [057i](../frame-cliques/057i-nine-disjoint-bases.md). Thus

      J ≥ −98150 + 488280 − 168280 + 6·73990 = 665790.

  Here e+z ≤ 1.
* If e₃ is private there are **two** centres in B. We have
  e + m + z ≤ 5 for m horizontal alternatives, and the lower
  bound on J is 888530 for two incident sharing edges or 832090
  for two disjoint sharing edges by 057o §2.

### Two disjoint sharing edges

We strengthen the latter bound to **J ≥ 864690**. Denote the two
centres by X,Y. Let U count the disjoint pairs of bases without
contact in B. If U ≥ 5 the extra 73990 suffices. So take U = 4.

Each choice of one base through X, one through Y and the six
other bases gives eight disjoint bases with no geometric triple
across three. All four misses must lie among those eight by
[057k](../frame-cliques/057k-eight-frames-and-four-more.md).
Varying the choice shows that **all four misses are among the six
other bases**.

Both centres have type 00. At two centres the maximum S = 171140
in 057o §2 occurs at m_B = 2 and q_B = 0. Every other entry has
S ≤ 138540 by substitution into the table of
[055d §3](../pentagon-types/055d-three-forced-winners.md). A
single such drop gives the extra 32600 needed. So assume X,Y each
have two private extra neighbours in B and are nonorthogonal.

All four cross pairs of bases through X and through Y have contacts.
By the slope argument of [057m §4](057m-four-blockers.md),
the common normal of X,Y must occur in one of these four bases.
Indeed the argument only needs that it be absent from these four
to contradict the four contacts. Name the base containing it D,
say through Y.

In each of the **other three** bases the two private slots have
no extra centre neighbour. Such a slot would be the same common
normal. The base makes eight contacts, two through its centre,
so the two private extra degrees in B sum to six. Neither can
be four. This would give k = 5 in the original eleven bases,
with a centre mate and no extra centre neighbour. By 056i §1
the opposite centre must then be adjacent to a mate of that slot,
impossible here. Nor can an extra degree exceed four by the k
bound. Thus both are three and their k values are at least four.
A cross contact between two of these three bases can only use
two private slots, contradicting the sum bound of seven on k.
This proves the improvement.

### Two further reductions for private e₃

If m+z = 5 the bounds of 057o §2 save 88940 per private y and
at least 47000 per centre y. With at most one centre y the saving
is at least 3·88940 + 47000. With two, the sharing edges must
be disjoint. Indeed two y rays cannot be perpendicular since e₃
is private. Both have type 00 and k_B ≤ 1, hence save at least
69640 each. In either case

    J ≥ 832090 + 88940 + 2·69640 = 1060310,

contradicting J ≤ 1026634 by 057o §§3–7.

Hence m+z ≤ 4. We may also assume m_B(xᵢ) ≥ 2 for each private
target. Otherwise the deficit of 88940 gives J ≥ 921030. When
e = 0 this already exceeds 915631 from 057o. We shall use the
assumption only for e = 0.

## 2. A larger margin on eight bases

**Lemma.** Take eight distinct required real bases and a pole v.
Suppose at least seven slots, counting occurrences, have squared
height at most 1/200 at v. Suppose also that at least two of the
28 base pairs share a ray or have no perpendicular contact. Then
an independent selection meeting the eight bases exists using
only rays of squared height greater than 1/200.

If two low slots occur in one base, select its third ray. This
ray has squared height at least 99/100. Apply
[027e](../zero-arcs/027e-propagating-margins.md) with the same
pole to the other seven bases. Each selected ray has squared
height above 1/33 and so cannot be perpendicular to the third ray.

Otherwise discard the low slots. There are b′ = 7 or 8 active
pairs and at most 26 active contacts. Apply the angular argument
of [027d](../zero-arcs/027d-positive-margin.md), using its table
`arcs5` and the last-strip interpolation there with threshold
1/200 < 1/48. In its notation the two contradictions are

    200 [(8−b′) L + b′ B − 26 C − 7 P] > b′ G,

with differences 60405257184 and 324549175296. This proves
the lemma.

### Application to nearby targets

Use e₃ private, m+z = 4, e = 0. The squared tangent R in
057o §3 satisfies

    R > 1/199.                                                    (1)

Suppose otherwise. With its pole v both targets and e₃ have
squared sine of separation from v at most 1/200. Select x₁,x₂
and omit their two bases. Both bases have only private rays, since
a neighbour of either target would be forced zero and cannot be a
centre by 027c. Hence both sharing edges remain among the eight.

All four y occurrences survive, by uniqueness of the contact
between two disjoint bases and E's two contacts with the omitted
bases. More explicitly each omitted base already contacts E
through an x ray, precluding a y in that base. There are at least
four extra neighbours of the targets in B counted with repetitions.
We lose at most one of these four in counting distinct rays among
the remaining eight bases. A repetition, or a neighbour in the
other target's base, must be the unique common normal of the two.
In the latter case it is a mate of the other target and was counted
only once. None is a y, since a y has nonzero first and second
coordinates and each x has just one of these coordinates nonzero.

Thus at least seven slots have squared height at most 1/200,
each perpendicular to one of e₃,x₁,x₂. The lemma supplies a
selection meeting the other eight bases compatible with the
targets and avoiding all y, a contradiction. This proves (1).

## 3. Upper bounds to check

Take the orientation xᵢ·p ≥ 1/√3 as in 057o §3 and use area μ
divided by 2π. For a cutoff τ write A(τ) for the upper charge
of one horizontal winner in one specified base above p₃ = τ,
with both projection signs counted. Write

    Pₖ(τ) = 10⁷ μ(X₁ ∩ X₂ ∩ {p₃ ≤ τ}) + k A(τ),

where Xᵢ is the event of a positive win of xᵢ. Here k counts
horizontal alternatives above τ, distinct from the vertex
statistic k(v). For τ > 1/√2, inequality (5) of 057o gives
J ≤ Pₖ(τ) with k = z if e₃ is a centre and k = m+z otherwise.

Use the same upper sums as 057o with 10000 height intervals
and 2048 intervals for the squared mate component. The bounds are

| τ | 0.708 | 0.720 | 0.740 | 0.750 | 0.755 |
|---:|---:|---:|---:|---:|---:|
| A(τ) | 136322 | 110597 | 73496 | 57246 | 49743 |

For d ≤ 0.24 both targets are private. Use the cubic moment
bound 057o (7), with the first four cutoffs and k in place of
four in the last term. The sine h of half the separation has
the same lower bounds, strengthened to h > 0.068 for k = 4
since h > 1.97/(2√199) by (1). Maximising the best upper
bound per coefficient rectangle gives

| k | 1 | 3 | 4 |
|---:|---:|---:|---:|
| Upper bound | 656671 | 787087 | 828409 |

This contradicts §1 in every case, also covering k = 0 and
k = 2 by increasing them by one.

For d ≥ 0.24 the following four checks suffice. Use the same
polar integral as 057o §5 with k horizontal charges.

| Row | e₃ | First winner | k used | Upper bound |
|---:|---|---|---:|---:|
| 0 | Centre | Private | 1 | 639183 |
| 1 | Centre | Centre | 0 | 550322 |
| 2 | Private | Private | 4 | 859851 |
| 3 | Private | Centre | 3 or 4 | 859999 |

In row 1 no y is a centre. In row 3, if k = 4 then the **second
winner is private**, since e + k ≤ 5. All bounds are below
the lower bounds of §1.

## 4. One fixed orientation

For rows 0,1 take τ = 0.708. For row 2 use τ = 0.750 or 0.740,
and likewise for row 3 with k ≤ 3. All use (8) of 057o. For row 3
with k = 4 we can first try the same inequality at τ = 0.750.
The following alternative supplies the improvement there.

Take τ = 0.755 and split the integral in two at x₁·p = 0.660.
On the lower part use (8) of 057o as before, allowing x₁ to
win either of its two bases. On the upper part use **x₂** as
polar axis, so interchange c,d and b,f. In 057o §5 use the bound
0.660 in place of a in the half-angle A, since x₁·p ≥ 0.660
here. The integration height t along x₂ still starts at 1/√3.

At each height use both allowed azimuth intervals of 057o §5.
Since x₂ is private, winning corresponds to one interval of
width w₀ per quarter turn, centred at a phase δ modulo π/2.
Crucially **the same δ applies at all heights**. Maximise the
sum of intersection lengths only after adding every height
contribution.

Here is the finite maximisation. In units π/16384 write N = 8192
for a quarter turn. Round the allowed endpoints out to integers
and w₀ up to an even integer w ≤ N. For an allowed interval
[l,r] the winning length is bounded by

    F(r−δ+w/2) − F(l−δ+w/2),
    F(qN+j) = q w + min(j,w),        0 ≤ j < N.

Here q can be negative. The resulting sum over all intervals
and heights is continuous piecewise linear in δ with breakpoints
at integers. It suffices to scan δ = 0,…,N. The term from the
right endpoint has slope −1 when δ lies in (r−w/2,r+w/2)
modulo N and zero otherwise. Use the opposite slope for the
left endpoint. The checker accumulates the changes of slope to
perform the scan once per coefficient rectangle.

## 5. Directed calculation

Run `python3 -B cubics_31.py` here with a C++17 compiler supporting
128-bit integers. [The Python code](cubics_31.py) verifies the arc
lemma, the tails and the cubic moment bounds, then compiles and
calls [the polar checker](cubics_31.cpp). Its cosine table is the
one of 057o in the same angular units.

Use 2000 height intervals, with the width bound at their upper
end. Start c,d on a common grid of width 64/10000 in the ranges
c < 0.82, d < 0.95. Allow d down to 0.2368 to cover 0.24.
Use c ≤ d, bf > 1/3, and for rows 1 and 3 use R > 1/32 from
057o §3. Apply the same outward bounds on azimuth intervals
as in 057o, rounding square roots at scale 10⁸. In the split
with projection cutoff 0.660 take separate bounds for the
numerator and denominator of the cosine of A. For the latter
use the smallest possible bf and smallest height when the
numerator bound is positive, the largest of both when negative.

Try the applicable bounds on each rectangle. When the best does
not fall below 665790 in the first two rows or 860000 in the
last two, bisect both coordinates and repeat for that row.
Every certificate closes. There are 9981 visited rectangles
and 9605, 9173, 9816 and 9338 row checks respectively.

Integer square root uses a floating initial guess corrected by
integer comparisons. The polar checks use 64-bit products up to
9·10¹⁶, or signed 128-bit for the scaled angular comparisons
and the cap test. The squared numerators and denominators before
multiplication by 10¹⁴ are at most 4·10²². The cap comparison
has both sides below 3·10³⁴. These are within range.
