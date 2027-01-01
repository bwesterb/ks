# Two holes on thirty rays with 71 perpendicular pairs

**Theorem, using computer-assisted integrals.** Let each of thirty
distinct real rays in dimension three belong to a geometric basis
of the set. If there are at most **71 perpendicular pairs**, a proper
three-labelling of the whole graph is possible after deleting at most
two vertices.

By [062i](../frame-cover/062i-seventy-pairs.md) it is enough to treat
exactly 71 pairs. The new rule changes a ray to a label used by just
one neighbour, on proof that this neighbour **will stay erased**.
The resulting mean number of erasures is at most **2.999884295094**.
A covered example on 30 rays needing three holes would therefore
have between 72 and 75 pairs by
[104d](../projective-incidences/104d-seventy-five-on-thirty.md).
The two-hole conclusion alone gives no KS colouring.

## 1. Three simultaneous operations

Use the same random frame and score as 062i. Give a ray the label of
its largest absolute coordinate. Of the two ends of any conflict,
meaning equal labels on perpendicular rays, erase the one of higher
score. The score is the sum of the two smaller absolute coordinates
divided by the largest. Ignore ties of probability zero. Use original
labels throughout when deciding the operations.

Sign and permute the coordinates at x to write

    x = (p,q,1),     0 < p < q < 1.

Retain the two operations counted in the proof of 062i.

1. **Restore.** A ray with a unique conflict can take back its
   original label if its conflict neighbour stays erased or changes
   label. Use only the counted events from
   [062h](../frame-cover/062h-sixty-nine-pairs.md), in which the
   unique neighbour has a second conflict, is erased, and has form
   (−u,−v,1) with u > v in these coordinates.
2. **Change to an absent label.** The 062i event changes x from 3
   to 2 with no original neighbour of label 2. It requires p < 0.46,
   q > 0.97, and the first neighbour on the conflict arc of x beats
   x in score. The gap after this neighbour is at least 19°.

The following is the new operation.

3. **Change at an erased neighbour.** Require p < 0.45, q > 0.95.
   Take a neighbour y of x of form

       y = (r,−1,s),     0.70 < r < 1,     s = q−pr,     r > s.

   Along the circle of neighbours of x go from y towards decreasing r.
   The next neighbour z must be a conflict of x of lower score,
   of form (−u,−v,1) with u < v. Require the previous gap at y to
   be at least 13° and the gap following z to be at least 20°.
   Finally require y to be erased by the particular conflict in §2.
   Change x to label 2.

Here and below use the projective neighbour circle of circumference
180°. The label-2 arc in x⊥ runs from r = 1 to r = −(1−q)/p.
Its portion before y has length below 13°. Indeed, writing X = ‖x‖,
the tangent of this acute angle is

    (1−r)X / (1+r+s(q−p))
       ≤ 0.30 √(2+0.45²) / (1.70+0.50²) < tan 13°.

The gap after y contains the rest of the label-2 arc and reaches
z, the first neighbour of label 3 on the arc described in
[062d §1](../frame-cover/062d-two-holes-through-twenty-nine.md).
Thus y is the unique neighbour of label 2.

**Compatibility.** Neither change can be counted as a restoration
since the conflict used to erase x has u < v. The two changes differ
in the presence of label 2. In operation 3, y cannot change, as both
of its smaller absolute coordinates exceed 0.50. Its erasing conflict
will have the ordering that prevents a restoration, so y stays erased.

Two changed rays going to the same label 2 cannot be perpendicular.
For the two rules let P,Q be the upper and lower bounds on p,q. Write
P′,Q′ for the rule at the second ray. When its original label is 1,
the middle product dominates since QQ′ > P+P′. If its original label
is 3, perpendicularity requires the form (−w,−t,1) with w < P′,
t > Q′ and pw = 1−qt. From the start of the conflict arc of x the
angle to this ray has tangent at most

    √(2 P′² + (1−QQ′)²) / [Q(1+Q′)].

Indeed its tangent is (w−u₀)X / [q(1+w u₀+t)] with u₀ = (1−q)/p.
This bound is below tan 19° if x uses operation 2, below tan 20° if
it uses operation 3. Thus the second ray must be the first conflict
of x and beat x. Interchanging the rays requires x to beat it.

Consequently all counted changes and restorations give a proper
labelling on the remaining rays.

## 2. The two adjacent gaps on different circles

In operation 3 put Y = ‖y‖ and

    K = p+qr,     L = 1+qs,     T = r−ps,     x × y = (L,T,−K).

Let A be the gap at x from y to z. At y take the gap B from x towards
x × y. Only use A,B below 60°. Write a = tan A and b = tan B.
Represent z and the neighbour erasing y, respectively, by

    U = X y − a(x × y),           V = Y x + b(x × y).

These give the desired rotations since x,y are perpendicular and
the cross product has length XY. Along the first rotation the first
coordinate divided by the negative second coordinate decreases from r.
Require

    0 < −U₁ < −U₂ < U₃,       −U₁−U₂ < (p+q)U₃,
    0 <  V₃ <  V₁ < V₂,        V₁+V₃ < (r+s)V₂.

The first line gives the required conflict of x. The second gives a
conflict of y beating y. In the increasing order of the two smaller
coordinates s,r at y, its conflict neighbour has ratios V₃/V₂ and
V₁/V₂. Their order excludes a restoration of y under operation 1.

For fixed p,q,r define the allowed rectangle in a,b by these equivalent
linear inequalities, using positive a,b.

    aL > Xr,     a(L−T) < X(1+r),     a(K−T) > X(1−s),
    a[L+T−(p+q)K] < X[(p+q)s−1+r],

    b(L+K) > Y(1−p),     b(L−T) < Y(q−p),     bK < Y,
    b[L−K−(r+s)T] < Y[q(r+s)−1−p].

## 3. Certified probability for a specified comparison

A comparison at the edge xy uses one of the two gaps adjacent to y
at x and one of the two adjacent to x at y. There are four choices.
Fix such a comparison, using the gap at x as A. Temporarily assume
the 13° and 20° requirements. The probability of the event of §§1–2
for these particular gaps is bounded below using the integral of

    3 / (π² X² Y²) dp dq dr

over the allowed region. Indeed p,q have density 12/(π X³), and
the angular speed of y with respect to r is X/Y². Conditional on the
two unoriented perpendicular rays the specified pair of sides gets
probability 1/4 by independently reflecting the two axes relative to
their common normal. This is the same factor as in 062d §3. Every
event charged to a single x determines its unique y, then the
specified next neighbour on each circle. Thus there is no overlap
when adding the gains for that x.

[erased_neighbour.cpp](erased_neighbour.cpp) produces a lower table
R(A,B) on bins of width 1/8°. Use a rectangular mesh of widths
1/2048, 1/8192, 1/2048 in p,q,r, retaining only cells
entirely in range. Round outwards in units of 2⁻¹⁹ and bound square
roots by integer comparisons. In particular use independently the
lower and upper endpoints of s, K, L and T.

For each of the first three inequalities in either group take
the interval of tangents guaranteed by the worst endpoints.
In the last inequality use the upper bound on the bracket on the
left and the lower bound on the right. With a negative lower bound
on the numerator of the right side, use the upper bound on Y in
that product. For A simply discard the cell if its right side
cannot be bounded strictly above zero. Round the resulting
intervals inwards to full angular bins with the tangent enclosures
of 062d. The inequalities hold almost surely even at bin boundaries.

Add the lower density from 0.303963550 < 3/π² and the upper bounds
on X²,Y² to the corresponding rectangle of bins. Use a difference
array, prefix sums and division by the grid density. Entries are
rounded down to billionths. Every density weight is below 10⁸ in
these units. Fewer than 232 million cells are considered, so even
four updates per cell and the prefix sums fit in signed 64 bits.
The products in the bounds on angles and density use 128 bits.


## 4. Lower bounds per comparison

From here on work in **millionths**. Fix one geometric basis through
each ray. Its mates divide the neighbour circle into halves of 90°.
There are 60 halves with a total of 142 gaps. Use the concave upper
bound U on erasure probability per gap from 062d §6, and the same
line on G(j) = j U(90°/j) at 2 and 3 gaps as 062i. The first mean
is at most

    38·48044.674420 + 22·54845.757597 = 3032304.295094.

A half containing one, four or at least five gaps saves at least
16155, 3776 or 8558 respectively by 062h §1. Call a ray with any
such half exceptional. Call all other rays normal. On normal rays
call the gaps of two-gap halves long and of three-gap halves short.
For these halves use the tangent slacks S₄₅ and S₃₀ of 062d §4,
whose sums on a half give the saving from unequal gaps.

Use only changes at long gaps. Count 310 per normal two-gap half
for operation 2 by 062i §2, temporarily ignoring the 19° requirement
and capping each end of a long gap at 155.

For comparisons between normal rays use the following credits,
temporarily ignoring the checks on adjacent gaps. Let R₀ be R of
§3 capped at 114 and taken zero if either argument is at least 60°.
Use the lower bounds F of 062d §3 for operation 1 as in 062h, set
to zero if A < 10° or B ≥ 60°. For A ≥ 60° use its monotonicity
in A. The credits are

* for two long gaps A,B, take R₀(A,B)+R₀(B,A)
* for long A and short B, take min(270, F(A,B)+R₀(A,B))
* for two short gaps, take zero.

Here the two terms in the first case count changes at different
rays. In the second case the two terms use disjoint events at x.

**Checks on adjacent gaps.** Reserve the following amount D(t) at a
gap t, once for each adjacent long gap on the same circle.

| t | Below 13° | 13° to below 19° | 19° to below 20° | At least 20° |
|---|---:|---:|---:|---:|
| D(t) | 923 | 383 | 228 | 0 |

Indeed if t < 13° the comparison at the end of the long gap next
to t may lose the event of operation 3, and for t < 10° also the
event of operation 1. There are two comparisons there, so reserve
2·270. At the other end of the same long gap we can lose the event
of operation 3 for t < 20°, since t could be the gap after z.
Reserve 2·114 for that. Finally reserve 155 for t < 19° in case
of losing operation 2. A long t is adjacent to at most two long
gaps. A short t is adjacent to at most one.

Each long gap participates in four comparisons, counting also
comparisons to exceptional rays. For a long A add to each of these
four comparisons the following amount L(A), and for a short B keep
J(B) available for the entire three-gap half.

    L(A) = [S₄₅(A)−2D(A)]/4 + 5(A−45°),
    J(B) = S₃₀(B)−D(B).

Angles in the linear term are in degrees. Its sum vanishes over
each two-gap half. The total used is therefore within the available
tangent slacks after the reservations.

[erased_neighbour.py](erased_neighbour.py) verifies L ≥ −3, J ≥ 0
and the following lower bounds.

1. For a comparison of two long gaps the credit plus L(A)+L(B)
   is at least **100**.
2. On each normal three-gap half the credits for mixed comparisons
   plus their L amounts and the three J amounts give at least
   **210 per mixed comparison** in total.

For the second check fix the four consecutive slots of the half.
Let a,b,c,d each be the number of long gaps at the opposite slot
of that edge, zero for an exceptional ray. The three short gaps
t₁,t₂,t₃ thus have m₁ = a+b, m₂ = b+c, m₃ = c+d mixed comparisons.
Let W(B) be a lower bound, uniform in A, on L(A) plus the mixed
credit. Check

    Σ [J(tᵢ) + mᵢ W(tᵢ)] ≥ 210 Σ mᵢ.

This is affine in a,b,c,d, so only 0 and 2 are needed for each.
Use sixteenth-degree bins with the tangent slack lower bound from
062h §2. Use the enclosing eighth-degree bins for R and F. The
indices of three short bins must sum to 1438, 1439 or 1440 since
the gaps sum to 90°. The integer check minimises over exactly this
relaxation.

## 5. Counting the comparisons

Let nⱼ be the number of halves having j gaps and n the number of
normal two-gap halves. Write Dₑ for the sum of degrees of exceptional
rays. Let S be the number of mixed comparisons on edges with both
rays normal. By §4 we get 50 for every occurrence of a long gap in
a comparison, plus 160 for every mixed comparison. An occurrence
opposite an exceptional ray may give only −3, losing up to 53.
There are at most 4Dₑ such occurrences. With eight occurrences
per two-gap half and operation 2, this saves

    (310+8·50)n + 160 S − 4·53 Dₑ = 710 n + 160 S − 212 Dₑ.

The bounds from exceptional halves are still available. Since
n₂ = 38 − 2n₁ + Σ_{j≥4} (j−3)nⱼ and we lose at most one two-gap
half per exceptional ray,

    n ≥ 38 − 3n₁ + Σ_{j≥4} (j−4)nⱼ,
    Dₑ ≤ 4n₁ + Σ_{j≥4} (j+3)nⱼ.

Hence above the baseline 38·710 we have at least the following
correction for each exceptional half.

| Gap count | Correction |
|---|---:|
| 1 | 16155 − 3·710 − 4·212 |
| 4 | 3776 − 7·212 |
| j ≥ 5 | 8558 + (j−4)·710 − (j+3)·212 |

All are positive. One half of size one, one of size at least five
or three of size four already suffice to reach 32420. If two
four-gap halves are at the same ray the bound is at least
38·710 + 2·3776 − 8·212, also sufficient.

In the remaining cases let E list the degrees of the exceptional
rays, each 6 or 7. Let p,h count normal rays of degree five and
six respectively, and k all rays of degree above four. Thus

    p+2h = 22 − Σ_{e∈E} (e−4),        k = p+h+|E|.

Use the slot numbers of 062h §2, counting long gaps on either side
of a neighbour at a normal ray. At degree four these are all 2,
at five they are 1,2,1,0,0 and at six all 0. Put

    U₀(k) = floor((11k² + 469k − 250)/312),
    M = max(0, 4p+6h−2U₀(k)),
    Z = max(0, M−2p, 6h−binom(h,2)−k).

By 062h §3, U₀(k) bounds the number of edges within the k higher
rays, since k ≥ 8. At least M edges from normal higher rays to
degree four have slot number 0 or 1 at the higher ray. Indeed
there are at least 5p+6h−2U₀(k) such edges before excluding
the p slots numbered 2. At least Z have slot number 0, as in
062i §4. There are only 2p slots numbered 1. Also the union of
the neighbourhoods of the h rays has size at least
6h−binom(h,2) since two rays have at most one common neighbour.
All but at most k members of this union have degree four.

On an edge with normal slot numbers i,j the mixed count is
i(2−j)+(2−i)j. This gives one per slot numbered 1 on these
edges, one more for 1 against 2 and four for 0 against 2.
At most min(Dₑ, |E|p) slots numbered 1 face exceptional rays.
Consequently

    S ≥ max(0, 2p + M + 3Z − min(Dₑ, |E|p)).

Use n ≥ 38 and add 3776 per exceptional ray. Minimising over h
gives the following savings in millionths.

| E | Empty | 6 | 7 | 6,6 | 6,7 | 7,7 |
|---|---:|---:|---:|---:|---:|---:|
| Saving | 32420 | 33004 | 32632 | 33908 | 33216 | 32524 |

The final mean is at most 3032304.295094 − 32420 =
2999884.295094 millionths. The number of holes is integral,
so some frame leaves at most two.

## 6. Reproduction

In this directory run the following with assertions enabled in
Python 3 and a C++20 compiler supporting signed 128-bit integers.

~~~bash
python3 -B erased_neighbour.py
~~~

The script uses the integrals of 062d and 062i and the new table
of §3, with temporary files under `~/tmp`. The discrete checks
use integer arithmetic in trillionths. The new table accepts
113,206,835 cells. The two lower bounds checked in §4 are
101.420598 and 210.941233 before rounding down. An independent
build of the new integral with undefined-behaviour checks enabled
produced an identical table.
