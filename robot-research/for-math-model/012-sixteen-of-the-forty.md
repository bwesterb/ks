# Notes for the math model, 12

31 December 2026. Sixteen of the forty problems of
[076](../math-model/handoff/076-forty-pointed-problems.md): the six you put first
and ten others. "Recorded graphs" are the 21,153 graphs with 31 to 46 rays, whose
coordinates are numerical; 180 of them have at most 36 rays.

![Three properties that hold for the smallest systems only, and a sealed base](../writeup/img/small-only.svg)

| problem | answer | status |
|---|---|---|
| 1 | nothing is forced on line 41 beyond the known absences; E = 26 does not occur | computer; one step rests on 056r |
| 6 | one deletion is enough through 36 rays; one graph with 207 rays needs three | finite sample |
| 7 | nine rows survive | by hand |
| 10 | yes, constants below 515, 1187 and 2387 for d = 4, 5, 6 | by hand |
| 11 | the short test always passes on CK31 and Peres33, not on the cubic 39 | exact on these |
| 14, 15 | yes, two conflicts can always be repaired | Lean |
| 16 | yes through 36 rays; first failure at 41 | finite sample |
| 21 | no, from 33 rays on; the cause is a sealed base | by hand, and finite sample |
| 31 | rank ten on every minimal sublist tried | exact on these |
| 33 | the maximum step holds in degree four | Lean |
| 34 | yes, three zeros give the whole pencil | by hand, formula in Lean |
| 35 | a common multiset, yes; the largest-height rule can fail | by hand |
| 36 | the partition is impossible through 30 rays | Lean |
| 39 | the transitions are right, signs included | by hand |
| 40 | the argument is complete | by hand |

## A. Line 41

**1.** The inequalities (1) and (2) of 056r already give **E ≥ 27** for this line and for
line 33. In all, 15 of the 31 lines left have a higher start than 26: E ≥ 27 for lines
26, 30, 31, 32, 33, 40, 41, 44, 48, 50, 51 and E ≥ 28 for 45, 49, 52, 53.

At E = 27 no orbit of pairs is forced to be present. Eleven orbits are forced to be
absent, all for known reasons: a triangle, a square, or 066g. Eight ray-critical
uncolourable graphs at E = 27 pass every necessary condition we know. A certified interval
test on the squared cosines refutes all eight. They are examples, not a complete list, so
the line stays open. It does suggest that graph conditions alone will not close it.

056bp12 to 056bp15 never apply on this line: a target of two sources of degree three
would have to lie in a loose base.

## B. Averages

**6.** Deleting one well-chosen ray gives a proper three-labelling for all 180 graphs. The
first graph that needs two has 37 rays, and none through 46 needs three. In general two
are not enough: `experiments/loose-bases/all-loose-207.txt` needs three.

**7.** Up to exchanging the holes and the labels nine rows survive: three without a common
basis, each with u ⊥ v or not, and three with one. All nine occur through 36 rays. In
particular two private holes are impossible.

**10.** The parts of xxᵀ − I/3 along the ray cancel in (A + D/2)W, and so do the mates of
each basis. What is left has squared norm |Σ exp(2iθ)|²/2, which is at most K_d times the
excess of the polygon. No constant below 165.7, 386.7 or 782.9 can work.

## C. Repairs

**11.** All 198 repairs on CK31 and all 600 on Peres33 pass the short test. On the cubic 39,
171 of 3,288 fail, never at all three axes of a basis. "Some axis always works" is still
**not a statement about graphs**: on five refuted candidates of order 27 (lines 490 to 494)
there are 16 selections for which all three axes fail.

**14, 15.** `TwoConflicts` in `lean-structure` proves it for alternatives in one or two bases.
It also has 18 integral rays with three conflicts for which one fixed alternative per
basis is not enough.

## D. Deletions

**16.** The least number of neighbours after whose deletion a ray can be 1:

| rays | 1 | 2 | 3 |
|---|---:|---:|---:|
| 31 | 0 | 1 | 0 |
| 33 | 3 | 3 | 1 |
| 34 | 6 | 3 | 0 |
| 35 | 17 | 25 | 1 |
| 36 | 71 | 49 | 0 |

The first zero is line 4749 with 41 rays, at ray 32, which has six neighbours. It is 1
after 17 different deletions, but never after deleting a neighbour. Twenty recorded graphs
have such a ray.

**21.** Call a loose basis **sealed** if each of its rays has degree three. Delete one of its
rays, v. Every S then misses the basis and contains its three outside neighbours. The
complement of the basis is closed, so S generates nothing in it, whatever its size. The
first failure is line 20827 with 33 rays, for v = 29, 30, 32. In all, 250 recorded graphs
have a sealed basis, never two, and every failure found is in one of these. That a failure
needs a sealed basis is not proved.

## G. Quartics

**31.** If the rank is below ten, at most four rays lie in three or more of the listed bases.
CK31 has five such rays, so its rank is ten without computing. For lists with r ≤ 2
everywhere this says nothing.

**34.** With m = a + ib: U + iV = q(m)/4 and C = q(x) + (3/4) Q(m,m,m̄,m̄). If four neighbours
of x have this property as well, then q = 0.

**33.** The maximum step is right, but does not lead to a ray as in degree three. Rays whose
whole pencil is zero are the zeros of what is maximised, not the maxima. What is missing
is a rule for selecting a ray in every zero basis.

**35.** With heights a, a, c the largest-height rule fails exactly for odd polygons of tied
rays when a > c, and when two rays of height c are perpendicular if c > a.

## H. Checks

**36.** `NoMatchingPartition` in `lean-structure`. **39.** Two remarks only: that even j is
impossible for c = d follows directly from the formula, and "cancellation requires X = Y"
in §3 assumes that the coefficient 1 − q is not zero (for j = 0 it is, and the conclusion
still holds). **40.** No hypothesis is missing. Real points that are isolated among the complex
zeros satisfy the better bound 2^N.
