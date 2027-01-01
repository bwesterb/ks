# A hand proof of the 49-ray bound at seven centres

This proves the two numerical lower bounds of
[091s](091s-nineteen-pairs-at-seven-centres.md) by four
weighted Cauchy–Schwarz estimates. It completes a hand
proof of both lower bounds in
[091t](091t-forty-six-rays-with-one-full-basis.md).
The rational tangent certificates in 091s give more
information on the case of equality.

**Theorem.** Suppose a real three-dimensional system
forces X to zero using all perpendicularities and a
list of bases. Of the listed bases missing X exactly
one is full, meaning nonorthogonal to X in all slots.
Suppose at most seven distinct horizontal rays in X⊥
serve as centres of the remaining bases missing X.
Then there must be exactly seven centres, at least
**nineteen** such remaining bases and at least **49**
rays including X.

The example of 091s attains all three numbers. Allowing
more centres gives the sharp lower bounds of **seventeen**
and **46** instead by 091t.

## 1. Seven lines leave very little slack

Use only §§1–2 of 091t to start. For each of the three
roots of the full basis there is a record list on a
projective circle of length π. It starts at the root
line, visits a subset of the centre lines in forward
order and ends at the starting line, a half-turn later.
A centre line is perpendicular to the corresponding
centre within the horizontal plane. Write mᵢ for the
number of visited lines on list i.

Write hᵢ for the root's squared overlap with X.
For any gap g between consecutive entries the log
length loss is at least

    f(g) = −log cos g ≥ g²/2 + g⁴/12,

since tan x ≥ x and then (tan x)′ ≥ 1+x². This applies
also to the initial and final gaps. Total loss on list i is

    Lᵢ = log((1−hᵢ)/hᵢ).

By 091t (1), mᵢ ≤ 7 gives hᵢ < .347, with the stronger
caps .3254 for mᵢ ≤ 6 and .297 for mᵢ ≤ 5. As Σhᵢ = 1,
the only possibilities are (6,7,7) or (7,7,7) up to
permutation. Thus there are seven centres. At most one
of the 21 possible records is missing. Call a missing
record an omission.

Order the root lines cyclically at 0 = d₀ < d₁ < d₂ < π
with gaps βᵢ from i to i+1. As in 091t §2,

    cos βᵢ = exp(−Sᵢ,ᵢ₊₁),      Sᵢⱼ = (Lᵢ+Lⱼ)/2.

Useful bounds are

    1 < βᵢ < 1.07,         ΣLᵢ < 2.084.                        (1)

Indeed .306 < hᵢ < .347. Thus cos βᵢ < .347/.653 and
cos² βᵢ ≥ .306/1.306 by 091t (2) with .347 in place
of .44. Compare cosine at 1 and 1.07 by Taylor sums
through degrees six and four respectively. By convexity
of log((1−h)/h) on this interval, the maximum total on
the closed height simplex is at (.306,.347,.347) up to
permutation. Use the exponential series through degree
eight to check exp(2.084) > (.694/.306)(.653/.347)².

For positive weights w on any collection of gaps put

    T = Σ w,      Q = Σ w g².

Cauchy–Schwarz gives

    Σ w f(g) ≥ Q/2 + Q²/(12T).                                  (2)

In particular, when there is an omission the ordinary
sum of squares over the 23 gaps satisfies Q < 4.05.

## 2. Distribution around the circle

The three arcs between successive root lines contain
**2, 2 and 3** centre lines in some order. A tie may be
assigned to either adjacent arc.

For this claim insert any missing centre as an additional
cut, which can only lower the sum of f by superadditivity.
No arc is empty. Otherwise one gap on the list starting
at the arc's initial root is at least one. Its loss
and that for the seven remaining gaps give

    Lᵢ ≥ 1/2+1/12+(π−1)²/14 > .9,

impossible since Lᵢ < log(.694/.306) < .82. The bound
uses that x²/2+(π−x)²/14 increases for x ≥ 1.

Suppose an arc contains just one centre line W. The centre
gaps on the two sides of W have total length 2u, leaving
t = π−2u on the five others. The two bounding roots split
one of those two gaps each on their own lists. The third
root splits one of the five others.

* Of the four pieces formed by the first two splits,
  the two incident to W have sum greater than one,
  giving loss at least 2f(.5). Drop the other two pieces.
* Each of the two gaps incident to W contributes uncut
  twice. The sum of squares of those four terms is at
  least 4u².
* The remaining lists of five, five and six gaps
  covering t give sum of squares at least 17t²/30.

Thus the last twenty terms give sum of squares at least

    4u² + 17t²/30 ≥ 17π²/47

by Cauchy–Schwarz. By (2) with T = 20 plus the polynomial
bound on 2f(.5), the combined loss exceeds 2.09, contrary
to (1). Every arc therefore contains at least two lines.

## 3. Location of an omission

Suppose list 0 omits a centre line W. Write A,B for
the lengths of the centre gaps before and after W.

First, the root line d₀ must be in one of these two gaps.
Otherwise the two gaps become a single gap of length A+B
on list 0. On the other two lists their squared contributions
are at least aA²+bB² with a,b each 2 or 3/2 according as
the corresponding gap contains no root or one root. The
root lines split distinct gaps by §2. Thus together the
two gaps contribute to Q at least

    (1+ab/(a+b))(A+B)².

The five remaining centre gaps each have squared coefficient
at least 3, reduced to 5/2 for those split by a root.
The sum of reciprocal coefficients, treating A+B as one
variable, is at most 71/30. Indeed if j = 0,1,2 roots
are in the two gaps, the three upper bounds are respectively

    1/2 + 2/3 + 6/5,     7/13 + 1 + 4/5,     4/7 + 4/3 + 2/5.

Hence Q ≥ 30π²/71 > 4.05, impossible.

Reverse the circle if necessary so d₀ immediately follows
W, allowing a tie in this order. Reversals here and below
are legitimate on the compressed lists. Reverse all
entries, replace every slope including the endpoints by
its partner and reflect angles. The losses between
entries are read in reverse order, and partner sharings
are preserved. We need only the gap inequalities and
sharings for these lists.

Write B = p+q with p from W to d₀. By §2 the other two
root lines split distinct gaps outside A,B. Consider
the 23 gaps as one vector. Its entries are

* A+p, q and two copies each of A, p+q,
* three ordinary gaps each repeated three times,
* for each of the two remaining centre gaps G,
  two copies of G and the two pieces into which its
  root divides G.

Compare with a reference vector of the same form taking

    d = 5π/37,       A = q = d,       p = 0,

all ordinary gaps d, and each G split into equal pieces
of length 3d/5. Its inner product with our actual vector is
3dπ since every centre gap contributes 3d times its length.
The reference vector itself has squared norm 3dπ as well.
Hence the squared distance to it is

    Q−3dπ < .05

by Q < 4.05 and π > 3.1415.

Now the arc d₂ to d₀ must contain three centres. Otherwise
it contains W and just its predecessor. In that case β₂
is the sum of A+p on list 0 and the first gap on list 2.
Cauchy–Schwarz bounds this sum by

    d + 3d/5 + √(.1) < 1,

contradicting (1). Thus W is at the end of the three-centre
arc, adjacent to the omitting root. Equivalently, dropping
W leaves exactly two centres per arc.

## 4. What a shared pair costs

Two records use the same pair only if the corresponding
slopes are equal or partners. Equal records are impossible.
As in 091t §3, for an equal record of lists i,i+1 join
the prefix of i+1 to the suffix of i there. The gaps
sum to 2π−βᵢ > 5 and there are at most fourteen, so
Sᵢ,ᵢ₊₁ > 25/28 by Cauchy–Schwarz. But each Lᵢ < .82.

By 091t §2 there is at most one partner sharing between
any two lists i,j. For j = i+1 it lies outside the arc
from dᵢ to dⱼ. At such a sharing the two log lengths
are negatives of each other. Thus

* the total log loss on the two prefixes to the meeting
  is Sᵢⱼ,
* the total log loss on the two suffixes from the meeting
  is also Sᵢⱼ.

We can bound the sum of f over any corresponding portions
of these prefixes or suffixes by Sᵢⱼ.

We show that at least nineteen distinct pairs occur.
With an omission there are twenty records. If fewer
than nineteen pairs occur, some partner sharing must
involve the omitting root 0. By reflection we may assume
this sharing is between 2 and 0. Without an omission there
are 21 records, requiring a partner sharing between every
two lists. In this case rotate to place the three-centre
arc from d₂ to d₀.

Name the centres in the order

    d₀  W₀  W₁  d₁  W₂  W₃  d₂  W₄  W₅  W₆  d₀.

With an omission W₆ is the omitted centre, which by §3
can lie on either side of d₀ next to it. In this display
the gap W₆ to d₀ is then **signed**, negative if W₆ lies
just after d₀. This correctly measures all actual gaps,
since list 0 skips W₆ and the other lists skip the cut d₀.

The 2,0 sharing lies among W₀,…,W₃. If there is no
omission we can reflect to place it at W₀ or W₁.
In this latter situation the 1,2 sharing lies among
W₄,W₅,W₆,W₀,W₁, in that order on both lists.

## 5. Four estimates

Use notation S(i,j,k) for the two suffixes of lists i,j
from Wₖ, and P(i,j,k) for the two prefixes to Wₖ.
In the following table give weight **two** to every
indicated portion in addition to the stated weights
on whole lists. Each portion is contained in the
corresponding part up to or from a sharing by §4.

| Case | Omission | Location tested | Whole lists | Extra portions |
|:---|:---|:---|:---|:---|
| A | yes | 2,0 at W₀ or W₁ | 4,5,4 | S(0,2,1) |
| B | yes | 2,0 at W₂ or W₃ | 4,5,4 | P(0,2,2) |
| C | no | 1,2 at W₄,W₅ or W₆ | 2,2,1 | S(0,2,1), S(1,2,6) |
| D | no | 1,2 at W₀ or W₁ | 2,2,1 | S(0,2,1), P(1,2,0) |

Hence using 2Sᵢⱼ = Lᵢ+Lⱼ the weighted sum of f is
at most 5ΣLᵢ in A,B or 3ΣLᵢ in C,D.

To check the estimates, number the ten gaps in the display
of §4 as x₀,…,x₉. List 0 in A,B uses

    x₀, x₁, x₂+x₃, x₄, x₅+x₆, x₇, x₈+x₉.

In C,D it splits the last term into x₈ and x₉. Lists
1 and 2 always use

    x₃, x₄, x₅+x₆, x₇, x₈, x₉+x₀, x₁, x₂,
    x₆, x₇, x₈, x₉+x₀, x₁, x₂+x₃, x₄, x₅.

Write the weighted sum of squares as Q = xᵀMx. Pick the
linear forms Z = cᵀx in the table. By Cauchy–Schwarz
Q ≥ Z²/D with D = cᵀM⁻¹c. The table uses (1) and π > 3.1415.

| Case | T | Z | D less than | Q greater than |
|:---|---:|:---|---:|---:|
| A | 116 | π+β₁/8 | .5263 | 20.27 |
| B | 118 | π | .4857 | 20.31 |
| C | 74 | π−β₂/4 | .673 | 12.27 |
| D | 78 | π+β₁/5 | .910 | 12.26 |

For the arithmetic, M is positive definite since the
displayed gaps determine x linearly. The contribution
of each diagonal block to D is as follows. The first
block uses indices (8,9,0) in A,B and (9,0) in C,D.
The last uses 7 in A,B and (7,8) in C,D.

| Case | First | 1 | (2,3) | 4 | (5,6) | Last |
|:---|---:|---:|---:|---:|---:|---:|
| A | 10/69 | 1/13 | 737/9280 | 81/1088 | 719/8576 | 1/15 |
| B | 10/79 | 1/17 | 2/29 | 1/13 | 5/57 | 1/15 |
| C | 89/800 | 1/9 | 3/31 | 1/11 | 67/656 | 9/56 |
| D | 3/25 | 1/5 | 179/1250 | 36/275 | 191/1425 | 2/11 |

For example, block (2,3) in A is 12(x₂+x₃)²+5(x₂²+x₃²)
with linear form x₂+(9/8)x₃. Any block au²+2buv+dv²
with linear form ru+sv contributes

    (dr²−2brs+as²)/(ad−b²).

For the first block in A,B the terms on list 0 have
weights 4 and 6 in some order on two gaps summing to
x₈+x₉+x₀. Lists 1,2 together have equal weights w
on x₈ and x₉+x₀, with w = 9 or 11 respectively.
These two divisions with a common total give reciprocal
coefficient 1/(24/10+w/2) by Cauchy–Schwarz. This also
works for signed x₉.

In A,B the lower bound (2) now exceeds 10.42 and in C,D
it exceeds 6.252. These contradict the upper bounds by
(1). Thus at least nineteen distinct pairs occur.

Finally none of these pairs has a leaf equal to a root
by the last argument of 091t §4, since all mᵢ ≤ 7
and .306 < hᵢ < .347. Distinct pairs are disjoint, so
counting X, seven centres, the full basis and the leaves
gives at least **1+7+3+38 = 49** rays.
