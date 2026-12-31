# Five neighbours when the repeated rays occur apart

**Theorem, computer-assisted.** Use at most **32 real rays** in three
dimensions, imposing all perpendicular pairs and all geometric
bases. Suppose v cannot be assigned zero. Suppose deleting v and
all its neighbours leaves five bases on thirteen distinct rays.
If the two repeated rays occur in disjoint sets of bases, then
**v has at least six neighbours**.

Together with the hand proof [051q](051q-five-neighbours.md),
this gives the same conclusion **through 31 rays in both cases**.

We use the circular order and the single cycle of projection
groups. The main new step is to count the rays required by several
paths of forced choices at once. In particular the two ends of
a path and the order of its lines determine **every binary pair
on the path**, even if the two propagations meet halfway.

## 1. The five bases and the unknown angles

Use [051p §§1–3,7](051p-two-repeated-rays.md). Fewer than five
neighbours have already been excluded. Suppose there are five.
They are the four primary horizontals belonging to the two
repeated rays and one unpaired horizontal h. Exactly one ray z
of the five untouched bases is perpendicular to h, and some
basis through h misses z. Thus we account for 21 distinct rays,

* v, the five horizontals and the thirteen untouched rays,
* two further rays perpendicular to h.

Discard active rays outside all bases. They can be restored at
zero. As in 051q §1 there are seven moving groups, the two primary
groups and five groups with a single untouched occurrence each.
The group with z can also contain other active rays perpendicular
to h. Its position in the circular order is treated just like
a singleton. By [051n §4](051n-winding-number.md) the residues
of the seven groups modulo 90° are strictly ordered.

The case of 051p §1 here is p = 2. Write R for a planar quarter
turn, E = (1,0), F = (C,S) with C = cos δ, S = sin δ and
0 < δ < 90°. The primary rays and the five bases are

    Xᵢ = (Rⁱ E, Aᵢ),         Yⱼ = (Rʲ F, Bⱼ),

    (Xᵢ, Iᵢ, Yᵢ₊₂)      i = 0,1,
    (Xᵢ, Yᵢ₊₁, Oᵢ)      i = 2,3,0.

Indices on X and Y are read modulo four. Between X and Y the
residues occur in the order I₀,I₁. Between Y and X the order
is O₂,O₃,O₀. Consecutive rays in either list are perpendicular
unless one of them is z, since the cycle must use their slots
and the other groups are singletons.

Put

    D = C/S,      d = D²,         W = S² = 1/(1+d),        L = C²,
    A₀ = A,       A₁ = D B A,     A₂ = B A,       A₃ = G A,
    B₀ = S/(G A), B₁ = S/A,      B₂ = C/A,       B₃ = S/(B A).

These heights follow by taking the dot products in the five bases.
The strict residue orders give

    B > G > 1,         DB > 1.

Indeed in 051p (2) the tangent of the outer residue is
(1+1/Aᵢ²)/D, increasing as Aᵢ decreases. The tangent of the
inner residue is 1/(D(1+1/Aᵢ²)), increasing as Aᵢ increases.

The following variables avoid square roots in most tests.

    t = 1/B,       x = DG,          y = DB/G,     f = xy = d/t,
    a = A²,        P = B a,         0 < t < 1,    x,y > √d.

Reflection reverses the positive sense of rotation and exchanges
the two groups by X′ᵢ = Y₃₋ᵢ, Y′ⱼ = X₃₋ⱼ. This exchanges I₀ with
I₁ and O₀ with O₂. It fixes O₃. It exchanges x,y and replaces
P by W/P, since A′ = S/(B A).

Write K > 1 for the solution of K−1/K = D. By 051p (3),

    O₂ ⟂ O₃  iff  B/G = K,      O₃ ⟂ O₀  iff  G = K,
    I₀ ⟂ I₁  iff  d B² = B+1.

We have three cases after reflection.

| Case | z | Restrictions |
|:---|:---|:---|
| Inner | I₀ | G = B/G = K, so x = y = 1/t−1 and d = t x² |
| End | O₀ | d = t(1+t), y² = d(y+1) and x = (1+t)/y |
| Middle | O₃ | d = t(1+t), y = (1+t)/x, and we take P² ≤ W |

**An extra pair in the middle case.** If x ≠ y, x² ≠ d(x+1)
and y² ≠ d(y+1), the count of 21 increases to **23**.
Indeed neither outer contact at z can use z itself. Each must
use another neighbour of h in the same slot as z. These two
neighbours differ. From 051p (2), the negative dot products of
the planar slope of z with the slopes of O₂ and O₀ are respectively

    ((B/G)−(G/B))/D,        (G−1/G)/D.

They are unequal when x ≠ y. Thus different multiples of the
slope of z are needed to bring the dot products to −1. Each such
ray must belong to a basis. It is an active ray outside the
untouched bases, so that basis uses its unique horizontal neighbour
h. The two rays in the same slot require **different** binary
pairs, and neither pair contains z.

## 2. Selecting h and testing two lines

Always put v at zero and select h. In each primary group select
the horizontal leaving one of the two lines available for active
rays. Write ij for the choice activating the lines of RⁱE and
RʲF. The following sets of roots meet each untouched basis exactly
once and avoid z in the cases indicated. We use 051p §3 to try
to extend them.

| Name | Lines | Roots | Cases used |
|:---|:---|:---|:---|
| R3 | 01 | X₀,Y₃,O₃ | Inner, End |
| R4 | 00 | X₀,X₂,Y₀,I₁ | All |
| R5 | 11 | X₃,Y₁,Y₃,I₀ | End, Middle |
| R6 | 10 | X₁,Y₀,I₀,O₂,O₀ | Middle |
| R7 | 10 | X₃,Y₂,I₁,O₂,O₀ | Inner, Middle |
| R8 | 10 | X₁,Y₀,Y₂,O₂,O₀ | Inner |
| R9 | 00 | X₀,Y₀,I₁,O₂ | Middle |
| RA | 00 | X₂,Y₀,Y₂,I₁,O₀ | Middle |
| RB | 11 | X₃,Y₃,I₀,O₀ | Middle |
| RC | 11 | X₁,X₃,Y₁,I₀,O₂ | Middle |
| RD | 00 | X₀,X₂,I₁,O₃ | End |
| RE | 11 | X₁,X₃,I₀,O₂,O₀ | Middle |

Every choice must lead to a conflict. Orient the two active
lines to have positive mutual dot product. Every root in a row
has components of the same sign on those two lines. Indeed
choose the first direction RⁱE, and the second RʲF except that
for 01 take R³F. For the off-line roots occurring in the table
the signs from 051p (2) are

| Lines | Positive | Negative |
|:---|:---|:---|
| 00 | O₂ | I₁,O₃,O₀ |
| 01 | | O₃ |
| 10 | I₀,O₂ | I₁,O₀ |
| 11 | I₀,O₂ | O₀ |

Projection preserves sign. Within any row the off-line roots of
the same sign have positive mutual dot products as well, directly
from the formulas. In particular a conflict comes from two
distinct roots.

Take two paths leading to a conflict with fewest total projection
steps m. The m binary pairs are distinct and none contains a
selected root, by [051q §2](051q-five-neighbours.md). To recall
why, lengths strictly decrease along either path after dropping
identity steps. A shared pair across paths gives opposite options,
so it would already give a conflict. In case both are the final
options, the last projection can be omitted. Likewise, reaching a
root shortens a path, and reaching its opposite means the preceding
slope already conflicts with the root.

There are only four untouched rays on the two active lines.
At least two are prescribed in every row. Thus the m pairs
need at least 2m−2 further rays besides the 21 of §1, or 23
when the extra pair is required there. In R4 and R5 separately
they need at least 2m−1 each, and these two rows use **disjoint
lines**. Consequently

    m ≤ 6 in every row,      m(R4)+m(R5) ≤ 6 when both are used.

Both bounds become 5 in the 23-ray case.

### Recovering all the pairs of a conflict

Let r,s be the initial slopes. Write the two paths as one ordered
list of projections, using the path from r followed by the reverse
of the path from s. The two paths give a conflict if and only if

    (Πₘ ... Π₁ r) · s = −1,                                      (1)

where Πᵢ projects on the indicated line. This uses symmetry
of each projection. The lines alternate. Adjacent repeated
lines on one path would give an identity step, and if the
paths end on the same line the last step can be dropped.
For the same reason the first projection cannot be on the line
of r, or the last on the line of s.

At **each** step we can now recover the pair. Project r through
the list up to that step and call the result b. The required
pair is

    b,     b* = −b/|b|².

Indeed this is immediate on the part coming from r. On the other
part the forward and backward projections through the given
step lie on the same line and have dot product −1 by (1) and
idempotence. Thus they are opposite options. This proves the
claim independently of where the paths meet.

## 3. Equations of the first three choices

R3 uses E and R³F with dot product S. Its only negative root
is O₃. As in 051p §5, take its components on the two lines and
use (1). For m = 2k+e with e = 0 or 1, the negative dot products
for X₀ and Y₃ against O₃ respectively are

    Wᵏ (x + y Wᵉ/P)/d,           Wᵏ (y + x P Wᵉ⁻¹)/d.

Thus one of

    (d−x Wᵏ) P = y Wᵏ⁺ᵉ,        (d−y Wᵏ) W¹⁻ᵉ = x Wᵏ P          (2)

must hold. For example the magnitude of the component of O₃
on E is (G A+1/(G A))/D. Against X₀ this gives
(x+y/P)/d directly. Projecting via the other line gives the
odd entry, and two more projections multiply by W.

R4 uses E and F with dot product C. Its negative roots are
X₂ and I₁. The following list is obtained in the same way.

| Pair | Equation | Projection count |
|:---|:---|:---|
| X₀,X₂ | P = Lᵏ | 0 if k = 0, else 2k−1 |
| X₀,I₁ | (1−f Lᵏ)P = Lᵏ⁺ᵉ | 2k+e |
| Y₀,I₁ | W(1−tx Lᵏ) = x P Lᵏ⁺ᵉ | 2k+e |
| Y₀,X₂ | tx = 1 | 0 |

For instance multiply all slopes by A. The component magnitudes
of I₁ on E,F become dP+t and C(P/W+t), respectively. The scaled
dot product must be −a. In the last row the direct product
magnitude before scaling is tx = D/(B/G). Additional pairs of
turns give factors L. In the Inner case tx = 1−t < 1.
Otherwise D < √2 and L < 2/3 so even one such factor makes
the product less than one.

R5 is the reflection of R4. Use the same table with x,y
interchanged and P replaced by W/P.

## 4. Bounding the domain

### Inner case

Here t < 3/5 since d > t² gives (1−t)² > t³. We show t > 1/10.
Suppose otherwise. Then

    t < W = t/(1−t+t²) < 10t/9,       L > 8/9.

In R4 the second row is impossible as f ≥ 81 and k ≤ 3.
The last row is impossible too. Thus P is either Lʲ with
0 ≤ j ≤ 3, or

    P = W t (1−(1−t)Lᵏ) / ((1−t)Lᵏ⁺ᵉ).                          (3)

Here k+e ≤ 3 and 1−(1−t)Lᵏ ≤ t+3W, so (3) is less than
8t³. For k ≥ 1 it exceeds 2t³, using
1−(1−t)Lᵏ ≥ t+(1−t)W.

Since x = y, equations (2) give, with k ≥ 1,

    P = Wᵏ⁺ᵉ/(1−t−Wᵏ)      or      P = W¹⁻ᵉ⁻ᵏ (1−t−Wᵏ).        (4)

The second possibility exceeds one except at k = 1, e = 0.
Then P = L−t is strictly between L³ and L². Indeed WL < t
from the formula for W, while WL(1+L) > t. Thus this cannot
match R4.

The first possibility in (4) is less than 1/5, and exceeds
t² when k+e ≤ 2. Thus k+e = 3 is required. Then it is less
than 2t³ since (10/9)³/(9/10−1/9) < 2. It also exceeds both
values of (3) with k = 0. For the larger value, the ratio
exceeds W² L / t² > 1, using

    (1−t+t²)³ ≤ (1−9t/10)³ < (1−t)².

This contradiction proves the claim.

### End and Middle cases

In both cases d = t(1+t), and we show t > 1/5. For End this
follows from (2). If t ≤ 1/5 then d ≤ 6/25 and W ≥ 25/31,
so W³ > √d. Both x,y are greater than √d. The left sides
in (2) are therefore negative.

For Middle we need R6 and its reflection R7. In R6 only O₀ is
negative. With u = RE and w = F the following table gives all
products in (1) with the minus sign moved to the left. For the
first two roots multiply each entry by Wᵏ, taking the first
column for m = 2k and the second for m = 2k+1.

| Root | Even | Odd |
|:---|:---|:---|
| X₁ | 1/f + 1/(d P) | 1/f + W/(d P) |
| Y₀ | x/d + P/(y W) | x/d + P/y |

For I₀ and O₂ the direct products are respectively 2+1/a
and P+(P+B+t+1/P)/d, both greater than one since d < 2.
For projections use the first and last lines of the word as
column indices. Multiply by Wᵏ, with m = 2k+1 in columns uu,ww
and m = 2k+2 in columns uw,wu.

| Root | uu | ww | uw | wu |
|:---|:---|:---|:---|:---|
| I₀ | a+2+1/a | 1+W/a | a+1+W+W/a | W(1+1/a) |
| O₂ | (P+B+t+1/P)/d | (P/W+B+t+W/P)/d | (P+WB+t+W/P)/d | (P+B+Wt+W/P)/d |

These follow by taking components. For instance O₀ has
component magnitudes (A+1/A)/D and (A+W/A)/C. The corresponding
components of I₀ are D(A+1/A) and C/A.

If t ≤ 1/5 then P ≤ 1 by the reflection choice. The four rows
for projected products, also including the two direct comparisons
with primary roots, have lower bounds respectively

    W³/(d P),       W³/√d,       W³/a,       W³ B/d.

All exceed one since W ≥ 25/31. Thus t > 1/5.

Now √d < x,y < √d/t, so 2/5 < x,y < 5/2. In Middle we also
have **P > 1/400**. Otherwise use the same tables for R7, writing
P′ = W/P ≥ 400/3 and a′ = t P′ ≥ 80/3. Here 1/3 < W ≤ 25/31.
The X₁ row in the reflected table is at most
5/6+1/((6/25)(400/3)) < 1. The Y₀ row is at least
W³ P′/(5/2) > 1. The O₂ row with projections is at least
W² P′/d > 1. In the I₀ row uu,uw give at least W² a′ > 1.
Column ww with k = 0 gives more than one. Its other entries
and column wu give at most W(1+1/a′) < 1. Thus R7 has no
possible conflict, proving the bound.

## 5. The interval check

Run with a C++20 compiler supporting signed 128-bit integers
and assertions enabled.

    g++ -std=c++20 -O3 apart.cpp -o /tmp/ks-apart
    /tmp/ks-apart

[apart.cpp](apart.cpp) bisects the following closed intervals
simultaneously. In the first two cases use P = H/J and run both
(H,J) = (h₀,1) and (1,h₀) with h₀ in [0,1]. These are just
homogeneous coordinates for testing §3.

| Case | t | Other variables | Boxes tested | Last depth |
|:---|:---|:---|---:|---:|
| Inner | [1/10,3/5] | h₀ | 43,026 | 15 |
| End | [1/5,1] | h₀ | 2,938 | 16 |
| Middle | [1/5,1] | x in [2/5,5/2], P in [1/400,1] | 130,697 | 18 |

Each box is tested against the restrictions of §1 and R3–R5
as applicable. In the Middle case add the minimum possible
projection counts in R4 and R5. The program uses the 23-ray
count only when all three inequalities in §1 are certified.
It can postpone further checks on wide boxes. For example
it always subdivides again before dividing by h₀ if the box
still contains h₀ = 0.

For the other rows test (1) directly. Represent a slope (b,c)
by (A b, D A c), using dot product with diagonal metric (1,1/d).
Then the right side is −a. In the order of the program the
vectors from 051p (2) are

    X₀,…,X₃    (1,0), (0,t), (−t,0), (0,−d/x),
    Y₀,…,Y₃    (x a,x a), (−a,d a), (−a,−a), (P,−d P),
    I₀,I₁      (−a,d(a+1)), (−d P−t,−d P),
    O₂,O₃,O₀   (P,P+t), (−(x a/d+1/x),x a), (−a,−a−1).

The X lines are (1,0),(0,1) and the Y lines (1,1),(1,−d).
Overall signs of the lines do not matter. Use all unordered
pairs of roots. Try their direct comparison and both alternating
projection words up to the cap, skipping redundant first or last
projections as explained after (1).

### Where the extra ray count is used

At 122 Middle boxes the program uses the following final test.
The two pairs at h missing z are required, so at most nine new
primary rays are available. The only possible conflicts left
in the following rows, if any, are

* R5, from X₃ to I₀ with lines Y odd, X odd, Y odd.
* R7, from Y₂ to O₂ with lines X odd, Y even.

Recover the five pairs by §2. To do this in scaled coordinates
project the previous vector b onto the line of u and take

    (b·u)/(u·u) u,      −a/(b·u) u.

The test checks that all ten vectors are distinct from each other
and from the first eight vectors in the display. They are on
primary lines, so none can be a third member I or O, or an active
ray perpendicular to h. Thus they cost ten new rays, one too many.

All intervals have endpoints on the grid of pitch 10⁻¹⁰.
Products and reciprocals are rounded outwards by integer division,
with square roots by integer bisection. Equality is allowed
whenever the intervals overlap. The arithmetic checks all stored
endpoint magnitudes below 10¹⁸ in grid units, so sums fit in
signed 64 bits and products fit in signed 128 bits. The program
asserts the counts and stops with an error on any box requiring
depth 30. All boxes are excluded. This completes the proof.
