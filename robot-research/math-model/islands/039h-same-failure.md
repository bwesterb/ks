# How often two perpendicular poles can miss the same basis

Let D be the open gap of one fixed real orthogonal basis in
dimension three. Thus the absolute values of all three basis
coordinates are below c = 1/√2. Use uniform probability σ
on the real projective plane. Draw p uniformly, then q uniformly
on the projective line p⊥.

**Theorem, computer-assisted constant.** For every measurable
subset A of D,

    Pr(p,q ∈ A) ≤ 0.154 σ(A).                                     (1)

The bound has to work after restricting to an arbitrary part
of the gap. Using the largest individual equatorial fraction
would allow 1/2, near the corners. The estimate here uses symmetry of the
**ordered pair** and works without any regularity of A.
It is used in [039g](039g-two-perpendicular-poles.md).

## 1. Splitting the contribution between the two ends

Choose a positive weight w on D. On a pair inside D give p
the charge

    C(p,q) = 2w(q)/(w(p)+w(q)).

Set the charge to zero off D × D. For pairs in A × A the
sum of the two charges is two, so reversal symmetry gives

    Pr(p,q ∈ A) = E[1_A(p)1_A(q) C(p,q)]
                ≤ ∫_A E[C(p,q) | p] dσ(p).

Thus it suffices to bound the equatorial mean charge at
almost every p in D by 0.154. The weight is larger at poles
whose equators spend more time in difficult parts of D. The
table was found by iteratively decreasing weights where the
largest sampled mean in the cell was small. The proof uses
only the resulting positive integers.

## 2. A table on one triangular sector

Permute coordinates and reflect signs to make the components
positive and decreasing. This preserves both D and uniform
equatorial measure. Put

    u = min |pᵢ|,         v = 1−2 max pᵢ²,
    p = (√((1−v)/2), √((1+v)/2−u²), u).

Then 0 ≤ v ≤ 1/3 and 4u²−1 ≤ v ≤ u². Use row ⌊96u⌋ and
column ⌊96v⌋ of [gap-charges.txt](gap-charges.txt), indexed
from zero. Each line starts with its row index. Zeros and
omitted cells are outside the interior of the parameter domain.
Grid lines and coordinates tied in absolute value have area
zero and can be ignored in either marginal of the random pair.

The [checker](equator.cpp) treats a whole cell at a time,
bisecting both sides together when needed. For a rectangle
at depth k the midpoint parameters have the form

    u₀ = (2i+1)/N,        v₀ = (2j+1)/N,        N = 2·96·2ᵏ.

The half-widths are 1/N. The three early exits for empty
interiors follow from the three upper or lower constraints
on v. Write p₀ for the unit vector calculated at the midpoint,
even if it lies slightly outside the ordered sector.

Then ‖p−p₀‖ ≤ 2.6/N. For example, on the line segment in
parameter space u ≤ 0.6 and each of the first two coordinates
is at least 0.45. Indeed in the ordered sector the first is
at least 1/√3 and the second is at least 1/2, since the largest
square is at most 1/2. Their squares vary along the segment by
at most (1/2)/N and (1/2+1.2)/N respectively. Differentiating
the square roots thus bounds the three coordinate changes
in units of 1/N by 0.56, 1.89 and 1. The Euclidean norm of
these bounds is less than 2.6.

## 3. Enclosing a moving equator

Write h = √(1−u₀²) and p₀ = (ah,bh,u₀). Thus a²+b² = 1.
Parametrize p₀⊥ by

    (b cos θ + a u₀ sin θ, −a cos θ + b u₀ sin θ, −h sin θ)

for 0 ≤ θ ≤ π, using absolute coordinates in the table.
A rotation by the angle between p₀ and p maps this equator
to p⊥, moving every point by chordal distance at most
‖p−p₀‖. Split the semicircle into m equal intervals, where
m = 512·2^min(k,8). Replacing an angle by the midpoint of
its interval costs at most π/(2m) < 11/(7m) in chordal
distance. These two errors also bound the changes in the
smallest and largest absolute coordinates.

Use scale U = 2²⁶ for coordinates. The checker uses floors
for h,a,b and then for au₀,bu₀, all computed at the midpoint.
Errors are below 1 unit on the first three and 2 on the last
two. Sines and cosines are within 2 units, by interval
bisection of angles using the half-angle identity on a finer
scale 2⁶⁰. Products use factors of magnitude at most one.
Including truncation, errors in the three coordinates due to
this arithmetic are at most 8 units. Thus a safe error is

    e = ⌊13U/(5N)⌋ + ⌊11U/(7m)⌋ + 14

in units of 1/U. If the computed maximum absolute coordinate
is at least 47453133+e units, the actual point is outside D.
Otherwise bound the weight of the moving equatorial point
by the largest weight in the rectangle of possible table
indices obtained by varying the computed minimum and maximum
by e units each, intersecting with v ≥ 0. This only increases
the charge. The program rounds each charge **up** to multiples
of 2⁻²⁰ and bounds their mean over the m equal angle intervals.
No independence of coordinate errors is assumed.

## 4. Replay

From this directory run

    g++ -O3 -std=c++20 equator.cpp -o /tmp/ks-equator
    /tmp/ks-equator < gap-charges.txt

The successful run visits the following numbers of rectangles
at depths zero through ten, including those subsequently split.

    545 2035 6361 21701 75720 156164 43111 2025 1027 439 0

This covers 5,020,689,920 angular intervals in all. The deepest
visited rectangle has depth nine. A square root estimate is
always corrected by exact integer comparisons. The largest
products in the fine half-angle table use fewer than 123 bits
and are taken in signed 128-bit arithmetic. The coordinate
products outside square roots use signed 64-bit arithmetic.
GCC and a separate Clang build with undefined-behaviour checks
gave identical totals.
