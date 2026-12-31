# Thirty-eight contacts for eleven real bases

**Theorem, computer-assisted.** An uncolourable family of real
rays in dimension three with exactly eleven geometric bases
requires **at least 38 contacts**. A contact is a pair of disjoint
bases containing perpendicular rays across them. Impose every
orthogonality and every base.

If there are just 38 contacts, the eleven bases are disjoint.
At most **one ray** in their union has only one extra neighbour.
Every other ray in the union has at least two. A ray with two must
have them in opposite quarters between its mates, except possibly
at a single ray when every ray has at least two. A ray with three
must use both quarters.

Here we prove the disjoint case. For sharing see
[057y](057y-thirty-nine-with-sharing.md) including its §4 through
four centres and [056p](../base-types/056p-eleven-bases-through-twenty-eight.md)
for fewer covered rays. Uncovered rays may always be restored
at zero. A colouring selects one ray per base with no two selected
rays perpendicular. This result is independent of ray-criticality.
The minimum order remains open.

The key is a **lens estimate** on the sphere. The fourth harmonic
strongly favours missing pairs of bases that nearly agree. But
such pairs give correlated errors under a single uniform pole.
A lens around each body diagonal lets us charge that overlap
using only the local angular information at each individual ray.
This recovers a uniform cost of two per missing pair in harmonic
units. The same argument applies to other sizes and multiplicities
when the events admit suitable local bounds.

## 1. Four caps per base

For an orthogonal transition matrix R write

    J(R) = (35 Σ Rᵢⱼ⁴−63)/8,   D = 21/4,
    g(R) = D−J(R) = 35(3−Σ Rᵢⱼ⁴)/8.

Take a uniform pole p. For a base A let K(A) be the event that
p is within angle ρ of a body diagonal of A, with sin ρ = 13/80.
These are the four unoriented directions with all three coordinate
moduli equal. The caps are disjoint even projectively.

**Lens lemma.** For any A,B with transition matrix R,

    85 Pr(K(A) and K(B)) ≥ (2−g(R))₊.                            (1)

Suppose g < 2. In each row some squared entry exceeds 1/2.
Otherwise the contribution of that row to Σ Rᵢⱼ²(1−Rᵢⱼ²)
is at least 1/2, giving g ≥ 35/16. The three large entries are
in distinct columns. Make them positive and diagonal by signed
permutations, preserving the cap sets. This gives a rotation
since its trace exceeds one. Write T for the angle, c = cos T
and s = sin T, so c > 1/2.

We claim

    g ≥ (35/2) s² c².                                            (2)

Let aᵢ be the squared coordinates of the rotation axis, and
H = 1−Σ aᵢ². The diagonal entries are c+(1−c)aᵢ.
Expanding the fourth powers, using Σ aᵢᵏ ≤ 1 for k ≥ 3 and
retaining the second-order correction, gives their sum at most

    1+2c⁴ − 6c²(1−c)² H.

The sum of the off-diagonal squares is 2s²+(1−c)²H and each
is at most s² by the diagonal bound. Thus the sum of all fourth
powers is at most 1+2c⁴+2s⁴ since 6c² ≥ s². This gives (2).
Put z = sin(T/2). Then z < 1/5, since otherwise
1/4 < c² ≤ (23/25)² and (2) gives g > 2.

Pair each body diagonal d with Rd, using representatives with
positive inner product. Write 2h for the angle between them.
Then sin h ≤ z and the mean of sin² h over the four pairs is
2z²/3 by the tight frame identity for the diagonals.

The overlap of two ordinary spherical caps of radius ρ with
centres 2h apart has area at least

    2 sin²ρ cos h Φ(cot ρ tan h),
    Φ(t) = 2 ∫ₜ¹ √(1−v²) dv       for 0 ≤ t ≤ 1, zero for t ≥ 1.

Indeed take coordinates (x,y) on the orthogonal projection to
the tangent plane at the midpoint, x along the projected centres.
In the half-plane x ≥ 0 the lens is given by

    (x+cos ρ sin h)² + y² cos²h ≤ sin²ρ cos²h.

This follows from √(1−x²−y²) cos h ≥ cos ρ + x sin h.
Integrating the two halves gives the displayed projected area,
which bounds the spherical area below.

Write C = √(1−z²). Replace cos h by C below, and tan h in
the argument by its upper bound sin h / C. The function Φ is
convex and nonincreasing. Jensen's inequality, then the
root-mean-square bound on the mean of sin h, give

    Pr(K(A) and K(B)) ≥ (4 sin²ρ C / π) Φ(u),
    u = √(2/3) cot ρ z/C.

Here the four lenses are disjoint and the total projective area
is 2π. For u ≤ 1 we have Φ(u) ≥ (4/3)√((1−u)³(1+u)) by bounding
√(1+v) below in the integral. The function `lenses` in
[lens_samples.py](lens_samples.py) verifies (1) with these bounds
and g ≥ 70 z²(1−z²)(1−2z²)², on 2000 intervals of width 1/10000
in z. This finishes the lemma.

## 2. Charging a correlated pair of errors

From now on take eleven disjoint bases covering 33 rays with
no further orthogonal triple on the covered rays. Each contact
has just one perpendicular pair by orthogonality of rows of R.
Call the other endpoint of such a pair a mark. At a ray x in A,
let m be the number of marks. Let d(A) = Σₓ∈A m, the number of
bases contacting A. Write N for the number of contacts and
U = 55−N for the number of missing pairs.

Take strengths |p·x|. Let Wₓ be the event that x wins A but
some stronger mark wins its own base. Put

    W(A) = union of Wₓ over x in A,
    Eₓ = K(A) and x wins A and Wₓ fails.

Ignore ties of measure zero. Some W(A) holds since the winners
cannot be a colouring. If k of the W(A) hold, they include at
most 10(k−1) missing pairs. Put μ = 498. Since 85μ ≤ 10⁶/10,
taking expectations gives

    10⁶ ≤ Σₓ 10⁶ Pr(Wₓ)
          − 85μ Σ_missing Pr(W(A) and W(B)).

In each intersection replace W by K at cost at most the sum of
the six probabilities Pr(Eₓ) for its two bases. By (1),

    10⁶ ≤ Σₓ [10⁶ Pr(Wₓ)+85μ (10−d(A)) Pr(Eₓ)]
          − μ Σ_missing (2−g)₊.

Use (6−m)₊ instead of 10−d(A) at x. The increase needed in the
coefficient is at most the sum of (2−m)₊ at the two mates of x.
By symmetry Pr(Eₓ) ≤ Pr(K(A))/3 = 4(1−cos ρ)/3. Allowing for
both mates this costs at most 1510 per unit of (2−m)₊. Thus with

    Cₓ = 10⁶ Pr(Wₓ) + 85μ (6−m)₊ Pr(Eₓ) + 1510 (2−m)₊

we have

    10⁶ ≤ Σₓ Cₓ − μ Σ_missing (2−g)₊.                            (3)

## 3. Turn rewards and contact prices

Use the angles α,β of [057x §1](057x-thirty-seven-without-sharing.md)
for a contact. The angle α at x with mark y is from y to the
nearer mate of x, and β is the analogous angle at y. Put
X = cos²(2α) and Y = cos²(2β). At this end of the contact use

    M(X,Y) = μ (−77+105(X+Y)+35XY)/64
                + Σ_{i>j} cᵢⱼ (XⁱYʲ−YⁱXʲ).

Here are the coefficients in increasing order of j from zero
through i−1.

| i | j = 0 | j = 1 | j = 2 | j = 3 |
|---:|---:|---:|---:|---:|
| 1 | 1222 | | | |
| 2 | 5208 | −35176 | | |
| 3 | −13699 | 91308 | −100000 | |
| 4 | 10293 | −49100 | 5810 | 100000 |

The two prices sum to μJ on the contact. At a turn y–x–z
between two marks of x use B as in §1 of 057x with two changes.
Use the weight w(s) = (10−21s)₊ at s = |y·z|, and use
(g(R)−2)₊ in place of D−J(R). In detail, let t,u be the
tangents of the opposite folded angles at z,y. Use zero unless
s < tu and w(s) > 0. Otherwise put

    l = √((1+t²)(1+u²)),
    (b₊,c₊) = (tu−s,1−stu)/l,     (b₋,c₋) = (u−st,t−su)/l,
    B = min over ε = ±1 of
         (g(Rε)−2)₊ w(s)/(w(s)+w(bε)+w(cε)),

using the two transition matrices Rε of
[057u §1](057u-exceptional-permutation.md). By that note all
chosen turns supplied by a given missing pair together have
Σ B ≤ (g−2)₊. Indeed their entries are distinct by uniqueness
of the common normal, and all contributing entries lie on the
same exceptional permutation. The two other weights in the
denominator correspond to its other two entries. There are no
orthogonal marks at x by the full-triple assumption.

Set Sₓ = Cₓ + Σ M − μ Σ B using any subset of the turns at x.
The sum of J over unordered pairs of distinct bases is at least
−11D/2 by the fourth harmonic of
[040b](040b-turns-and-the-fourth-harmonic.md). Consequently (3)
gives

    10⁶ ≤ Σₓ Sₓ + μ (11D/2 + U(D−2)).                            (4)

Indeed the charge g from the harmonic and (2−g)₊ from the lenses
together pay for two plus the turn rewards at each missing pair.

**Local bound.** With the choices below,

    Sₓ ≤ 27735 + 5130(m−2).                                     (5)

Summing with Σ m = 2N gives

    10⁶ ≤ 999807.75 + 8641.5 (N−37).

Thus N ≥ 38. At equality the available margin is 8449.25.
The table in §5 saves at least 9942 when m = 0, and 4260 when
m = 1, including the 1510 terms in Cₓ. With all marks in one
quarter it saves 7287 at m = 2 and 9160 at m = 3. This gives
the stated restrictions.

## 4. Bounding the missed part of a cap

Fix x. Write t = |p·x|. In Eₓ,

    1/√3 ≤ t ≤ cos ρ /√3 + √(2/3) sin ρ < 1/√2.

Use the projective angle of the projection of p to the mate plane.
This angle is uniform on [0,π), independent of uniform t on
[0,1] and the two equiprobable signs of p·x once the projection
is oriented. Work in a quarter of length q = π/2 between the mates
and call the angular position θ. Put v = t/√(1−t²). To win A
and belong to K(A) requires

    H ≤ θ ≤ q−H,    H ≥ h = arccos v,
    √2 cos(θ−q/2) ≥ (√3 cos ρ−t)/√(1−t²).

Take H as large as these conditions allow, with H = q/2 when
the interval is empty. Equivalently intersect the interval
[h,q−h] with the last cosine condition.

Around any mark at a in the quarter, an interval on each side
of a can be removed from this set when bounding Eₓ. On either
side, one sign of p·x guarantees at least radius r, the other at
least radius s, where

    r = arccos(1/√(2(1−t²))),
    s = largest u in [0,h] with √2 cos u − sin u ≥ v.

In particular 0 ≤ r ≤ s. Up to radius r the mark has strength
at least 1/√2 and hence wins automatically. To see the other
guarantee, take u = |θ−a| ≤ h. In units of √(1−t²) the mark has
strength cos u ≥ v. Its two mates have strengths, for one choice
of sign of p·x,

    |v cos β − sin u sin β|,     v sin β + sin u cos β.

The first is at most v since sin u ≤ v. The second is at most
(v+sin u)/√2 by β ≤ π/4. This proves the radius s claim. It also
gives s ≥ r, since at r the norm of the two remaining components
is cos r.

For a gap [a,b] between consecutive marks, the uncovered angular
length for radii d,e on the two facing sides is bounded by

    G(a,b,d,e) = [min(q−H,b−e) − max(H,a+d)]₊.

Averaging over the two signs gives at most

    (G(a,b,r,r)+G(a,b,s,s))/2.                                  (6)

Indeed pairing large with large maximises a sum of two positive
parts of sums. This follows by convexity since the two sums have
fixed total and this pairing maximises their difference. An
initial gap ending at a has length at most [min(a−d,q−H)−H]₊,
averaged over d = r,s. Reflect for a final gap, or take q−2H in
a quarter without marks. Add the lengths of the gaps, divide
by π and integrate over t to bound Pr(Eₓ).

## 5. Checking (5)

Run the following from this directory. The checker uses C++17
with 128-bit integer intermediates in the cap cost calculation.

```sh
g++ -std=c++17 -O3 lens.cpp -o /tmp/ks-lens
python3 -B lens_samples.py | /tmp/ks-lens
```

The samples use [turn_samples.py](turn_samples.py) at pitch
p = π/(4n) with n = 2048. The local checker
[lens.cpp](lens.cpp) uses units of 1/2²⁷ with directed integer
arithmetic. It bounds 10⁶ Pr(Wₓ) by exactly the method of
057x §§2–4. In a quarter with successive gaps gᵢ use

    10⁶ (Σ f(gᵢ)−1/3),      f(g) = 2 asin(sin(g/2)/√2)/π.

In two cases with both quarters occupied use also the triangular
subtractions of 057x §3 at every mark, with the same lower bounds
on boxes as in 057x §5.

* At m = 2 use the one turn. Test both dot product moduli.
* At m = 3 use the two turns from the singleton quarter to the
  other two marks. Optimise the opposite angles of the two marks
  separately.

Here are the upper bounds on Sₓ **before** adding 1510(2−m)₊.
For all other cases use only the gap sums without turns or
triangular subtractions.

| m | All splits except the two special cases | Both quarters occupied, m = 2 or 3 |
|---:|---:|---:|
| 0 | 4513 | |
| 1 | 16835 | |
| 2 | 20448 | 27735 |
| 3 | 23705 | 32865 |
| 4 | 37693 | |
| 5 | 41423 | |
| 6 | 45153 | |
| 7 | 48605 | |
| 8 | 52058 | |
| 9 | 55510 | |
| 10 | 58962 | |

The two special cases use 8151473 and 406427 angular boxes
respectively and 38636287 opposite-angle intervals at m = 3.
Their smallest widths are 2p and 8p.

### Gap tables for (6)

The samples subdivide the t interval of §4 into 8192 equal parts.
On each part give lower bounds on H,r,s, rounded down to
multiples of p. Use the upper endpoint of t to bound v above
and r below. In the last cosine constraint bound the numerator
below and denominator above. All angle inversions use comparisons
on the directed trigonometric table. Thus (6) remains an upper
bound. The function `make_gap_table` adds the lengths over all
t intervals, in units of p, counting both signs. With a fixed
left endpoint the function G of the right endpoint has just two
slope changes. Enter these in a difference array and take two
prefix sums. The factor converting angular counts to probability
is the t interval width divided by 8n, including the average over
signs. Multiply by 85μ(6−m)₊ in `charge`.

### Contact tables

Make a table of upper bounds on M on each pitch box in α,β.
Round both angles to adjacent grid points with their means
preserved, independently. For a pure second derivative of M a
bound on its absolute value is

    B₀ = 8 (3μ + Σ (i+j)|cᵢⱼ|).

Indeed the second derivative of cos²ⁱ(2α) has modulus at most
8i by the nonnegative cosine expansion and evaluation at zero.
Thus the largest corner value plus B₀ p²/4 suffices. Use
2²⁷ p² < 20. At each α cell keep the maximum over all β cells
as an upper allowance, and record its difference from the table
value as a nonnegative deduction. At m = 3 take the allowance
for each mark in the double quarter. Subtract the deductions
jointly with the turn and triangle costs. On coarser dyadic
boxes use minima of these deductions. The other tables use
maxima for upper bounds, as in 057x.

### Rounding the remaining sums

For a single mark in a quarter in a special case, use monotonicity
of f(a)+f(q−a) up to q/2. For two marks at u and q−v in the
same quarter, take the best valid corner of the pitch box in
u,v for the gap sum. Add 4 units of 1/2²⁷ before scaling by
10⁶. Indeed one can round u,v to the corners preserving means
and u+v ≤ q by using opposite uniform roundings. The three gaps
move by at most p,p,2p, and f″ ≥ −1/15. Enlarge each gap to the
extreme ends of its pitch boxes for (6).

In all other cases use a recurrence over successive rounded mark
positions in each quarter. At each position take the maximum
over earlier positions, allowing ties, adding the contact
allowance and both gap costs. Include the initial and final
gaps. Take the larger contact allowance of the incident pitch
cells and widen each gap by one pitch per variable endpoint in
(6). Round all marks with a common uniform variable preserving
order and means. Every gap then has rounding variance at most
p²/4. There are at most eleven gaps per quarter, so adding
two units suffices by 11·20/120 < 2. At m ≥ 6 there is no
missed-cap cost in (5), and the same recurrence covers all
values through ten.
