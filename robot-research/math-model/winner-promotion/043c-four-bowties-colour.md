# Four bow-ties and three loose bases always colour

**Theorem.** Take 29 distinct real rays in dimension three. Suppose
their full list of orthogonal triples consists of four disjoint
bow-ties and three loose bases. Then the rays admit a Kochen–Specker
colouring, including the constraints from all perpendicular pairs.

This gives a direct averaging proof of the exclusion on
[line 7](../flat-data/flat11.txt). The conclusion was already proved
by graph search in [026g](../flat-winners/026g-no-four-bowties.md)
and its predecessors. The argument here uses no list of graphs or
degree profiles. Its numerical inputs are bounds on functions of
at most five angles.

The key is a conflict between two counts. Let E count perpendicular
pairs outside bases and b count those pairs between two centres.
After promoting centres when selecting winners, the spherical
average forces

    0 ≤ 46248(E−36) − 5782 − 44000 b.

The same estimate restricts the small degrees enough that counting
ends of private pairs gives

    5E ≤ 180 + 6b.

Together with E ≤ 38 the inequalities are incompatible. A single
set of angular prices works over the entire range of E.

This proof uses the geometric bound of
[040c](../turn-count/040c-tangent-turns.md), the promoted winner
rule of [043](043-promoting-the-centres.md) and the wing contact
count of [043b](043b-four-bowties-need-37.md). Its local angular
estimates below replace the local estimates of those notes.

## 1. Notation and elementary counts

Assume uncolourability. Write C for the four centres, W for the
sixteen wings and L for the nine loose rays. The private rays are
W and L. A centre lies in two bases and a private ray in one.
Call a perpendicular pair outside bases extra. At each ray x put

    m = number of extra neighbours,
    q = number of centres among these,
    k = m+q+[x in W].

Write mq as a two-digit type. We use

* **E ≤ 38** by the four-bow-tie price row of
  [021](../transversals/021-matching-extra-ends.md),
* k ≤ 4 at centres, k ≤ 5 at private rays and k(x)+k(y) ≤ 7
  on an extra pair, as in
  [031](../flat-continuation/031-endpoint-capacities.md).

Write M for the sum of m over centres, and t,u for the CW and CL
extra-pair counts respectively. Thus u = M−2b−t. Define

    p = Σ_W (m−2),          d = Σ_private (2−m)₊.

Two disjoint bases have at most one perpendicular contact, since
two such contacts would give a repeated ray or an orthogonal
square. Distinct rays have a unique common normal. A CW uses its
wing as the common normal to two centres. Those centres cannot be
orthogonal, since that would complete a base on the CW. Therefore

    t ≤ 6−b.                                                      (1)

There are at most three LL extras. Each CL uses two contacts
between the loose bases and the eight other bases, leaving at
most 24−2u for WL. The total m on L consequently satisfies

    2E−M−32−p ≤ 6 + u + (24−2u),
    p+t ≥ 2E−62−2b.                                               (2)

The number of disjoint base pairs without a contact is

    U = 51−E−M−b.

Indeed four pairs of bases share a centre. Each private-private
extra contributes one contact, a mixed extra two and a CC four.
These are all contacts between disjoint bases, since any
perpendicular pair belonging to a base has a private endpoint.

## 2. Winner selection and the angular inequality

Take a uniform direction on the sphere and compare absolute
projections. In selecting winners multiply the centre projections
by **1000/953**. Select each centre winning either of its bases,
then add the private winners of bases still uncovered. Every base
now has exactly one selected ray. Since a colouring is assumed
impossible, some extra pair has both ends selected.

Charge such a conflict to the weaker end after a new comparison,
now multiplying centre projections by **1.1**. Ties are null.
Write P(x) for 10⁷ times the probability that x wins some base and
loses a comparison to some extra neighbour. There is no selection
requirement in this upper bound. Necessarily Σ P(x) ≥ 10⁷.

Use the penalty D(x,y), harmonic contribution L(x) and turn
matching M(x) of 040c. They depend only on the geometry. Put

    C(x) = P(x) + 12096 Σᵧ D(x,y) + 2016 L(x) − 12096 M(x).

Multiplying the geometric inequality V + J/6 ≤ 8/9 of 040c by
12096 and using its path assignment and fourth harmonic gives

    10⁷ ≤ 10752 U + 58212 + Σₓ C(x),                             (3)

with 58212 = 2016·231/8. The argument allows arbitrary selection
and comparison weights satisfying the preceding winner sum.

Here are the new angular bounds, checked in §5. For private rays,

    C(x) ≤ A + B(m−2) + D q − 95000(2−m)₊,

where D without arguments denotes the coefficient in this table.

| Class | A | B | D |
|---|---:|---:|---:|
| W | 256800 | 28500 | 89850 |
| L | 295750 | 41050 | 93500 |

For centres the middle column bounds C(x). The last column also
includes the transfer from §3.

| Centre type | C(x) ≤ | Δ ≤ |
|---|---:|---:|
| 00 | 10584 | −532710 |
| 10 | 200000 | −301596 |
| 11 | 320000 | −272372 |
| 20 | 360000 | −99898 |
| 21 | 473900 | −76774 |
| 22 | 610000 | −31450 |
| 30 | 418200 | 0 |
| 31 | 541750 | 32774 |
| 40 | 469500 | 92998 |

## 3. What the average forces

The total private contribution to (3) is bounded by

    16·256800 + 9·295750 + 41050(2E−M−50) + 93500(M−2b)
      − 12550 p − 3650 t − 95000 d.

Using (2) to eliminate p leaves a positive coefficient of 8900
on t. Then use (1). Equivalently, substitute p = 2E−68−b and
t = 6−b together. Replace U by 51−E−M−b and use
M = Σ_C m, 2b = Σ_C q. For each centre put

    Δ = C(x) + 41698 m − 90776 q − 543294.

The result of (3) after subtraction of 10⁷ is

    0 ≤ F(E) + Σ_C Δ − 95000 d,
    F(E) = 46248(E−36) − 5782.                                   (4)

In particular F(E) ≤ 86714.

A 40 centre has four private extra neighbours, at most three loose,
since it meets at most one ray of each loose base. A wing hit by a
40 has k ≤ 3 and m,q ≥ 1, hence is 11. Such a wing identifies its
unique centre extra neighbour. If there are a centres of type 40,
then d ≥ a. Charging each a unit of d turns its gain into a loss
of 2002.

The only positive term left is 32774 at a 31. Even three such terms
and F cannot pay for any centre with m ≤ 1. Now every 31 requires
a 21 at the other end of its CC since k sums to at most seven.
Each such pair has total change at most **−44000**. A 22 requires
two 21s, a loss exceeding F. Two 21s adjacent to each other are
also too expensive. These groupings are disjoint since each 21
has just one CC. Finally a 20 costs more than F.

We have proved the following facts.

* All centres are 30 or 40 except for b disjoint 21–31 pairs.
  Hence M = 12+a−b.
* We have d = a, since a further unit costs more than F. All
  deficient private rays are the 11 wings just identified.
* Dropping the residual losses at 40s in (4) gives

      0 ≤ 46248(E−36) − 5782 − 44000 b.                          (5)

Thus E = 37 requires b = 0 and E = 38 requires b ≤ 1. All smaller
E are excluded.

## 4. Counting the high ends

Every centre has k ≥ 3. A private ray with k = 5 could have only
extra neighbours with k ≤ 2. These could only be loose rays,
since the only deficient wings are 11. Thus q = 0 at such a ray.
A 40 wing would need four loose neighbours, a 50 loose ray five,
both impossible. Hence k ≤ 4 everywhere. The private types left
are W in {11,20,21,30} and L in {20,21,22,30,31,40}.

Call an end of an extra pair between private rays high if its k
is four. The number H of high ends is at most E−M+b, the number
of those pairs, by the k sum bound. Count these ends separately.

* At W each 30 gives three high ends and each 21 gives one.
  The total is 3p+t+2a, since each 11 contributes −2 to 3p+t.
* Let h = Σ_L (m−2) = 2E−M−50−p and let r count loose 22s.
  At L the high ends total at least 2(h+u−9)−2r. Indeed each
  loose type supplies at least 2(m−2+q−1) ends, except 22
  which has none and requires the correction of two.
  A loose 22 uses the common normal of its two centre neighbours,
  so r ≤ 6−b−t by the same uniqueness as in (1).

Consequently

    E−M+b ≥ H
           ≥ 3p+t+2a + 2(h+u−9) − 2(6−b−t)
           = p+t+4E−130−2b+2a
           ≥ 6E−192−4b+2a,

using (2) in the last step. Since M = 12+a−b, this says

    5E + 3a ≤ 180 + 6b.                                          (6)

At E = 37 the left side is at least 185 and (5) permits only
180 on the right. At E = 38 it is at least 190 and (5) permits
at most 186. This proves the theorem.

## 5. Angular checks

The geometric estimate used in (3) is the three-variable matrix
inequality of [040c](../turn-count/040c-tangent-turns.md), together
with the fourth harmonic and the path assignment there. The new
calculations use
[sample_four.py](sample_four.py) and [check_four.cpp](check_four.cpp).

Write

    H(d,v) = d |cos v| / √(1+d²cos²v),
    Q(d,v) = max(H(d,v),H(d,v−π/2)).

Condition on the azimuth v about x. The absolute axial component
is uniform on [0,1]. Place the centre mate of W at angle zero.
At C take the two mate pairs at angles 0 and α, with 0 ≤ α ≤ π/4
by reflection. The thresholds for winning some base are

    W    max(H(1000/953,v), H(1,v−π/2)),
    L    Q(1,v),
    C    min(Q(.953,v), Q(.953,v−α)).

For a blocker at angle β the losing threshold is H(d,v−β) where
d = 1.1 at a private ray against a centre, d = 1/1.1 at a centre
against a private ray and one otherwise. P(x) is 10⁷ times the
azimuthal mean of the positive part of the maximum blocking
threshold minus the winning threshold. The other terms of C(x)
are exactly as in 040c with coefficients 12096 and 2016.

The checker bounds all local types with one to four blockers.
Use the box verification of §5 in 040c and rounding argument of
[043](043-promoting-the-centres.md). For completeness the following
are the corrections on a box of side δ = wπ/N, with N = 1024.

* For blockers the curvature bound in 043 holds since
  (1+3·1.1²)16/(25√5) < 4/3. Rounding independent marks to box
  endpoints preserving means costs at most δ²/6 in probability
  units by keeping the original maximising branch. Rounding
  the centre rotation adds at most δ²/(4π) by the two moving
  corners of the negative mate threshold.
* Use 2N azimuth samples per π. At W the two off-grid corners
  have slope drops at most (1+1000/953)/(1+1/2)^(3/2) < 6/5.
  Thus as in 043 the trapezoid correction is at most
  (1/36+1/40)(π/N)² in probability units.
* The smooth corrections for D and L(x) from 040c add at most
  (12096·8·3/8 + 2016·14·35/8)δ² in cost units. At centres
  keep the allowance ceil(150000 w/N) per mark with a possible
  branch switch or shifted cusp in its penalty. The matching
  uses lower bounds on the full box.

The first two corrections are multiplied by 10⁷. Apart from the
switch and cusp allowances the total is covered by

    ceil((32000000 w² + 6500000)/N²).

The directed samples use integer arithmetic throughout. A box
unresolved at the final grid causes a nonzero exit.

For m = 0 the only possible charge is the centre sharing term
2016·21/4 = 10584. Both private affine bounds are nonnegative
there. For m = 5 only L with q = 0 is possible. By the deletion
argument of §4 in
[040b](../turn-count/040b-turns-and-the-fourth-harmonic.md)
one can delete an ordinary blocker at a cost of at most 26240
in P(x). The four-blocker estimate used here is the sharper
365000 from the checker. The matching may ignore the extra
blocker, so the resulting cost is at most

    365000 + 26240 + 12096 + 2016·21/8 = 408628,

below the affine allowance 418900.

Run in this directory.

```sh
python3 -B ../turn-count/check_tangent_matrix.py
g++ -std=c++17 -O3 -march=native check_four.cpp -o /tmp/ks-four
python3 -B sample_four.py | /tmp/ks-four
```

All 26 local checks pass. The largest uses 2072977 boxes and
3558159 corner evaluations at a type 40 centre. The same checks
also pass with undefined-behaviour sanitization.
