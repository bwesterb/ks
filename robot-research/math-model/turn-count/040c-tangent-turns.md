# More extra pairs from the tangent of an angle

**Theorem.** Take an uncolourable family of 29 or 30 distinct real
rays in dimension three with exactly eleven orthogonal triples.
Count every perpendicular pair and every triple. Assume every ray
is in one or two triples and that each ray in two triples has at
most one such ray among its mates. Call rays in two triples centres.
Write s for the number of triples with two centres, w for the number
of centres and E for the number of orthogonal pairs outside the
triples. Then

| Rays | w | s | Necessary E |
|---:|---:|---:|---:|
| 29 | 4 | 0 | **≥ 36** |
| 29 | 4 | 1 | **≥ 35** |
| 29 | 4 | 2 | **≥ 34** |
| 30 | 3 | 0 | **≥ 35** |
| 30 | 3 | 1 | **≥ 34** |

This strengthens all five estimates of
[040b](040b-turns-and-the-fourth-harmonic.md).
For instance on [line 6](../flat-data/flat11.txt) the only possible
values are now 35 and 36 using
[031f](../flat-continuation/031f-at-most-36.md).
The lower bounds here use no enumeration of graphs, degree profiles
or colourings. The numerical checks verify inequalities on at most
five angles. The minimum order remains open.

The key change is a sharper way to price a length-two path. For a
transition matrix with one zero, the other entries away from its row
and column are products of tangents of two angles, as detailed below.
Use the product inequality

    (1−r)₊ + (1−s)₊ ≥ (1−rs)₊       for r,s ≥ 0.

This allows a **linear** reward in the absolute dot product and
requires no penalty at all when the two end angles are sufficiently
near bisectors.

## 1. The transition matrix

Let R be the orthogonal transition matrix between two real bases.
At an entry of absolute value a, write u for the smaller of the two
other absolute values on its row divided by the larger. Define v
similarly on the column. Take the ratios as zero when undefined.
Set

    G(a) = (1−2a)₊,        D(u) = (1−√2 u)₊,
    V = Σ over entries [G(a)−D(u)−D(v)]₊.

An entry with positive contribution is called active. Two facts
will be useful.

* An active entry is the strictly smallest absolute value in its
  row and column. Indeed a < 1/2 and a < u/√2. Hence
  a² < u²/(1+2u²), splitting at u² = 1/2. This says exactly
  that a² < (1−a²)u²/(1+u²). Use v for the column.
* When R has a zero, only zero entries can be active. A nonzero
  entry in the same row or column as the zero is already excluded.
  For any other active candidate use the opposite-block formula
  from [040](040-turns-between-bases.md). The zero would require

      √((1−x)(1−y)) = a √((1+x)(1+y)),

  with x,y signed row and column imbalances. An imbalance of
  absolute value one already forces inactivity. Otherwise the
  right and left factors give a ≥ uv, since the two ratios of
  square roots are respectively u or 1/u and v or 1/v. Apply
  the product inequality to √2 u and √2 v.

Write J = (35 Σ Rᵢⱼ⁴−63)/8 as in 040b. We use

    V + J/6 ≤ 8/9.                                               (1)

Here are verification details for
[check_tangent_matrix.py](check_tangent_matrix.py). If there is no
active entry, use J ≤ 21/4. Otherwise put an active entry in the
top left and write d,e for its unsigned imbalances as in 040b.
The ratio u is √((1−d)/(1+d)), and similarly for v. Use exactly
the three box variables a,d,e of §1 of 040b. In the expression
there for the sum of fourth powers keep the sign on the last term

    ± a(1+a²)de√((1−d²)(1−e²)).

This sign agrees with the sign in the opposite-block formula
at x = d, y = e by direct expansion. The first fact above lets
us bound all further active entries by one diagonal of the
opposite block. Use the same lower bounds on imbalances as in
040b, applying D to the resulting upper bounds on ratios. All
square roots are enclosed by integer square root below and the
next integer above, with angles represented through their ratios
and squares. At scale 2¹⁶ the checker uses 2062 and 6669 active
boxes for the two signs. The smallest box side needed is 1/512.

## 2. A local cost at each ray

Use the blockers and harmonic sum L of §2 of 040b. A blocker of x
is an extra neighbour or, when x is a centre, its centre mate if
present. Define

* D(x,y) as the minimum of D(tan β) over bases through x avoiding
  blocker y. Here β in [0,π/4] is the angle from y to the nearer
  mate of x in that base.
* M(x) as the maximum sum of G(|y·z|) over disjoint pairs of
  blockers y,z at x.

The two facts above allow exactly the path assignment of 040b.
At the ends y,z of a path y−x−z choose bases attaining D(y,x)
and D(z,x). The ratios u,v for the entry |y·z| are the tangents
at the two ends, since the projection onto the plane of the
two mates at y is perpendicular to x, and similarly at z.
Only pairs of disjoint bases without a perpendicular contact can
give a positive contribution, since y,z are nonorthogonal.
Each incidence supplying a penalty occurs at most once in a
matching, and distinct paths assigned to a pair of bases use
distinct entries.

Keep the ordinary winners of 040b. In comparing a centre to a
private extra neighbour, multiply the centre strength by 1.05
if k ≤ 3 and use ordinary strength if k = 4. Here k = z+m+q
for centre mate count z, extra degree m and centre extra
neighbour count q. Every other comparison is ordinary.
Write P(x) for 10⁷ times the probability x wins some incident
base and loses some blocker comparison. Put

    C(x) = P(x) + 18000 Σᵧ D(x,y) + 3000 L(x) − 18000 M(x).

As in 040b, summing (1), applying the fourth harmonic and using
the winner union bound gives the necessary condition

    10⁷ ≤ 16000 U + 3000·231/8 + Σₓ C(x),                      (2)

where U counts pairs of disjoint bases without contact.

## 3. Local estimates

Move 43400 from each private ray to the centre for each of its
extra neighbours compared with factor 1.05. Call the resulting
cost C′. At a private ray,

    C′(x) ≤ 289300 + 50400(m−2) − 86800(2−m)₊.                 (3)

For m = 0 the left side is zero. For 1 ≤ m ≤ 4 use the angular
check below. The private bound k ≤ 5 gives q ≤ min(m,5−m).
A centre blocker at k = 4 can occur only when m+q ≤ 3, since
the k sum on an extra pair is at most seven. Thus its only
possibilities are (m,q) equal to (1,1) and (2,1). Both weights
are checked separately in these cases. No mixture is needed.
At m = 5 all blockers are ordinary. Use the four-blocker bound
384000 with q = 0 and add

    26240 + 18000 + 3000·21/8 = 52115.

These cover the increment in P by the deletion argument of §4
of 040b, the new penalty and the largest contact term. This is
less than the allowed increase to 440500.

At a centre define

    Δ = C′(x) − 66400 m − 8000 q − B(z),
    B(0) = 344600,       B(1) = 399200.

The following bounds include every possibility under k ≤ 4.

| z | m | q | C(x) ≤ | C′(x) ≤ | Δ ≤ |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 15750 | 15750 | −328850 |
| 0 | 1 | 0 | 190000 | 233400 | −177600 |
| 0 | 1 | 1 | 247000 | 247000 | −172000 |
| 0 | 2 | 0 | 351000 | 437800 | −39600 |
| 0 | 2 | 1 | 406000 | 449400 | −36000 |
| 0 | 2 | 2 | 467500 | 467500 | −25900 |
| 0 | 3 | 0 | 413600 | 543800 | 0 |
| 0 | 3 | 1 | 581500 | 581500 | 29700 |
| 0 | 4 | 0 | 640000 | 640000 | 29800 |
| 1 | 0 | 0 | 197149 | 197149 | −202051 |
| 1 | 1 | 0 | 331000 | 374400 | −91200 |
| 1 | 1 | 1 | 396000 | 396000 | −77600 |
| 1 | 2 | 0 | 445200 | 532000 | 0 |
| 1 | 2 | 1 | 565500 | 565500 | 25500 |
| 1 | 3 | 0 | 614000 | 614000 | 15600 |

For m = 0 allow 15750 for the sharing pair and at z = 1 add
155524 for the single comparison as in 040b, 18000 for the
penalty and 7875 for the contact. The remaining cases are checked
below.

## 4. Counting

Put r = 33−2w and d = Σ_private (2−m)₊. Using the three counting
identities of §5 of 040b in (2) and (3) gives

    10⁷ ≤ F(w,s,E) + Σ_centres Δ − 86800 d,
    F = 289300 r + 50400(2E−2r) + 16000(55−w−s−E)
        + 3000·231/8 + (w−2s) B(0) + 2s B(1).

The expression F increases with E. Take E at the largest value
to be excluded. The following table compares 10⁷−F against upper
bounds on Σ Δ − 86800 d.

| w | s | E | 10⁷−F | d ≥ 1 | d = 0 |
|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 35 | 38475 | 32400 | 29800 |
| 4 | 1 | 34 | 30075 | 23800 | 29800 |
| 4 | 2 | 33 | 21675 | 15200 | 0 |
| 3 | 0 | 34 | 74875 | 2600 | 29800 |
| 3 | 1 | 33 | 66475 | −6000 | 55300 |

Call k = 4 saturated. Only saturated centres can give positive
Δ, with gains at most 29800 and 25500 for z = 0 and 1.
For d ≥ 1 even all gains together less 86800 suffice.

For d = 0 use the two consequences of Rule V proved in §5 of
040b.

1. Two saturated centres in no common base require an extra
   edge from one to a centre mate of the other.
2. With four centres any saturation requires a centre with
   k ≤ 2 or an extra edge between centres.

In part 2 an extra edge has an end of k ≤ 3, giving a loss
of at least 36000 at z = 0 or 77600 at z = 1. A centre of
k ≤ 2 gives at least the same losses.

* When s = 0 at most one centre can be saturated by part 1.
* For w = 3 and s = 1 all three cannot be saturated, since
  the required extra edge in part 1 has k sum at most seven.
* For w = 4 and s = 2 a loss of 77600 outweighs the three
  remaining possible gains.
* For w = 4 and s = 1 at most one z = 0 centre can be saturated.
  If that centre and a z = 1 centre are saturated, part 1
  forces an extra edge to the remaining z = 1 centre, costing
  at least 77600. If just the two z = 1 centres are saturated,
  part 2 forces a loss of at least 36000, leaving a net gain
  of at most 15000. One saturation gives at most 29800.

This proves all the counts. In the first row with d = 0 the
argument even leaves 8675 units after the possible gain.

## 5. Verifying the angular bounds

Use [sample_tangent.py](sample_tangent.py) and
[check_tangent.cpp](check_tangent.cpp). The checker uses directed
integer tables and the angular box argument of §6 of 040b. In the
task rows z counts fixed centre blockers, so it is zero at all
private rays. A weight 1050 calls for ratio 1.05 at a private
ray against a centre and reciprocal ratio at a centre against
a private ray. Ratios on all other pairs are one. The cap in
each task is an upper bound on C before transfers.

Here are the changes in the error analysis, with box side δ.
Let f(β) = D(tan β) with β folded into [0,π/4]. On every open
interval between multiples of π/2 it has second derivative
bounded below by −3 where smooth, since tan β ≤ 1/√2 on the
positive branch. The derivative jumps upwards at a transition
to or from zero. Thus when rounding one argument independently
to neighbouring endpoints preserving its mean, a correction of
3δ²/8 suffices, provided there is no interior multiple of π/2.
This follows by applying Jensen to f(t)+3t²/2. Unshifted dyadic
boxes never cross such a multiple strictly.

For a centre use min(f(β),f(β−α)) with α the angle between the
mate frames. Allow an extra correction if the box can cross a
multiple of π/2 strictly in either β−α or 2β−α. This covers the
shifted cusp and every possible change of minimising branch,
since α is in [0,π/4] and equality at α = 0 is on the boundary.
A flat zero branch also causes no problem, as one can always use
the branch with the larger folded angle. The function f is
globally Lipschitz with constant 3√2/2. The expected absolute
displacement in each coordinate is at most δ/2. Thus for each
such box and extra blocker the full additional correction can
be bounded by 18000·(3√2/2)δ.

For the smooth corrections allow at most eight angle contributions
to penalties and fourteen to harmonics, as counted in 040b.
The combined coefficient of δ² is at most

    10⁷(5/32 + 1/15) + 18000·8·3/8 + 3000·14·35/8.

After multiplication by π² this is below 25000000. Hence with
δ = wπ/N and N = 1024 the same total correction as in 040b works,

    ceil((25000000 w² + 3000000)/N²)

plus ceil(150000 w/N) for each possible switch or cusp. The
3000000 term covers the azimuthal trapezoid error of 040b.
For the matching use the smallest G on each interval of angle
differences. The minimum occurs at an endpoint or a multiple of
π. The tangent at each table sample uses the larger squared
coordinate b, so its square is (1−b)/b. Integer square roots
give upper bounds on D and lower bounds on G.

Run from this directory with assertions enabled.

```sh
python3 -B check_tangent_matrix.py
g++ -std=c++17 -O3 -march=native check_tangent.cpp -o /tmp/ks-tangent
python3 -B sample_tangent.py | /tmp/ks-tangent
```

All 25 local checks finish. The largest uses 605073 boxes, in
the centre row (0,4,0). A failed check exits nonzero and prints
an unresolved box.
