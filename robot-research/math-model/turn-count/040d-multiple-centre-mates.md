# Eleven bases with up to three centre mates

**Theorem.** Suppose a family of 29 or 30 distinct real rays in
dimension three has exactly eleven orthogonal triples and admits no
colouring. Include every perpendicular pair and every triple. Assume
every ray belongs to one or two triples. Call the rays occurring
twice centres. Write E for the number of perpendicular pairs
outside the triples. The following lower bounds complete the
list of eleven-base incidence types.

| Rays | [Line](../flat-data/flat11.txt) | Centres joined by shared triples | Necessary E |
|---:|---:|---|---:|
| 29 | 1 | Triangle with a leaf | **≥ 31** |
| 29 | 2 | Triangle and an isolated vertex | **≥ 34** |
| 29 | 3 | Path on four vertices | **≥ 33** |
| 29 | 4 | Path on three vertices and an isolated vertex | **≥ 34** |
| 30 | | Triangle | **≥ 32** |
| 30 | | Path on three vertices | **≥ 34** |

Here the graph joins two centres when they occur in a common
triple. A triangle means all three are in one triple, by uniqueness
of the common perpendicular. The graph has no square and a centre
with three neighbours has two in one triple. Thus the remaining
types have maximum degree at most one. For those types
[042c](../three-bowties/042c-marked-comparisons.md) already gives
E ≥ 35. In particular every flat eleven-base example on 29 rays
requires at least 64 perpendicular pairs altogether, and one on
30 rays requires at least 65.

The proof uses averaging and small angular inequalities. It
requires no enumeration of graphs, degree profiles or colourings.
The main changes to 042c are the treatment of several fixed
blockers and an exact correction to the contact harmonic.

## 1. Turns and harmonic corrections

Keep the notation and comparisons of 042c. At x write m for the
extra degree, q for the number of extra neighbours that are
centres, z for the number of centre mates and k = m+q+z.
As in [031](../flat-continuation/031-endpoint-capacities.md),
k ≤ 4 at centres, k ≤ 5 at private rays and k values sum to at
most seven on an extra pair. Call a centre with k = 4 saturated.

At x the blockers are the extra neighbours and, when x is a centre,
**all** its centre mates. This includes every possible conflict
in the selection of 042c. Use its private marks, reserves and turn
matching, with one restriction. **Omit a turn joining two centre
mates from the same triple.** Every remaining turn has nonorthogonal
ends, since an orthogonal pair through x would complete a triple.
The argument of 042c giving

    10⁷ ≤ 15850 U + 3000·231/8 + Σₓ C(x)                       (1)

therefore still applies. Here U counts pairs of disjoint bases
without contact and C is the local cost before bookkeeping.

For a contact by x ⟂ y, let X and Y be the squared cosines of twice
the angles to the nearest mates in the two bases. For instance
X = cos²(2β), where β is the angle from y to the nearer mate
of x. The formula for J in
[040b](040b-turns-and-the-fourth-harmonic.md) gives exactly

    j(X) + j(Y) − J = 35(X−Y)²/64.                            (2)

The local terms in (1) use 3000 times the sum of j at the two
ends. We can recover part of (2) while retaining costs at single
rays.

For an extra pair from a centre x to a private ray y write X₁,X₂
for the values from the two bases through x and Y for the one
at y. These supply two contacts. Write c = 3000·35/64. Then

    c Σᵢ(Xᵢ−Y)² = (c/2)(X₁−X₂)² + (c/2)(X₁+X₂−2Y)².

At x deduct 820(X₁−X₂)². If x is saturated, also deduct

    [1312(X₁+X₂)−525]₊

and add 2625 Y at y. This is safe because the tangent line to
(c/2)t² at t = 4/5 is 1312.5 t − 525, and the square is also
nonnegative.

On an extra pair of centres there are four contacts. In this case

    Σᵢⱼ(Xᵢ−Yⱼ)² =
        (X₁−X₂)² + (Y₁−Y₂)² + (X₁+X₂−Y₁−Y₂)².

Deduct 1640 times the squared difference at each end. No change
is needed for two centres in a common base, where only their
other bases give a contact. Call the revised local cost C*.
The sum in (1) can now use C* in place of C.

## 2. Local estimates

The private estimates of §2 of 042c remain valid after its transfers.
The new positive term 2625 Y occurs only when a private ray x has a
saturated centre blocker. Then k(x) ≤ 3, hence q = 1 and m ≤ 2.
The new checks give

| m | Other blocker | C* ≤ |
|---:|---|---:|
| 1 | None | 152100 |
| 2 | Ordinary private | 285960 |
| 2 | Private marked only at the opposite end | 265316 |

At m = 2 restore 3100 in both rows and another 20644 in the
last row as in 042c. Both yield 289060.

At a centre record the numbers of centre mates in its two bases
as a pair in decreasing order. Thus type 11 has two centre mates
in different bases, whereas type 20 has both in the same base.
Let T be the upper bound on C* after adding 43400 per private
extra neighbour if k ≤ 3 or subtracting 3100 per such neighbour
if k = 4. In the latter case the deduction for neighbours with
m = 1 is temporary, as in 042c. Define

    R = T − 60770 m − 7925 q.

The following table supplies the new rows and improves three old
ones. All other rows of types 00 and 10 use 042c unchanged, since
the corrections at a centre are nonpositive.

| Type | m | q | C* ≤ | T | R |
|---:|---:|---:|---:|---:|---:|
| 00 | 3 | 0 | 412620 | 542820 | 360510 |
| 10 | 2 | 0 | 444550 | 531350 | 409810 |
| 10 | 3 | 0 | 605300 | 596000 | 413690 |
| 11 | 0 | 0 | 307000 | 307000 | 307000 |
| 11 | 1 | 0 | 474500 | 517900 | 457130 |
| 11 | 1 | 1 | 538500 | 538500 | 469805 |
| 11 | 2 | 0 | 596100 | 589900 | 468360 |
| 20 | 0 | 0 | 307000 | 307000 | 307000 |
| 20 | 1 | 0 | 424850 | 468250 | 407480 |
| 20 | 1 | 1 | 470000 | 470000 | 401305 |
| 20 | 2 | 0 | 607680 | 601480 | 479940 |
| 21 | 0 | 0 | 459000 | 459000 | 459000 |
| 21 | 1 | 0 | 600500 | 597400 | 536630 |

## 3. Counting by hand

Let w = 33−n be the number of centres, r = 33−2w the number of
private rays and s the number of **pairs** of centres sharing a
base. In particular a triple of centres contributes three to s.
Set d = Σ_private (2−m)₊ and let ℓ count the centres with k ≤ 2.
The counting argument of §3 of 042c gives

    10⁷ ≤ F + Σ_centres R + 5720 binom(ℓ,2) − 88940 d,
    F = 289060 r + 44920(2E−2r) + 15850(55−w−s−E) + 3000·231/8.

Indeed the count of disjoint pairs without contact is still

    U = 55−w−s−E−Σ_centres(m+q/2).

Each of the s pairs gives a distinct contact between the two bases
outside its common triple. The deduction at private neighbours of
extra degree one costs at most 3100 d when restored. The binomial
term covers private rays with m = 3 and q = 2 as in 042c.

Give each centre with k ≤ 2 a further 8580. This covers the binomial
term since ℓ ≤ 4. The following maxima include this addition.

| Type | All rows | Rows with q = 0 |
|---:|---:|---:|
| 00 | 385065 | 384520 |
| 10 | 432935 | 413690 |
| 11 | 469805 | 468360 |
| 20 | 479940 | 479940 |
| 21 | 536630 | 536630 |

On lines 1 and 3 and in both 30-ray cases there are no extra
pairs between centres. Any such pair would create a triangle
containing an extra pair, or a square. On line 4 there is at most
one, joining the isolated centre to the path. In particular at
least one of the two centres of type 10 has q = 0.

F increases by 73990 per unit increase in E. Evaluate it at the
largest value to be excluded. In the table M bounds the sum of
the centre costs R with the additions, less 88940 d.

| Pattern | w | s | E | F | M | 10⁷−F−M |
|---|---:|---:|---:|---:|---:|---:|
| Line 1 | 4 | 4 | 30 | 8031775 | 1910200 | 58025 |
| Line 2 | 4 | 3 | 33 | 8269595 | 1727870 | 2535 |
| Line 3 | 4 | 3 | 32 | 8195605 | 1764100 | 40295 |
| Line 4 | 4 | 2 | 33 | 8285445 | 1701495 | 13060 |
| 30, triangle | 3 | 3 | 31 | 8535905 | 1439820 | 24275 |
| 30, path | 3 | 2 | 33 | 8699735 | 1295740 | 4525 |

Only line 2 needs more than the displayed maxima. Name the centres
in its triple A,B,C and the isolated centre D. Each of A,B,C has
cost at most 479940, and at most **407480** unless m = 2 and
q = 0. Call the latter degree pattern full.

If D is unsaturated its cost is at most 360510. If at least one of
A,B,C is not full, this gives the claimed

    M = 2·479940 + 407480 + 360510.

If all three are full then d ≥ 1. Indeed, suppose d = 0. Their
six extra neighbours are private, with k ≤ 3 and m ≥ 2, hence
each lies in a base without a centre. They are six distinct rays
with no two perpendicular. For neighbours of the same axis this
uses the ban on a triple containing an extra pair. For two
different axes use coordinates in the triple A,B,C. Each extra
neighbour has exactly two nonzero coordinates, and neighbours
of different axes have exactly one common nonzero coordinate.
But line 2 has only five bases without a centre. Deducting 88940
more than covers the gain of 72460 from a third full centre.

If D is saturated, it has no extra pair to a centre. Such a target
has z = 2 and m,q ≥ 1, violating the k sum bound. The cost of D
rises by at most 24010. Each full centre among A,B,C now contributes
one unit to d. Indeed both it and D have k = 4, share no base,
have no common centre mate and have no extra pairs to centres.
By Rule V at equality, as in
[040b §5](040b-turns-and-the-fourth-harmonic.md), one must have an
extra pair to a private mate of the other. The target has k ≤ 3
and m,q,z ≥ 1, so m = q = z = 1. Its centre mate and unique
extra neighbour determine the pair uniquely. The deduction of
88940 per full centre exceeds the 72460 gain from that centre.
Even three costs of 407480 with D at 384520 are below M.
This proves the table and the theorem.

## 4. Angular checks

Use [sample_many.py](sample_many.py) and
[check_many.cpp](check_many.cpp). From this directory run

```sh
bash ../three-bowties/verify.sh
g++ -std=c++17 -O3 -march=native check_many.cpp -o /tmp/ks-many
python3 -B sample_many.py | /tmp/ks-many
```

The first command verifies the bounds used from 042c. The new
checker uses the box argument of
[040c](040c-tangent-turns.md) with N = 4096. At a centre the first
frame has either no fixed blockers, one at 0, or two at 0 and π/2.
Let α in [0,π/4] be the angle between the mate frames. The second
frame can have one fixed blocker. For type 11 test both α and
α+π/2. For type 21 we may label the two first-frame mates so the
second blocker is nearer the first, then reflect to put it at α.
Every fixed blocker incurs the cost D(tan α) and one contact term
j(cos² 2α), using the other frame. The matching skips the two
fixed blockers from the first frame as a pair. For private rows
the parameter first is −1. The parameter side then indicates a
second blocker of ratio 39/40 when set to one.

The movable fixed blocker contributes no new error term in the
winner integral. At each azimuth keep the original maximising
blocker and mate branch while taking the expected value at rounded
arguments. The errors on these two branches add even when both
use the same rounded α. The old allowance for eight angle
contributions to the penalties and fourteen to the harmonic
terms suffices. For example at a centre there are at most
3(m+q)+z+1 contributions to the harmonic correction.

For each extra pair at a centre the checker subtracts the
variance term using lower bounds on |X₁−X₂|. It drops the
positive-part truncation on the additional deduction at a
saturated centre, resulting in a valid upper bound on the cost.
With f(t) = cos²(2t) we have |f′| ≤ 2 and |f″| ≤ 8. For

    (f(β)−f(β−α))²

the second derivatives in β and α have absolute values at most
64 and 24. Rounding over a box of side δ therefore costs at most
820·88 δ²/8 per copy. The affine correction costs at most
1312·3 δ² per private extra neighbour at a centre, or 2625 δ²
at a private ray with a saturated blocker. There are at most four
copies including the doubled term on an extra centre pair. Thus
the coefficient of δ² in 040c increases by at most

    4·(820·88/8 + 1312·3).

After multiplying by π² the coefficient is below 27000000. Use
this in place of 25000000 in 040c and keep its switch and cusp
correction unchanged. Bounds on f at samples are rounded outwards
in units of 10⁻⁶. All twenty checks pass. The largest uses 608645
boxes, at a centre of type 10 with three private extra neighbours.
