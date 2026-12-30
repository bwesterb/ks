# Centre degrees in the four bow-tie case

**Theorem.** Assume the real uncolourable family of
[026d](026d-no-33.md), counting all bases and pairs. Write each
centre's extra degree as a digit, in increasing order. The possibilities
left by this note are

| Extra pairs | Centre degrees |
|---:|---|
| 34 | 2333 or 3333 |
| 35 | 2233, 2333, 3333 or 3334 |
| 36 | 2223, 2233, 2333, 2334, 3333, 3334 or 3344 |

Every private ray has extra degree at least two at E = 34. In the
surviving E = 35 cases only 3333 can have a deficient private ray
beyond the one required by a centre of degree four.

The first step sharpens the charges at centres with two extra
neighbours. In particular it excludes 2222 even at E = 36. The
second uses [026d](026d-no-33.md) and a saturation property of
degree-four centres. Run `python3 -B check_centres.py` with assertions
enabled for all new numerical checks. The angular method and notation
are those of [026](026-weighted-conflicts.md).

## Comparing strengths

Only the comparison deciding who pays changes. On a centre-private
edge give the centre the following factor, including a new factor
1.055 for certain centres of degree two.

| Centre | Factor |
|---|---:|
| degree three with no CC or one CC to a two | 1.037 |
| degree two with no CC | 1.037 |
| degree two with one CC to a two or a three | 1.055 |
| all others | 1 |

A CC is an extra edge between centres. On a CC joining a two to a
three, give the three factor 1.037 and the two factor one. Compare
all other CC at equal strength. This is exhaustive since adjacent
degrees must have k values summing to at most seven. In particular
a CC from a two to a three leaves neither centre with a second CC.

In units of 10⁻⁷ put

    A = 155524,   B = 26240,   D = 34160,   D₅₅ = 51400.

On private rays keep the allowance of [011](../twelve-bases/011-bowtie-bound.md)
and add D per 1.037 blocker or D₅₅ per 1.055 blocker. Here is why the
additional cases are covered.

* For m ≤ 2 use the single bounds. For m = 3 take two blockers
  in one quarter and use the single bound on the third. Two strong
  blockers require k = 5, so both can only have factor 1.037,
  since a centre supplying 1.055 has k = 3.
* At m = 4 a strong blocker must be the only centre neighbour and
  have factor 1.037. If the quarters split 2+2 or 3+1 use the
  corresponding bounds. Four in one quarter may be grouped as
  two pairs. For j ordinary blockers in a quarter use A+(j−1)B
  when j is positive, by 011. At m = 5 all blockers are ordinary.

The private bounds used here are those of 026 plus these four.
Entries with more than one blocker require a common angular quarter.

| Ratios of blockers | N | Sampled bound | Add | Allowance |
|---|---:|---:|---:|---:|
| 1.055 | 640 | 206797 | 72 | A+D₅₅ |
| 1.055, 1 | 176 | 231608 | 942 | A+B+D₅₅ |
| 1.037, 1.037 | 64 | 239071 | 7121 | A+B+2D |
| 1.037, 1, 1 | 64 | 228319 | 7121 | A+2B+D |

At a centre of degree three with factor 1.037 use 438000 from 026.
All its blockers have relative weight 1/1.037. For a centre of degree
two the following bounds sum two single-blocker envelopes on the
same grid of angles between its bases. Use N = 320.

| Ratios of blockers | Sampled bound | Add | Allowance |
|---|---:|---:|---:|
| 1/1.037, 1/1.037 | 385506 | 448 | 386000 |
| 1/1.055, 1 | 408295 | 448 | 408800 |
| 1/1.055, 1.037 | 452549 | 448 | 453000 |

Round the angles and apply trapezoids to the whole maximum as in
026, then bound the sampled maximum by a sum of the two single
envelopes. Only half the azimuth circle is needed for each blocker
location since the mate envelope has period π/2. All curvature
bounds in 026 still hold at 1.055 and its reciprocal. At other
centres use the ordinary bounds 0,234938,469875,562925,622096 for
degrees zero through four, including the single-blocker improvement
of [023b](../incidences/023b-joined-stars-impossible.md).

## The first count

Let M be the sum of centre degrees and b the CC count. Try the
sorted centre degrees and all 64 possible CC subsets. Require
q ≤ m, k ≤ 4, and k values on CC summing to at most seven.
No three or four CC can form a cycle. Add the centre allowances,
the surcharges at their private neighbours and

    50A + (2E−M−50)B − (A−B) · number of fours.

The subtraction is for the necessary deficient wings from 026.
[check_centres.py](check_centres.py) gives the following maximum
excesses over one. A dash means no nonnegative excess.

| E | Degrees | b = 0 | b = 1 | b = 2 |
|---:|---|---:|---:|---:|
| 34 | 2233 | — | — | 7560 |
| 34 | 2333 | 35640 | 51560 | — |
| 34 | 3333 | 95560 | — | — |
| 34 | 3334 | 21652 | — | — |
| 35 | 2233 | 28200 | 44120 | 60040 |
| 35 | 2333 | 88120 | 104040 | — |
| 35 | 2334 | 14212 | 30132 | — |
| 35 | 3333 | 148040 | — | — |
| 35 | 3334 | 74132 | — | — |
| 35 | 3344 | 224 | — | — |
| 36 | 2223 | 20760 | 36680 | 48440 |
| 36 | 2233 | 80680 | 96600 | 112520 |
| 36 | 2234 | 6772 | 22692 | — |
| 36 | 2333 | 140600 | 156520 | — |
| 36 | 2334 | 66692 | 82612 | — |
| 36 | 2344 | — | 8704 | — |
| 36 | 3333 | 200520 | — | — |
| 36 | 3334 | 126612 | — | — |
| 36 | 3344 | 52704 | — | — |

A further private ray of m ≤ 1 would save at least A−B = 129284.
This proves the claims about deficient rays for E = 34 and 35.

## Using the wing angles

In all the cases to be eliminated below the excess is less than
A−B. Thus each centre of degree four has one arrow to a wing of
degree one and three CL edges, one to each loose base. Every other
private ray has m ≥ 2. A wing with m ≥ 4 would require all its
neighbours outside its base to have k ≤ 2. It cannot touch a
centre outside its base since then its own k would exceed five.
Three loose bases cannot supply four neighbours. Hence such wings
do not occur.

Use the squared angular defect F and the omitted ends of 026d.
The estimate there for a single blocker also holds with 1.055,
using A+D₅₅ in place of A, as checked at N = 2048. For the wing
ends being counted, charge K = 57500 per unit of F and allow the
same error ε = 10. We may drop any nonnegative defect at other
ends. The private ends number at most 62 in these cases. The
savings from a total of R thousandths of defect, including the
200 per designated high wing of 026d, are therefore at least

    57500 R/1000 − 620.

The designated-pair comparison will only be needed where all
centres have k ≥ 3. There a high wing, meaning m = 3, has no
centre among its extra neighbours. The proof of 026d then applies
unchanged to high wings.

## E = 34 and degrees 2233

Here b = 2 requires both twos joined to threes. All centres have
k ≥ 3. Neither three can make an arrow, as its k is four and
no wing is deficient. Write d ≤ 2 for the number of arrows, ℓ
for LL, and p for high wings. The endpoint equations give

    WW = 6−d+ℓ+p,    WL = 20+d−2ℓ−p,    CL = 6−d.

Using WL ≤ 2(12−CL) gives 2ℓ+p ≥ 8−d ≥ 6.
Use the price λ = 332 of 026d on the four pairs without CC.
The bound with at most p+t omissions and bonus 200t is

    R ≥ 332(ℓ−2)+158p ≥ 284.

This exceeds the requirement for an excess of 7560.

## What a degree-four centre forces

If there are one or two such centres, at least one of their
bow-ties X has no deficient wing. Indeed, each deficient wing
comes from one of their arrows and two opposite arrows between
the same centres are impossible. No wing of X has a WL as its
centre meets every loose base. Therefore its four wings use at
least eight contacts on other bow-ties. Each partner has capacity
three, with one contact already used by the outgoing arrow.
All four wings consequently have degree two, and all three
partners have exactly three contacts each.

In every such pair **all wing ends on X contribute their defects**.
The outgoing arrow contributes too, as it lands on a deficient
wing. An incoming arrow lands in X. Using the projections of 026d
gives the following lower bounds, even if we drop every WW end
on the other side.

| Pair incident to X | Projection terms dropped, zero-based indices in check_33.py | Thousandths |
|---|---|---:|
| outgoing arrow and two WW | 2,3 | 332 |
| incoming arrow and two WW | 0,1 | 75 |
| three WW | 0,2,5 or 1,3,4 | 250 |

For example the outgoing case retains F(a), F(d), F(1−a−d).
The projections a,d on the two mate wings of the other bow-tie
are the defect arguments at the two X wings. The checker uses
the same box arithmetic as 026d.

So R ≥ 332+2·75 = 482 even without any designated pairs. This
saves 27095. It excludes 3334 at E = 34, 3344 at E = 35, and
2234 and 2344 at E = 36. At E = 35 and degrees 2334 it excludes
b = 0.

## E = 35 and degrees 2334 with b = 1

The CC joins the two to a three. All centres have k ≥ 3.
To reach R ≥ 565 it suffices that one of the two remaining
partners of X has no arrow, or an incoming arrow with at most
one omitted end. Indeed these give 250 or 158 instead of 75.
One designated pair also suffices.

Suppose then that both partners send arrows into X and each of
the two WW on each of those pairs has one omitted end. There
are four omitted ends already. Take t = 0, designating a pair
whenever two blockers of a high wing in a common quarter both
have degree two. Each high wing must now have at least one
neighbour of degree at least three. This must be a loose ray.
The total private degree is 58 with one deficient wing, leaving
9−p units above degree two on loose rays. Those of degree m ≥ 3
can supply at most 3(9−p) contacts since m ≤ 3(m−2). Hence
p ≤ 3(9−p), giving p ≤ 6.

As above let d count arrows and ℓ count LL. Now 3 ≤ d ≤ 5.
The endpoint equations give

    WW = 7−d+ℓ+p,    WL = 17+d−2ℓ−p,    CL = 10−d.

The WL bound gives d+2ℓ+p ≥ 13. Two pairs of bow-ties remain
outside X and without CC. They have d−3 arrows, WW−6 wing pairs,
and at most p−4 omitted ends since t = 0. Applying the two prices
of 026d gives a further contribution in thousandths of at least

    max(155d+177ℓ+3p−831, 332ℓ+158p−1296) ≥ 83.

The last inequality is a short check over d = 3,4,5 and ℓ = 0,1,2,3
with p ≤ 6 and d+2ℓ+p ≥ 13. This gives R ≥ 482+83 = 565,
enough to exceed 30132. This finishes the table of centre degrees.
