# At least forty contacts with sharing at eleven bases

**Theorem, computer-assisted.** Suppose real rays in dimension
three have exactly eleven geometric bases. Impose every base and
every orthogonal pair. Let n count the covered rays. The following
lower bounds on contacts N hold for any uncolourable family.

| n | Centres | Lower bound on N | Extra degrees at equality |
|---:|---|---:|---|
| 33 | None | 39 | — |
| 32 | One | **40** | 2 |
| 31 | Two in a common base | **41** | Both at most 2 |
| 31 | Two in no common base | **42** | 2,2 or 2,3 |

A centre is a ray in two bases. By
[027c](../zero-arcs/027c-nine-required.md) at least nine bases miss
each ray, so through these orders there are exactly 33−n centres.
The extra degree is the number of neighbours perpendicular to
the ray and in no common base with it. In the last row at equality
a direct extra pair between the centres requires degrees 2,2.

This strengthens all three sharing bounds of
[057y](057y-thirty-nine-with-sharing.md). We use the new signed
harmonic of [057za](057za-negative-sixth-harmonic.md), which gives
the disjoint row. In particular **exactly 39 contacts forces
eleven disjoint bases** in any uncolourable family with eleven
geometric bases. For lower orders see 057y §4 and 056p.

## 1. Savings over the disjoint estimate

Use the notation of 057za. In particular a contact is a pair of
disjoint bases with perpendicular rays across them. At each
occurrence of x in A use m for the number of contacts at that
occurrence, counting repeated marks. Let W be the event that
x wins A but a stronger mark wins the opposite base.
Count W at each centre **in union** over its two occurrences.
The sum of probabilities over covered rays is still at least one.
Indeed a perpendicular pair of simultaneous winners in disjoint
bases is necessary at every generic pole by
[044](../winner-contact/044-simultaneous-winners.md).

Use S as in 057za §3, adding the prices at both occurrences of
a centre and taking no turn rewards there. Keep turn rewards at
private rays with no repeated marks. Those rewards still obey
the same bound at every supplying pair of bases. Two such turns
cannot use the same matrix entry, since their two marks determine
their common perpendicular and that ray has only one occurrence.
If a supplying pair shares a ray, (4) of 057za gives D−J = 0.
Thus (6) of that note holds with the centre events in union.

Compare each occurrence with the allowance

    C(m) = 27085 + 6535(m−2).

Let E be the squared norm in 057za. By that note the total
savings, meaning sum of allowances minus sum of S, obey

    savings ≤ −1648.125 + 11516.25(N−38) + 706.25(E−6).           (1)

At a centre let e be the extra degree, b the number of other
centres among these e extra neighbours, and z the number of
centre mates in its two bases. We use

    2 ≤ e+z ≤ e+b+z ≤ 4,

from 057y §1, and z ≤ 1 here. Each extra pair from a centre to
a private ray gives a mark repeated twice at the private end.
Each extra pair between two centres gives a mark repeated twice
at each of the four occurrences. Thus the total L of distinct
marks over all occurrences satisfies

    L ≤ 2N−Σ_centres(e+b).

The moment bound of 057za gives

    42150 √E ≤ 66·16365 + 2250 (L−66) − 10⁶.                     (2)

## 2. Pricing a centre contact

For a contact involving a centre change the prices at both ends.
With μ = 565 and X = cos²(2α) at the given end as in 057za, use

    j(X) = μ (−209+770X)/128,       a = 385μ/64,
    private end      jₚ(X) = j(X)−400X,
    centre end       j𝚌(X) = j(X)+(400−aX)₊.

The two prices sum to at least μJ. Indeed the harmonic price is
j(X)+j(Y)−aXY. At a centre and private end in that order use
(400−aX)₊ ≥ (400−aX)Y. Two centre prices also suffice.

Every private end with a centre mark has two copies of that
mark. All private ends without duplicates retain the bound C(m)
of 057za. At a private end with duplicates use only the quarter
gap sum without triangular subtractions or turns. Then it saves
**5270 per duplicate** against C(m), by §4.

At a centre x count just one price per extra neighbour per
occurrence of x. Restoring each omitted copy costs at most
2477, the upper bound on j𝚌, and restores 6535 of allowance.
So for each of the b neighbouring centres this saves at least
8116 over the two occurrences. The e−b private extra neighbours
save 5270 each. We may therefore assign **5270 e + 2846 b** of
savings to x beyond the estimate on its own two occurrences
with the copies omitted.

## 3. Centre table and conclusion

Use exactly the union bound calculation of 057y §3. Place the
two pairs of mates A,B around x with offset δ between zero and
π/4 by reflection. Take U to be the e extra neighbours together
with the z centre mates. Write G for the cyclic sum of
f(t) = 2 asin(sin(t/2)/√2)/π on consecutive gaps. The probability
in union, ignoring the opposite win requirements, is

    P = G(U∪A) + G(U∪B) − G(U∪A∪B) + G(A∪B) − 4/3.

Set X(t) = cos²(2t) and write θᵢ for the extra neighbour
positions relative to A. The score after the omissions is
bounded above by

    V = 10⁶ P + Σᵢ [j𝚌(X(θᵢ))+j𝚌(X(θᵢ−δ))] + z j𝚌(X(δ)).

The last term applies between the two bases away from the one
shared by the centre mates. A pair of bases sharing x itself
has zero cost D−J under the signed harmonic.

The saving is at least R + 2846 b with

    R = 2·27085 + 6535(2e+z−4) + 5270 e − upper(V).

| z | e | Upper V | R |
|---:|---:|---:|---:|
| 0 | 2 | 47498 | 17212 |
| 0 | 3 | 60373 | 22677 |
| 0 | 4 | 70050 | 31340 |
| 1 | 1 | 38599 | 14306 |
| 1 | 2 | 57207 | 14038 |
| 1 | 3 | 67573 | 22012 |

For L ≤ 76,78,80 the upper bounds on E from (2) are 6,6.5,7.1,
respectively. Now compare (1) with the table.

* With one centre and N ≤ 39, L ≤ 76 so the savings are less
  than 9900. At N = 40 one has L ≤ 78 and savings below 21800.
  Thus e = 2 at equality.
* With two centres in a common base and N ≤ 40, L ≤ 78 so
  savings are below 21800. At N = 41 one has L ≤ 80 and savings
  below 33700, which forbids either centre having e = 3.
* With two centres in no common base and N ≤ 41, L ≤ 78 so
  savings are below 33300. The table gives at least 34424.
  At N = 42, if the two extra degrees sum to at least six or
  if they sum to five with b = 1 at each end, L ≤ 78. Savings
  below 44800 contradict the table in all those cases.

## 4. Checking the estimates

Run after the checks of 057za.

```sh
g++ -std=c++17 -O3 negative_repeated.cpp -o /tmp/ks-neg-repeat
python3 -B six.py --grid | /tmp/ks-neg-repeat
g++ -std=c++17 -O3 negative_centers.cpp -o /tmp/ks-neg-center
python3 -B negative_centers.py | /tmp/ks-neg-center
```

[negative_repeated.cpp](negative_repeated.cpp) uses the quarter
recurrence in [negative.cpp](negative.cpp) with a count of the
doubled marks. At each next mark add the old upper allowance
for a single, or 2jₚ for a doubled mark. Maximise over these
two options and then over the allocations to the two quarters.
For the doubled mark take the largest jₚ at the rounded position
and its two neighbouring grid positions, since jₚ increases
with X and the grid includes the turning point of X. The other
error bounds are unchanged. Output columns give distinct marks,
duplicates, score bound, and saving per duplicate rounded down.
The smallest saving per duplicate is 5278 at two distinct marks
with one duplicate.

[negative_centers.cpp](negative_centers.cpp) and
[negative_centers.py](negative_centers.py) use the cyclic recurrence
of 057y §5 with the new prices and no sharing term. The same
common rounding has the same gap variance bounds. Each of the
at most eight prices has lower second derivative bound −28000
in the angular variable on either smooth piece. Indeed it is
a maximum of a constant and a linear function of X of slope
a < 3500, and X″ ≥ −8. Taking the maximum preserves the lower
curvature bound. Thus the interpolation correction at pitch
h = π/256 is

    10⁶ h² (16/15 + 8·0.028)/8 ≤ 24.30.
