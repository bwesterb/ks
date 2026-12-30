# Extra pairs on 29 rays in eleven flat bases

**Theorem.** Suppose a real three-dimensional ray system is uncolourable,
all 29 rays lie in one or two of the eleven bases, and all orthogonal
pairs and bases are counted. Let E count the pairs in no base. Then
**E ≤ 39**. On [line 6](../flat-data/flat11.txt#L6) we have **E ≤ 38**.
On lines 4 and 5, E = 39 requires an extra pair between two shared rays.

These are upper bounds. They make no assumption of criticality. The
conclusions about the individual lines only use their incidence types.
For the list of types see [the seven lines](../flat-data/flat11.txt) and
[handoff 004](../../for-math-model/004-flat-structures.md). Line 7 was
already excluded in [026g](../flat-winners/026g-no-four-bowties.md).

## Counts

Use the endpoint prices of [021](../transversals/021-matching-extra-ends.md)
with three classes. The four shared rays are centres C. A private ray
in a base with a centre is W. All other private rays are L. Write ℓ for
the number of loose bases, those consisting of three L rays.

At a ray x let z count its centre mates in its own bases. Let q,r,s
count its **extra** neighbours of classes C,W,L respectively. Set

    m = q+r+s,       k = z+m+q,       u = z+q.

Write a = 0,1,2 for C,W,L. The number of bases containing a neighbour
of x equals k plus the number of bases through x, as in 021. In
particular, by [Rules 1′ and 2](../../notebook/22-colouring-rules.md),

    k ≤ 5−[a=0],       k(x)+k(y) ≤ 7 on each extra pair xy.

Of the bases containing a neighbour, exactly r+2q+z+2−a are non-loose.
Here 2−a accounts for the non-loose bases through x. The z other
bases through centre mates and the r+2q through extra neighbours of
classes W,C are all distinct. We only need the resulting inequality
r+2q+z+2−a ≤ 5 on line 1 where ℓ = 6.

An ordered pair of distinct centres has at most one common neighbour.
If it is an extra pair it has none. This gives the first of four sums,

    Σ U ≤ 12,          U = u(u−1) + [a=0] q,
    Σ (2−a)s ≤ ℓ(11−ℓ),
    Σ [a=2]s / 2 ≤ binom(ℓ,2),
    Σ [a=0]q / 2 ≤ b.

For the middle two, disjoint bases have at most one perpendicular
pair between them. Indeed there cannot be two zeros in a row or column
of their orthogonal transition matrix, and two zeros in distinct rows
and columns would force a further zero in one of those rows by row
orthogonality. An extra CL pair occupies two loose to non-loose base
pairs, and a WL pair occupies one. The third sum counts LL pairs.

For the last sum, join centres that share a base and let b be the
number of components minus one. Adding the extra pairs between centres
cannot create a cycle. There are only four centres. A triangle would
already be a listed base and a square is impossible.

## Three small certificates

Give the end of an extra pair going from a class a ray with value k
to a class j ray the integer price f(a,j,k). Use

    f(a,j,k) + f(j,a,t) ≤ 0    when 1 ≤ k,t ≤ 5 and k+t ≤ 7.

At each type (a,z) maximise the following expression over nonnegative
q,r,s satisfying the specified restrictions. At m = 0 omit the price
terms. Call the result w(a,z).

    h m − q f(a,C,k) − r f(a,W,k) − s f(a,L,k)
        − α U − β (2−a)s − γ [a=2]s/2 − δ [a=0]q/2.

All four multipliers are nonnegative. The prices sum to at most zero
over all ends. Summing the local bounds therefore gives

    2 h E ≤ Σ_x w(a_x,z_x) + 12α + ℓ(11−ℓ)β + binom(ℓ,2)γ + bδ.

All rows use the k bound. Row 1 also uses the non-loose base count on
line 1. Row 3 is conditional on no extra CC pair on line 4 or 5. There
we may require q = 0 at C and q ≤ 1 at W. Indeed, the graph of centres
joined by shared bases has two components, each of diameter at most
two. A W ray cannot have an extra neighbour in the same component as
one of its centre mates. This would give a triangle involving an extra
edge or a square. Two extra neighbours in the other component are
impossible for exactly the same reason.

| Row | h | α | β | γ | δ | w(C,0..3) | w(W,1..2) | w(L,0) |
|---:|---:|---:|---:|---:|---:|---|---|---:|
| 1 | 8 | 0 | 0 | 2 | 0 | 16, 8, 4, 0 | 24, 16 | 24 |
| 2 | 210 | 32 | 12 | 0 | 102 | 172, 72, −28, −174 | 504, 272 | 720 |
| 3 | 42 | 2 | 1 | 0 | 0 | 34, 20, 6, −7 | 105, 66 | 144 |

The prices are the three arrays at the top of
[check_prices.py](check_prices.py). Run `python3 -B check_prices.py` with
assertions enabled. This checks every price inequality and computes the
weights and totals directly with integers. Linear programming helped
find the prices and is unnecessary for verification.

| Line | ℓ | b | Row | Bound on E | Integer bound |
|---:|---:|---:|---:|---:|---:|
| 1 | 6 | 0 | 1 | 638/16 | 39 |
| 2 | 5 | 1 | 2 | 16774/420 | 39 |
| 3 | 6 | 0 | 2 | 16624/420 | 39 |
| 4, 5 | 5 | 1 | 2 | 16510/420 | 39 |
| 6 | 4 | 2 | 2 | 16372/420 | 38 |
| 7 | 3 | 3 | 2 | 16210/420 | 38 |
| 4, 5 with no extra CC | 5 | 1 | 3 | 3266/84 | 38 |
