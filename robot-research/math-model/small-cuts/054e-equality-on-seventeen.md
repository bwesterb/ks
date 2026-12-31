# Seventeen real rays to force two equal bits

Suppose two distinct marked real rays in dimension three have
type {00,11}. Thus both values are attained and the bits agree
in every KS colouring. Count both marks in the size.

**Theorem, computer-assisted.** The minimum size is **17 rays**,
with no limit on the number of bases. At that order, imposing
all geometric bases and pairs, the only possibilities for the
absolute dot product p of unit representatives are

    p = 2/√5       or       √8/3 ≤ p < 1.

Every value indicated occurs. In the interval case there are
six geometric bases and the two Clifton gadgets of
[057b](../type-costs/057b-six-base-equality.md).
The isolated value comes from **eight** geometric bases, with
a unique unlabelled arrangement. The latter has integer
representatives and forces **two equal pairs at once**.

This also gives the lower bound on size and the same possible
overlaps for arbitrary sublists of the geometric constraints.
Indeed through seventeen rays both bits at each mark can be
realised with all constraints by [051](../connectivity/051-cuts-and-types.md).
So strengthening the list preserves the equality type.

## 1. Enumeration

The marks are nonorthogonal and covered by bases. Otherwise
11 would be forbidden or one of its two bits could be set
to zero alone. Remove all rays outside the bases. Every
colouring on the remaining rays extends over these by zero,
so equality persists.

Use the E rows of [054d §3](054d-balanced-three-ray-cuts.md).
This includes every pair in every covered graph through 17,
with no restriction on the degrees of the other vertices.
After the sign and interval filters we have the following
counts of marked graphs. These are counts before checking
actual existence.

| Rays | Bases | Pairs left | Further test |
|---:|---:|---:|:---|
| ≤15 | any | 0 | |
| 16 | 9 | 1 | First exclusion in §2 |
| 17 | 6 | 32 | 057b |
| 17 | 8 | 2 | One graph, §3 |
| 17 | 10 | 6 | Five first exclusions and one second exclusion in §2 |

The six-base case gives the full interval by
[057 §4](../type-costs/057-implication-and-equality.md).
For the other rows the following calculations use homogeneous
vectors. All named rays are distinct.

## 2. Two impossible configurations

Both use the same start. Require bases

    012,   034,   156,   278,   (3,9,10)

and pairs 5–9 and 7–10. Put 0,1,2 on the three coordinate
axes in order. With some nonzero real a,b,c the remaining
pairs in the three coordinate planes can be taken as

    3 = (0,1,a)     4 = (0,−a,1)
    5 = (1,0,b)     6 = (−b,0,1)
    7 = (1,c,0)     8 = (−c,1,0).

Ray 9 is (b,a,−1), the common perpendicular of 3,5. Ray 10
is (−1−a²,ab,−b). Its perpendicularity to 7 says

    abc = 1+a².                                                (1)

Suppose also that we have the bases (7,10,S), (6,U,R),
with U perpendicular to 8, and R perpendicular to S.
Taking cross products and using (1) gives

    U = (1,c,b),      R = (−c,1+b²,−bc),
    S = (−c,1,a(1+c²)),
    0 = R·S = b² − a²(1+c²).                                 (2)

**First exclusion.** If U is perpendicular to 4, then b = ac.
Equation (2) would give a² = 0. This forbids the indicated
fourteen-ray subgraph, even if other pairs are allowed.

**Second exclusion.** Suppose instead that we have the bases
(5,9,L) and (8,U,M), with L perpendicular to M. They give

    L = (ab,−1−b²,−a),       M = (b,bc,−1−c²),
    0 = a(L·M) = a²c² − (1+b²),

using (1). This contradicts (2). In the remaining ten-base
row the roles S,U,R,L,M are 12,13,14,11,15 in that order.
The contradiction does not need ray 16.

## 3. The other equality

Take the start through (1). Complete the configuration with
the following rows, one basis and two extra pairs per row.

| Basis | First pair | Second pair |
|:---|:---|:---|
| 4,11,12 | 11–6 | 12–7 |
| 5,13,14 | 13–4 | 14–8 |
| 6,15,16 | 15–3 | 16–8 |

Each row fixes its two new rays by cross products. The final
pair in each gives respectively

    b(1+a²) = ac,       bc = a(1+b²),       abc = 1+b².

Together with (1), the first and last force b² = 1, a² = 1.
The second then holds. Coordinate sign choices give a = b = 1
and c = 2. Thus the placement is unique up to isometry for
the displayed labels. The following are the remaining vectors.

| Ray | Representative | Ray | Representative |
|---:|:---|---:|:---|
| 9 | (1,1,−1) | 10 | (−2,1,−1) |
| 11 | (−1,−1,−1) | 12 | (2,−1,−1) |
| 13 | (1,−1,−1) | 14 | (1,2,−1) |
| 15 | (−1,1,−1) | 16 | (−1,−2,−1) |

All seventeen rays are distinct with exactly the specified
perpendicularities. There are sixteen colourings. The two
pairs forced equal are **0,8** and **1,7**, each of absolute
normalised dot product 2/√5.

Here is a direct proof. If 0,7 are selected then 3,4,10,12
are zero, so 9,11 are one, forcing 5,6 zero. This forces 1
in 156, contradicting 0 in 012. If 1,8 are selected then
5,6,14,16 are zero, so 13,15 are one, forcing 4,3 zero.
This forces 0, contradicting 1. Hence when 2 is zero the
choices in 012 and 278 are matched, and when 2 is one all
four other marks are zero.

## 4. Checking

Run the [checker](equal_seventeen.py) on the rows from 054d.

    python3 -B equal_seventeen.py /tmp/marked3

For the equality result alone it suffices to feed the
054d checker the generator output through order 17. The new
checker searches for injections of the fourteen-ray forbidden
subgraph, verifies the last ten-base and eight-base rows by
their full adjacency lists and checks all coordinates and
colourings of the eight-base example.
