# Which two deletions can break Conway–Kochen rigidity?

Take the full graph of the real
[Conway–Kochen 31](../../experiments/local-minimality/ck31.txt).
A placement uses distinct real rays in dimension three, respecting
the remaining edges. Extra perpendicularities are allowed. Rigidity
here means uniqueness up to a common isometry **with labels fixed**.

**Theorem, partly computer-assisted.** Delete any two vertices,
or any two edges. The remaining graph is rigid if and only if

* every remaining vertex has degree at least two, and
* no two degree-two vertices are adjacent.

It is also rigid after **every single vertex or edge deletion**.
In particular 445 of the 465 two-vertex deletions and 2,473 of
the 2,485 two-edge deletions are rigid. No colourability
assumption is needed. This concerns the strength of the
geometric constraints left in a graph derived from CK31.

The last three positive cases use a hand argument. It gives
another rigid part on **17 vertices** containing a Petersen
graph and only one of the three coordinate axes. With a
slight change, a second rigid part uses 19 vertices.

## 1. Tests

A ray of degree at most one can move without changing any required
orthogonality. For adjacent degree-two rays i,j with remaining
neighbours x,y respectively, move i in x⊥ and take j in the
direction y × i. This works locally since y and i are distinct
at the original placement. In both arguments the other rays
stay fixed, so these are genuine motions.

Run [ck_deletions.py](ck_deletions.py) with assertions enabled.

    python3 -B ck_deletions.py

The checker starts with the integer coordinates, using zero-based
row numbers after the header. Each case takes the first applicable
column. The two positive tests are those of
[049j](049j-two-forced-halves.md), first using the reflections and
then independently the products of sines. The existence part is
automatic by restriction of the given coordinates.

| Deletions | Low degree | Adjacent degree two | Reflections | Products | Remaining |
|---|---:|---:|---:|---:|---:|
| One vertex | 0 | 0 | 30 | 1 | 0 |
| Two vertices | 12 | 8 | 373 | 69 | 3 |
| One edge | 0 | 0 | 71 | 0 | 0 |
| Two edges | 12 | 0 | 2,373 | 100 | 0 |

The three remaining deletions remove two of the three standard
axes 0,3,15. In each, the checker verifies that the ten rays in
the Petersen graph below generate the remaining 29 by taking
common perpendiculars. We prove that the weights in their
Petersen representation must all be equal.

## 2. A fixed labelling of a Petersen graph

Index four rays Uᵢ by i in {A,B,C,D}. The six remaining rays
Bᵢⱼ of the Petersen graph are the common normals of the two U
with indices **outside** {i,j}. Each Bᵢⱼ is perpendicular to
the B with complementary indices.

Apply the rescaling in
[067e §1](../frame-cubics/067e-four-weights.md). The argument
works on a Petersen subgraph even if extra edges are allowed.
Indeed any two of the U have a length-three path between them
in this subgraph, so cannot be perpendicular. For clarity,
between U_A and U_B use B_BC and B_AD. The order of the four U
will matter here, so **do not change the distinguished symbol**
in the positive-sign case of 067e.

Rescaled, the four vectors have Gram matrix diag(dᵢ) + σJ for
σ = ±1. Put pᵢ = −σ/dᵢ. Then Σpᵢ = 1. For σ = −1 all four
pᵢ are positive. For σ = 1 one is positive and three negative.
Use H = {f : Σpᵢ fᵢ = 0} with metric −σΣpᵢ fᵢgᵢ. It is
positive definite since the four functions

    Uᵢ = 1ᵢ / pᵢ − 1

have the given Gram matrix of rank three. Here 1ᵢ is the
indicator of coordinate i. In this model Bᵢⱼ = Uᵢ−Uⱼ.
A vector f is perpendicular to Uᵢ when fᵢ = 0, and perpendicular
to Bᵢⱼ when fᵢ = fⱼ. No pᵢ+pⱼ vanishes, by the nonzero norm
of Bᵢⱼ.

Write Cᵢⱼ for the common perpendicular of Uᵢ and Bₖₗ where
k,l are the two remaining indices. Thus

    (Cᵢⱼ)ᵢ = 0,    (Cᵢⱼ)ₖ = (Cᵢⱼ)ₗ = 1,
    (Cᵢⱼ)ⱼ = −(pₖ+pₗ)/pⱼ.

Only specified C labels below are required. Write a,b,c,d
for p_A,p_B,p_C,p_D in that order.

## 3. Equations forcing equal weights

Assume a further triangle K,V,W with

    K ⊥ B_AB, B_CD,      V ⊥ C_DA, C_CB,      W ⊥ C_AC.

Assume also one of the following.

1. W ⊥ C_BD.
2. There is a ray Z perpendicular to K, C_AD, C_BC.

These two lists respectively require 17 and 19 distinct rays,
counting the original ten, K,V,W and the indicated further labels.

By K's first two perpendicularities its entries at A,B agree,
and those at C,D agree. Also K lies in the span of C_DA,C_CB,
since all are perpendicular to V. These vectors are

    (−(b+c)/a, 1, 1, 0),     (1, −(a+d)/b, 0, 1).

Thus K is proportional to their sum, giving

    (b+c)/a = (a+d)/b.                                          (1)

Using W or Z in place of V now gives respectively

    (b+d)/c = (a+c)/d,            or       (b+c)/d = (a+d)/c.    (2)

The mixed-sign case is impossible. Indeed complementary sums
have opposite signs in that case, since the one positive weight
exceeds the sum of all three negative magnitudes. Equation (1)
then needs one positive weight among a,b, while either version
of (2) needs another among c,d.

With positive weights, b > a would force d > c by (1). The
first version of (2) would then have larger numerator and
smaller denominator on the left. For the second version use
(b+c)/(a+d) = a/b < 1 and d/c > 1. Both are impossible.
Reversing the inequalities rules out a > b, so a = b and
c = d.

Now K⊥ in H consists of vectors (u,−u,v,−v). Set q = a/c.
The conditions V ⊥ C_DA and W ⊥ C_AC give, respectively,

    V = (1,−1,t,−t),    t = 1+2q,
    W = (1,−1,s,−s),    s = −q/(q+2).

Thus 0 = q+ts, so 1+2q = q+2, giving q = 1. All weights
are 1/4. The Gram matrix fixes the four U up to isometry
and all other indicated rays are common perpendiculars.
This proves the claimed rigidity on both small graphs.

## 4. The three instances

Here are the labels. The six B are ordered AB, AC, AD, BC, BD,
CD. The C columns specify DA, CB, AC first, then BD in case 1
or AD, BC in case 2.

| Surviving axis K | U in order | B in order | V,W | First three C | Further C | Z |
|---:|---|---|---|---|---|---|
| 0  | 9,11,19,21 | 10,14,4,2,16,20 | 24,27 | 26,28,23 | 25 | — |
| 15 | 9,21,19,11 | 4,14,10,20,16,2 | 6,5 | 8,22,23 | 12,18 | 7 |
| 3  | 19,9,11,21 | 14,2,20,10,4,16 | 30,13 | 18,8,28 | 22,12 | 29 |

The incidences can be checked directly in the integer file.
This covers all three remaining cases. The first 17-ray part,
on adding the two absent axes, is the 19-ray part used in
[024c](../single-centre/024c-conway-kochen-rigidity.md) at the
specific Conway–Kochen coordinates. Its rigidity here does
not require a count of the bases untouched by the axis.
