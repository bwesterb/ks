# The first pair forced equal by basis parities needs 25 rays

**Theorem, computer-assisted.** On at most 24 distinct real
rays in dimension three, no mod-two sum of incidence rows
of orthogonal triples can have support of size one or two.
The bound is sharp. On **25 rays** a sum of sixteen basis
rows has support of size two.

Consequently through 24 rays one may prescribe any two
ray bits independently in addition to arbitrary basis
parities. Indeed the basis rows are independent by
[057zzam](057zzam-minimum-even-bases.md). The present
result says they remain independent after adjoining the
two unit rows.

In particular a proof by summing basis parities alone
cannot force two rays to have equal truth values below
25 rays. This concerns that method of forcing. The
exactly-one and perpendicular-pair rules contain more
information than their basis parities.

## 1. Separated terminals

Suppose there is a nonempty family with one or two odd
multiplicities. Minimise its number t of bases. One odd
multiplicity is impossible at this minimum, since deleting
a basis through that ray gives two odd multiplicities.
So there are two odd rays x,y, called terminals, and
t is even by summing the multiplicities.

No selected basis contains both terminals, since deleting
it leaves just one odd ray. Nor do x and y have a common
mate in selected bases. If (x,u,v) and (y,u,w) are such
bases, then v,w are distinct nonterminals by unique
completion. Deleting these two bases leaves odd rays v,w,
contrary to minimality.

Each basis thus contains at least two nonterminals.
In the bipartite incidence graph of bases and nonterminals
all degrees are at least two, so it contains a cycle.
Such a cycle uses at least five bases. Two distinct bases
cannot meet twice. Three distinct intersection rays forming
a triangle would give three copies of the same basis.
A square is impossible by uniqueness of the common normal.
Hence t ≥ 6.

## 2. Just seven profiles

Let n count covered rays, r the multiplicities and p the
number of private rays, those of multiplicity one. For x
write d for the sum of r(y)−2 over mates y, and let m
count its private mates. Here m ≤ 1 by §1.

Use the counting argument of [057zzam §1](057zzam-minimum-even-bases.md).
At a mate y each further basis through y supplies a pair
of endpoints. All 2r(x)+d pairs are disjoint, outside x
and its mates. Their squared projections on x sum to one
per pair. For unit representatives, t = Σ r(z)(x·z)²
by summing over the bases. Compared to counting every
endpoint twice, private endpoints lose strictly less
than one each, as none coincides with x. Thus

    n ≥ 1+6r(x)+2d,          t ≥ 5r(x)+2d−(p−m),

with the second inequality strict if p > m.

Since n ≤ 24 and d ≥ −1, all multiplicities are at most
four. Every fourfold ray requires d = −1, so it has a
private mate and its other mates are twofold. In particular
two fourfold rays cannot share a private mate, as they
would then be mates in its unique basis. Thus the number
k of fourfold rays is at most p. If k > 0 then t ≥ 17,
hence t ≥ 18. But the multiplicities give

    n = 3t/2 − 1 + p − k ≥ 26,

impossible. Thus k = 0.

Each terminal now has multiplicity one or three. At a
threefold terminal there is no private mate, d ≥ 0 and
p ≤ 1. Hence t ≥ 15, using strictness if p = 1. Together
with the formula for n this gives the following cases.

| Private rays | Threefold rays | Possible t | Corresponding n |
|---:|---:|:---|:---|
| 2 | 0 | 6, 8, 10, 12, 14 | 10, 13, 16, 19, 22 |
| 1 | 1 | 16 | 24 |
| 0 | 2 | 16 | 23 |

## 3. Graph and sign checks

The [generator](binary_pair.cpp) uses one vertex for each
basis. Install both terminals on disjoint vertex sets,
making each a clique including the singleton case.
Mark all those vertices. Fill the three ray slots per
basis by adding edges, one per twofold ray. Forbid edges
between marked vertices by §1. As in
[057zzav §3](057zzav-ternary-rank.md), new edges require
current distance at least four or disconnected endpoints.
At each step fill one deficient vertex in all ways,
treating as interchangeable the unmarked vertices still
isolated. At completion keep one graph per relabelling
key with loops recording the marks. The two terminal
sets are recovered as the two components induced by
the marks. Emit the graph on rays, joining each pair
in a listed basis.

The [second checker](binary_pair.py) uses the sign
equations of [057zzaj §1](../path-signs/057zzaj-signs-and-rank.md).
Only the path identities are needed, valid also at
degree two. Specifically for a wedge i,x,y let
W(i,y) = det(i,x,y), with middle ray unique. The
dot product D(i,j) on a three-step walk i,x,y,j
without immediate reversals is W(i,y)W(x,j).
Store wedge signs in increasing endpoint order, reversing
sign in the other direction. Equate product signs for
the same endpoints and use positive signs on returns.
This gives an affine binary system.

For i,j outside a basis B use

    −D(i,j) + Σ D(i,x) D(j,x) = 0,        x in B.

Discard zero terms. If all remaining signs are known
affine forms, compare each with the first. At least one
difference must be one when there is a term left. Reduce
these differences by the binary equations. If all vanish,
reject. If the remaining nonzero forms coincide, set
that form to one and repeat.

## 4. Eight polynomial contradictions

The remaining eight graphs each admit the following check.
Choose a basis x,y,z as the coordinate axes and rays p,q
outside the basis with p perpendicular to y and q to z.
They must have representatives (1,0,a) and (1,b,0) for
nonzero real a,b. Keep constructing rays with two earlier
neighbours by taking the cross product of those neighbours.
All representatives must stay nonzero by distinctness.
No factors are divided out.

Reject a zero vector or a required perpendicular pair
whose dot product polynomial has at least one term and
all terms have the same coefficient sign and the same
two exponent parities. Such a polynomial cannot vanish.
The checker picks the lowest available degree bound
first, adding bounds at each cross product, and tests
bounds up to 25. This limit only restricts the search
for witnesses. Unresolved graphs would raise an error.

## 5. Exact sharp example

Use the positive metric diag(6,2,1). Its conversion to
the standard metric is the coordinate scaling
(√6,√2,1). Write A through O for rays 10 through 24.
The sixteen bases are

    023 1KM 245 367 489 5AB 6CD 7EF
    8CN 9GH AEO BGI DHJ FIL JKL MNO

Use the coordinate axes for 0,2,3. Three further seeds
are

    4 = (1,0,√7−1),      6 = (−1,2+√7,0),      G = (0,1,2).

The [exact construction](binary_example.py) supplies
the order of cross products, multiplying by diag(1,3,6)
after each ordinary coordinate cross product to account
for the metric. It checks all pairs of rays in ℤ[√7].
There are exactly two extra perpendicularities, 0G and
1G, and the terminals 0 and 1 have absolute unit dot
product 1/3.

Only these two terminals occur oddly, each once. Every
other ray occurs twice. Summing the sixteen exactly-one
conditions modulo two shows that 0 and 1 agree. Including
both extra pair constraints leaves fourteen colourings with
terminal values 00 and four with 11.

## 6. Reproduction

Run in this directory with assertions enabled.

```sh
g++ -std=c++20 -O3 binary_pair.cpp -o /tmp/binary-pair
set -o pipefail
/tmp/binary-pair | python3 binary_pair.py
python3 binary_example.py
```

The graph counts for n = 10,13,16,19,22,23,24 are
0,0,1,9,95,25,430. The path equations reject 532,
the basis sign test rejects 20 and the polynomial
test rejects the last eight. Total runtime is under
a second on the development machine.
