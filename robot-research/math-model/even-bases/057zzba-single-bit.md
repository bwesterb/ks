# A bit forced by basis parities needs at least 29 rays

**Theorem, computer-assisted.** On at most 28 distinct real
rays in dimension three, the binary span of the incidence
rows of orthogonal triples contains no unit vector.

Through **30 rays** the only remaining possibility for a
unit vector at x is a sublist of **19 bases on 29 rays**.
In that sublist x occurs once and every other ray occurs
twice. Consequently the graph on the 19 bases joined at
shared rays has one vertex of degree two and eighteen of
degree three, and has girth at least five. It can be taken
connected. Existence of this last configuration is open here.

Equivalently, through 28 rays every consistent assignment
of basis parities extends with any one chosen ray bit set
either way. Indeed a linear functional takes both values on
a nonempty solution space exactly when it lies outside the
row span. The all-ones vector always solves the system with
every basis parity odd. The theorem concerns what follows
from those parities alone. An exactly-one rule or other
perpendicular pairs can give additional restrictions.

## 1. A minimal witness

Take a smallest sublist of t distinct bases whose incidence
sum modulo two is the unit vector at x. Let n count the
rays covered. They have multiplicities r(v), odd only at x.
The rows are independent over the binary field, since an
even sublist could be removed. In particular they are real
independent and the sublist is connected. By
[057zzay](057zzay-binary-pair.md), n ≥ 25. Thus more than
one basis is present. At most one ray is private, meaning
it occurs once. Fix a basis with no private rays. Using the
five independent traceless projectors from
[057zzav §2](057zzav-ternary-rank.md) gives t ≤ n−5.

As in [057zzay §2](057zzay-binary-pair.md), write d(v) for
the sum of r(w)−2 over the 2r(v) distinct mates of v.
Each further basis at a mate contributes a pair of endpoints
outside v and its mates, with no endpoint reused. The two
squared projections onto v sum to one per pair. Counting
rays and summing squared projections over all bases gives

    n ≥ 1+6r(v)+2d(v),              t ≥ 5r(v)+2d(v).

For the latter bound, charging every endpoint twice can
overcount by strictly less than one, as there is at most
one private ray and an endpoint is distinct from v. Round
up using integrality. Since d(v) ≥ −1, multiplicities are
at most five. In fact x has no private mate, so r(x) = 5
would need 31 rays.

Let r = r(x) and let k count fourfold rays. The rest are
twofold. Hence

    3t = r+4k+2(n−1−k),           n = (3t−r+2−2k)/2.

In particular t is odd. There are at least two nonterminal
rays per basis. The incidence graph between the bases and
these rays has minimum degree two, and hence a cycle. Two
bases cannot meet twice. A triangle on three different
intersection rays forces all three bases identical. A
quadrangle contradicts uniqueness of the common normal.
Thus t ≥ 5. When k > 0, the bound at a fourfold ray gives
t ≥ 20−2·[r=1].

## 2. Checking the lists

The [generator](singleton.cpp) runs over these profiles,
setting aside (r,k,t) = (1,0,19). It uses the graph on
bases from [057zzav §3](057zzav-ternary-rank.md), placing
x first, then the fourfold cliques, then the twofold edges.
Each clique joins vertices previously at distance at least
four or in different components. Each occupied slot is
recorded, including the private case by marking the bases
through x. During placement of fourfold cliques the current
mate excesses are lower bounds because only nonnegative
weights remain to be placed. The generator skips equivalent
unmarked isolated vertices and repeated labelled forms
under the [relabelling key](frame_profile.hpp). Equality of
keys implies isomorphism preserving the marked set. Every
clique of size at least three comes from one common ray by
triangle exclusion, so this preserves the partial incidence
structure. The final output gives the graphs on rays, using
only the edges of the listed bases.

The [sign verifier](singleton_signs.cpp) first uses the
three-edge path signs of [057zzaj](../path-signs/057zzaj-signs-and-rank.md).
Orientations are fixed there by choosing the product of
three wedge signs around each vertex of degree at least
three. If x has degree two, its two neighbours both have
degree at least four. After their orientations are fixed
one may still flip x, changing the sign of the wedge at x
without changing any of those products. Fix this wedge
positive. Enumerate all remaining sign assignments, at
most 13 free bits in this run. Propagate signs and test
magnitude order using [057zzam](057zzam-minimum-even-bases.md).
Here all sign survivors also pass the order test.

For a known nonzero dot product Dᵢⱼ between distinct rays
introduce the positive unknown Lᵢⱼ = −log |Dᵢⱼ|. For any
listed basis B expand

    −Dᵢⱼ + Σ_{k∈B} Dᵢₖ Dⱼₖ = 0.

Discard zero terms. If every remaining sign is known and
exactly one term is on one side, then its magnitude is
the sum of the opposite magnitudes. With a single opposite
term the logs are equal. With several, each has strictly
larger negative log than the lone term. Products give sums
of logs. Also use, for ordered bases (a,b,c) and (u,v,w),

    D_bv D_cw − D_bw D_cv − s D_au = 0,

where s is the product of the two orientation signs, known
from the wedge variables. This is the cofactor identity of
an orthogonal matrix. Use the same strict comparisons if
all three terms are known and nonzero. A diagonal entry
contributes zero negative log.

The [integer checker](strict_logs.hpp) first quotients by
the linear equalities. Its coordinates are initially a
subset of the positive variables. It then changes one
coordinate at a time to the value of a strict row with a
positive coefficient there. This is invertible, and every
new coordinate is still strictly positive in a solution.
The only contradiction accepted is a strict row with all
coefficients nonpositive in the current coordinates. No
convergence assertion is needed. A pivot limit or a size
limit leaves the case unresolved. Stored entries have
absolute value at most 2²⁶, and even a sum of 465 products
of two such entries fits in signed 64 bits. Strict rows use
at most four entries, with one additional denominator term
in the pivot update.

| Covered rays | Rejected by path signs | By basis signs | By log rows | Left |
|---:|---:|---:|---:|---:|
| 25 | 668 | 16 | 5 | 0 |
| 26 | 243 | 628 | 98 | 3 |
| 28 | 16,011 | 8,027 | 215 | 0 |
| 29 | 21,915 | 0 | 1 | 0 |
| 30 | 419,595 | 387 | 51 | 0 |

## 3. Three exact eliminations

The [final checker](singleton_end.py) treats the three
remaining graphs in generator order. The first three labels
of each seed below give a frame, set to the coordinate axes.
The next two are perpendicular to axes two and three
respectively. Distinctness from all three axes allows
representatives (1,0,a) and (1,b,0) with ab nonzero. In
the third graph the last seed is perpendicular to (1,0,a)
and distinct from axis two, so can be written (−a,c,1).

| Graph | Seed | Edges used for the final equations |
|---:|:---|:---|
| 1 | 1,2,3,4,6 | 16–19 and 20–16 |
| 2 | 22,20,23,18,11 | 6–14, 3–2, 9–4 and 1–8 |
| 3 | 18,10,17,9,12,13 | 24–15, 15–7 and 3–7 |

Every remaining ray is obtained by crossing two already
known neighbours. A polynomial common factor removed from
the three coordinates cannot vanish at a realization,
because the two neighbours must remain distinct. In graph
3 the first edge solves for c with denominator

    a⁴b⁴ + a²b⁴ + b⁴ + b² > 0.

Substitute this value and clear denominators. In the
remaining edge polynomials drop repeated factors and any
factor all of whose coefficients have one sign and whose
monomials have identical exponent parity in each variable.
Such a factor never vanishes for ab nonzero. All remaining
products use just X = a² and Y = b², both strictly positive.

In graph 1 the resultant eliminating Y is

    −2 X¹³(X+1)⁸ (X⁴+8X³+14X²+10X+1)
                  (5X⁴+69X³+94X²+22X+1).

In graph 2 take the gcd of the three resultants with the
first polynomial. It is X²(X+1)¹⁸. Neither allows X > 0.
In graph 3 the resultant is

    16 X³⁷(X+1)⁹(2X−1)(2X+1)²² (X²−X+1)²
       (X²+X+1)⁵ (3X²+3X+1)².

The only possible positive root is X = 1/2. There the
first remaining polynomial has strictly positive nonzero
coefficients as a polynomial in Y, excluding Y > 0.

This completes all 467,863 checked lists. In the set-aside
profile, deleting the basis at x would leave eighteen bases
on 28 rays whose incidence sum has exactly two odd rays,
perpendicular to one another. All other rays occur twice.

To replay with C++20 and Python with SymPy, from this
folder and with assertions enabled, run

```sh
g++ -std=c++20 -O3 singleton.cpp -o /tmp/singleton
g++ -std=c++20 -O3 singleton_signs.cpp -o /tmp/singleton_signs
/tmp/singleton | /tmp/singleton_signs > /tmp/last.g6
python3 -B singleton_end.py < /tmp/last.g6
```
