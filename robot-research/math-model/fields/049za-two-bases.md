# An unsupported ray on two bases

Let Y be the thirteen Yu–Oh poles and let A be r further distinct
real rays, \(r\le18\). Suppose the orthogonality graph on A is
connected. Exactly one ray \(x\in A\) has no perpendicular in Y.
All others have at least one such support. Assume x belongs to
**at least two bases** in A.

**Theorem, computer-assisted.** The number \(\ell_A\) of
body-selecting colourings of Y lost upon adjoining A satisfies

\[
                           3\ell_A<2r .
\]

Thus a system through order 31 containing Y and exactly one
unsupported outsider on two or more bases is colourable.
Use this theorem in its component and [049z](049z-sharp-losses.md)
on the remaining outsiders. The sum of the losses is strictly
less than twelve, so some colouring of Y selecting a body
extends to the entire system. The same argument works if
there are several components as here, each with its own
unsupported outsider, and all other outsiders are supported.

The first step gives a separate geometric result with **no**
order bound. If a ray unsupported by Y has two bases through
it with both other slots supported in each, there are exactly
**ten** possibilities for that ray up to signed coordinate
permutations. Nine are cubic and one is quartic. In one cubic
case three such bases are possible, in all the others only
two. No supported path of contacts from x can reach any
supported outside basis or any ray with two supports.

## 1. Finding the positions of x

For an outside basis \(x,y,z\), choose supports \(p,q\in Y\)
of y,z respectively. These supports are distinct. A common
support would have to be x. They are nonperpendicular as
otherwise \(p,y,z,q\) would form a square. Thus

\[
     y\parallel p\times x,\quad z\parallel q\times x,\quad
     B_{pq}(x):=(p\cdot q)(x\cdot x)-(p\cdot x)(q\cdot x)=0.
\]

Similarly take supports r,s at a second basis through x.
All four supports are distinct, since a repeated one would
give the same perpendicular to it and x.

Let \(a=p\times q,\ b=p\times a\). The position a is in Y
for every nonperpendicular pair p,q, by the list of double
supports in [049s §1](049s-dominating-yu-oh.md#1-three-kinds-of-outside-requirement).
Use the parametrization

\[
 y(t)=ta+b,\quad z(t)=q\times y(t),\quad X(t)=y(t)\times z(t).
\]

This covers the whole plane of choices for y except a.
The equation \(B_{rs}(X(t))=0\) has degree at most four.
It is nonzero for every choice tested. Try the first unordered
pair up to signed coordinate permutation, then every disjoint
second pair. For the first pair its two squared lengths in
the primitive height-one coordinates characterize the orbit.
Indeed the five possibilities are axis with plane or body
diagonal, two plane diagonals from different coordinate planes,
a plane and a body diagonal agreeing in relative sign on the
two shared coordinates, and two distinct body diagonals.

The [generator](yu_double.py) uses the following exact tests.

1. Factor the polynomial over the rationals. For a primitive
   linear factor the constant and leading coefficients divide
   those of the polynomial. Remove zero roots first. For a
   remaining quartic with no linear factor, it suffices to
   try primitive quadratics. Their values at 1 likewise divide
   the value of the quartic at 1. Together with the constant
   and leading coefficients this determines the quadratic.
   Use Sturm's rule at the two infinities to retain factors
   with real roots.
2. For each such factor f test identities by reduction modulo
   f. Reject any x perpendicular to a pole, or for which
   \(u\times x,v\times x\) coincide as rays for distinct
   \(u,v\in\{p,q,r,s\}\). The second test is
   \(x\cdot(u\times v)=0\). The remaining x genuinely give
   the two bases. For either chosen pair its two perpendiculars
   to x are orthogonal by the equation above. Neither belongs
   to Y, as x has no support.
3. For each survivor form the row space D of the matrix
   whose nine columns give the products \(X_i(t)X_j(t)\) in
   the power basis modulo f. This space tests all homogeneous
   quadratic identities of x. Identify D up to signed coordinate
   permutations, using ordinary exact row reduction.

There are 52 surviving cubic and three quartic factor occurrences,
grouped into nine and one row-space orbits. In each survivor the
three coefficient vectors of \(X(t)\) are independent. In
particular x has rationally independent coordinates, and its
coordinate ratios generate the field of t by inverting that
matrix. Up to change of coordinates, every x in an orbit has
the same support pairs giving bases. To find them test
\(B_{uv}\) for all nonperpendicular pairs \(u,v\in Y\).
Their endpoints are all distinct, by the rational independence.

To see that each row-space orbit is one actual orbit, work
over the complex numbers. All the conjugate points \(X(t_i)\)
from a representative f lie on the rational conic parametrized
by \(X(t)\), with no three collinear since the coefficient
matrix is invertible. Every conic through these points gives
a coefficient vector annihilating D, by the invertible
Vandermonde matrix of the roots of f. Thus any other point
with this same D lies on every such conic. For three points,
the three products of pairs of sides of their triangle have
only the vertices in common. For four points, two different
partitions into pairs give two reducible conics intersecting
only at the four points. So the other real point must itself
be a real conjugate. Each cubic representative has one real
root. For the quartic representative one gets

\[
 f=t^4-3t^3+t^2-3t+1,\qquad
 X(t)\parallel(t^2-t+1,t^2+t,1+t).
\]

Its two real roots are reciprocal, interchanging the last
two coordinates.

## 2. Separating the supported components

No neighbour of x supported by Y has coordinates over
\(\mathbb Q(\sqrt5)\) up to rescaling. Indeed it is
\(u=p\times x\) for some \(p\in Y\). Repeat the row-space
rank test of §1 using u for each p. Rank three suffices,
since coordinates over a quadratic field have pairwise
products spanning at most two rational dimensions, even
after common rescaling. In the sole lower-rank case, in
the representative coordinates of the checker,

\[
       u=(a,b,b),\qquad 3b^2=a^2+ab.
\]

Thus \(a/b\) has discriminant 13. In particular it does
not lie in \(\mathbb Q(\sqrt5)\).

Along any edge of supported outsiders the second ray is
the cross product of the first with a support of the
second. The same holds in reverse. Thus the exclusion
of this field propagates through all of A except x.
By 049s §1, A has no doubly supported positions and no
supported outside bases. Every basis involving A either
passes through x or consists of two outsiders paired at
their unique supporting pole. The latter pairs are disjoint.

## 3. First try selecting x

Fix one of the ten cases and a subset of at least two of
its possible bases through x. Include these actual bases in a
known set, comprising x and the positions \(p\times x\)
for a set of poles P of size four or six. Fix also a
body-selecting choice S on Y.

Try selecting x. Only pairs at unselected poles still need
to be met. Whenever a selection v blocks one endpoint u of
such an unmet pair at p, its other endpoint w is forced,

\[
                   u\parallel p\times v,\qquad
                   w\parallel p\times u .
\]

Start from x, taking all such forced selections. If there
is no conflict after exhausting these steps, every remaining
active pair has both endpoints available. Neither endpoint
lies on a known x basis. Hence at most six such pairs remain,
since \(r-(1+|P|)\le13\). Their poles omit the body diagonal
of S, so [049r](049r-six-independent-pairs.md) completes the
selection.

Failure therefore gives a path starting at x and ending
in a selection perpendicular to an earlier one on the path.
This is the single-path argument of
[049s §3](049s-dominating-yu-oh.md#3-generating-new-positions).
The forced selections form a tree rooted at x. Follow one
branch to a conflict and then the other backwards by taking
the opposite endpoint of each pair. The path closes at its
common ancestor. The pairs are distinct. There can be at
most eight steps, since x is outside all pairs and \(r\le18\).

Enumerate these paths using the row space D. A new pole must
be unselected and, after the first step, distinct from and
nonperpendicular to the previous pole. Equal poles could
force only the same pair. Perpendicular poles on adjacent
steps would give a square. At a pole p a pair contributes
two new positions, except when \(p\in P\) and an endpoint
is perpendicular to x. Then that endpoint was already known,
so only one position is new. The checker identifies repeated
pairs at the same pole by a perpendicularity test in their
common plane. Each endpoint generated is outside Y and has
only its indicated support. This follows at the first step
from §2 and at later steps by invertibility of the projection
between planes with nonperpendicular normals, and the same
field exclusion.

An option is the set of extra positions on a path witnessing
failure with x selected. Form all unions of these options,
keeping the total size \(k\) including the known x bases at
most eighteen. A repeated union needs only one visit. For a
union K, let M comprise **all** choices S with at least one
option contained in K, and put \(L=|M|\). Any real obstruction
to the claimed bound is represented by some such union. Indeed
take the options witnessing failure with x selected for all
choices actually lost. Then

\[
                       2k\le2r\le3\ell_A\le3L .
\]

## 4. Restoring x with value zero

Across 10,721 recursive calls to the union search, precisely
three distinct unions require a further test \(2k\le3L\).
In each, add all possible mates to the known x-basis endpoints
at their poles, regardless of cost. Call the enlarged graph G.
This covers every possible remaining basis except for any
whole pair with both endpoints new. Solve the extension
problem for each choice in M on G with x left zero.

| k | L | Further positions possible by \(2r\le3L\) | Failures on G with x zero |
|---:|---:|---:|---:|
| 7 | 6 | 2 | 0 |
| 8 | 6 | 1 | 0 |
| 12 | 8 | 0 | 1 |

If no whole pair remains, these bounds give \(3\ell_A<2r\),
since one may restrict a successful colouring and restore
any ray in no basis with value zero.

In the first row there might be one further whole pair.
Take a successful colouring on G. If the pair at p is active
and cannot be met, some selected ray v of G outside Y must
block an endpoint. Its support differs from p and is
nonperpendicular to p, by the pair and square arguments
above. Try the pair \(p\times v,\ p\times(p\times v)\)
for every such v,p, even allowing unselected v. In each of
the 66 trials the number of failures in M on the enlarged
graph, still with x left zero, is strictly less than six.
A pair absent from this list presents no difficulty for any
of the successful choices. This finishes the proof.

## 5. Verification

In this directory run

```sh
g++ -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
    -fno-sanitize-recover=all yu_double.cpp -o /tmp/yu_double
python3 -B yu_double.py | /tmp/yu_double
```

The [checker](yu_double.cpp) represents positions as matrices
A acting on x. For each matrix Dᵢ of the row basis in §1,
test the dot product of \(Ax,Bx\) by contracting the entries
of A with those of \(BD_i\). All contractions must vanish.
The analogous cross product test compares rays. All operations
in the checker are integral, with denominators in each row
cleared by the generator. The run takes about five seconds.
