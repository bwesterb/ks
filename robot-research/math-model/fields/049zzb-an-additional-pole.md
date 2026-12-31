# An additional pole shared by several pairs

Let Z be the union of Yu–Oh and the twelve terminal
completions, as in [049zw](049zw-one-exceptional-pair.md).
Here the thirteen rays of Yu–Oh are the nonzero sign
vectors from \(\{-1,0,1\}^3\) up to sign, and the twelve
are signed permutations of \((1,1,2)\) up to sign. Work
over the reals in dimension three.

**Theorem, partly computer-assisted.** Let z be a further
ray. Take at most eight distinct rays outside \(Z\cup\{z\}\)
and prescribe pairs of perpendicular rays among them.
Assume their common normals lie in \(Z\cup\{z\}\).
In each pair at z, at least one endpoint must occur on
no other prescribed pair. Then one can hit every prescribed
pair by a pairwise nonperpendicular selection, provided
either of the following holds.

* z is rational.
* z is perpendicular to some member of Z.

In fact the only obstruction with neither condition has
eight positions and forces the ratios of the coordinates
of z to generate \(\mathbb Q(\sqrt5)\). The theorem allows
an endpoint of a pair at z to occur on pairs at other poles,
as long as its mate has no further requirement. As in 049zw
there is no prescribed initial selection to respect.

## 1. Minimal lists

If there is a failure, take a minimal failing sublist M,
drop unused endpoints and let H be the graph of all
perpendicularities remaining. As in 049zw §2, H is
connected, has minimum degree two and has no four-cycle.
No edge of M lies on a triangle in H, since its pole lies
outside H. Generate all such graphs and enumerate the
minimal hitting sets of the clauses of missed pairs over
all maximal independent sets. The graphs come from
[047](../interior/047-twelve-interior-rays.md).

The case of no pairs at z is excluded by
[049zp](049zp-eleven-pair-slots.md). If there is exactly
one pair at z and its endpoints both have degree one
in M, use 049zw on at most six other positions.

For a single pair xy at z where y has another prescribed
pair, let x be the endpoint of degree one in M. The
enumeration gives two facts. The graph \(H-x\) is connected,
and some vertex occurs on at least two of the remaining
pairs. That vertex lies in D, the 72 possible common normals
of two elements of Z lying outside Z. Try the four orbits
under signed coordinate permutations. Continue through
\(H-x\). Two known neighbours give a common normal. With
just one assigned neighbour use it together with any
possible pole in Z on a prescribed pair incident to
the new position. Check distinctness, exclusion from Z,
edges, nonedges and the prescribed poles. No placement
of \(H-x\) survives.

## 2. Two pairs at z

Endpoints on distinct pairs at z are nonadjacent and have
no common neighbour in H, since they already have z as
a common normal. Every endpoint on such a pair needs a
neighbour in H besides its own mate. These neighbours
are all distinct, so there are at most two pairs at z.

The finite list has the following form when there are two.
The four further positions are a path in the order
\(c,a,b,d\). All three of its edges are prescribed.
The first pair at z has contacts to c and b respectively,
and the second has contacts to a and d.

The inner positions a,b are in D. Try the ordered choices
with \(a\perp b,\ a\times b\in Z\) and take all choices
in Z for the poles of ca and bd. The 48 ordered paths
give the following simple geometry. Take primitive integer
representatives for a,b and a primitive common normal h.
Then
\[
 |a|^2=|b|^2=5,\qquad |h|^2=1,\qquad
 c\sim b+5h,\quad d\sim a+5h
\]
after sign choices. For either sign, no member of Z is
perpendicular to both h and \(a\pm b\).

## 3. The quadratic pole

Use the orthonormal coordinates \(a/\sqrt5,b/\sqrt5,h\)
and write \(z=(u,v,w)\). The contacts in §2 imply
\[
  (z\times c)\cdot(z\times b)=0,\qquad
  (z\times a)\cdot(z\times d)=0.
\]
Thus
\[
  u^2+w^2=\sqrt5\,v w,\qquad
  v^2+w^2=\sqrt5\,u w.
\]
In particular \(w\ne0\). Set \(w=1\), so \(u,v>0\).
Subtracting gives
\((u-v)(u+v+\sqrt5)=0\), hence
\[
 u=v=\frac{\sqrt5\pm1}{2},\qquad
 z\sim h+\frac{5\pm\sqrt5}{10}(a+b).
\]
The two rational directions on the right are independent,
so their irrational coefficient is recoverable from the
coordinate ratios of z. Nor can z have a neighbour in Z
by the last check in §2. This proves both conclusions.

For an actual obstruction take
\[
 h=(1,0,0),\quad a=(0,1,-2),\quad b=(0,2,1),\quad
 c=b+5h,\quad d=a+5h
\]
and either displayed value of z. Use the three consecutive
pairs of the path and the two pairs in the equations above.
Indeed \(a\times b\sim h,\ c\times a\sim(1,-2,-1)\)
and \(b\times d\sim(1,-1,2)\) are old poles.
The four new endpoints \(z\times t\) for \(t=c,b,a,d\)
are irrational since each t lies outside
\(\operatorname{span}(h,a+b)\), and they are distinct.
For the latter claim, two coincident endpoints would put
z in the rational plane of the corresponding two t's.
This plane would contain \(h,a+b\), which is impossible.
Selecting a would require d and block the second pair
at z. Selecting b would require c and block the first.
One of a,b is required, so the list fails.

## 4. Verification

From this directory run the [checker](yu_extra_pole.py)
with Python 3 and a C++20 compiler.

~~~sh
python3 -B yu_extra_pole.py
~~~

| Order | H | M | Single with another incident pair | Placement nodes | Double |
|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 1 | 0 | 0 | 0 |
| 6 | 3 | 0 | 0 | 0 | 0 |
| 7 | 10 | 3 | 4 | 284 | 0 |
| 8 | 28 | 10 | 24 | 19,832 | 2 |

Smaller orders are impossible since H has minimum degree
two and every vertex lies on an edge outside triangles.
The two entries for double pairs give the same unlabelled
pattern.
