# Four placements beyond a closed set

Use the full perpendicularity graph of a **ray-critical**
uncolourable set X of at most 31 distinct real rays in
dimension three. Let Q be any set closed in X under taking
the common perpendicular of two members when it occurs in X.
Write H for the graph on the \(h=|X\setminus Q|\) outsiders.
Equivalently each outsider has at most one neighbour in Q,
called its support if present.

**Theorem, partly computer-assisted.** Suppose \(h\le8\).
Given a fixed placement of Q over a real subfield F,
there are at most **four placements of the labelled
outsiders**, and each has degree at most four over F,
with just the following possible exception.

* There are six outsiders. They form two disjoint triangles
  and one edge between the triangles. The ends of this edge
  have no support. The four remaining vertices have supports,
  all forced to one in Q. The two supports at each triangle
  are distinct. Supports at different triangles may coincide.

The exception requires at least 30 rays in X. With four
distinct supports this is the matching partition of
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md).
With two or three distinct supports the cut need not be a
matching.

If \(h=7\) and \(|X|\le30\), two placements and a single
quadratic step suffice. If \(h\ne7\), apart from the stated
exception, **a tower of at most two quadratic extensions**
suffices. A placement is counted as a choice of projective
directions, without any further identification. No minimality
of cardinality is needed.

This applies, for instance, to the closure of any starting
set of rays generating all but eight by cross products.
Each generated ray is already over the field of the starting
set.

## 1. Reduction to two seven-vertex graphs

We can assume \(h>0\). Q is colourable by criticality,
and no colouring extends. Each outsider lies on a triangle
and has degree at least three in X. Use the matching M,
roles and bit strings from [049zi](049zi-unavoidable-pairs.md).
Recall that a matched edge has a common support, a role is
one such edge or one unmatched vertex, and the bit on a role
says whether its support is selected.

At \(|Q|\le23\), each member of Q is omittable by
[057zzg](../large-stars/057zzg-always-assign-zero-on-23.md).
Then 049zi applies, giving at most two quadratic steps
and only one for \(h=7\). The placement count follows as
well. One may use the same successful order of generation
in every realisation since only adjacencies enter it. Each
of its triangle steps gives at most two placements. This
settles \(h=8\) in all cases and excludes the six-vertex
exception whenever \(|X|\le29\).

At \(h\le7\) we use a small check allowing arbitrary forced
ones in Q. Enumerate H and M as in 049zi. Try every set W
of vertices with absent supports. These are unmatched and
of degree at least three in H. Keep all nonextending bit
strings with zeros on W. This list must be nonempty.

**Deletion test.** For every vertex v of H, some bit
string on the list must allow a colouring after deleting v.
This follows by taking the restriction to Q of a colouring
of \(X\setminus\{v\}\). For this test use all remaining H
triangles and all remaining edges of M with zero bit,
requiring an independent set meeting all of these. Forbid
every vertex on a role with bit one, even if its matched
partner was deleted.

Run the triangle and common perpendicular generation test
of 049zi §3. The [checker](closed_fields.py) uses the same
[role routines](closed_pairs.py) as 049zi. In this directory
run

```sh
python3 -B closed_fields.py
```

Here are the counts, using all labelled M and W on each
representative of H.

| h | Triangle steps | Nonempty list | Also passes deletions |
|---:|:---|---:|---:|
| 3 | 1 | 1 | 1 |
| 5 | 1 | 1 | 1 |
| 6 | 1 | 4 | 2 |
| 6 | 2 | 3 | 3 |
| 6 | Stuck | 1 | 1 |
| 7 | 1 | 28 | 6 |
| 7 | 2 | 4 | 0 |
| 7 | Stuck | 5 | 2 |

The stuck case at six vertices is exactly the exception
in the theorem. If any of the four leaf supports is
unselected, one can take that leaf and the bridge endpoint
at the other triangle. Thus all four must always be selected.

In the two remaining cases the checker gives the graphs below.
An H edge written as a pair of digits specifies both endpoints.
The listed support labels on H vertices are old rays.

| Case | H triangles | Other H edges | Support labels | Always selected | Always unselected |
|---|---|---|---|---|---|
| A | 236 | 05, 06, 14, 16, 45 | p on 0,5 and q on 1,4 and r on 2 and t on 3 | r,t | p,q |
| B | 056, 146 | 23, 25, 34 | p on 0 and q on 1 and r on 2,3 and s on 6 | p,q,s | r |

The labels on the vertices of either row are distinct
as old rays except for the indicated repetitions. In A
the two selected labels are distinct by the triangle,
the two unselected ones by the edge 45. In B the
three selected labels are distinct since any two of their
vertices are adjacent or have a common neighbour. The
always-selected and always-unselected labels are disjoint.

## 2. A triangle at a pentagon

In case A let z be the direction at vertex 6.
Write \(P_u\) for orthogonal projection onto \(u^\perp\),
so that \(P_u z=z-u(u\cdot z)/(u\cdot u)\).
The directions at 2 and 3 are the common perpendiculars
of z and r, z and t respectively. Thus
\[
    A(z)=(r\cdot z)(t\cdot z)-(r\cdot t)(z\cdot z)=0 .
\]
This is the triangle conic of
[057zzr](../large-stars/057zzr-two-bases-over-a-field.md).
The direction at 0 is the common perpendicular of p and z.
The direction at 5 is then \(P_p z\), since it must be
perpendicular to both p and vertex 0. Likewise vertex 4
is \(P_q z\). Hence
\[
                    B(z)=(P_p z)\cdot(P_q z)=0.
\]
Every other position is now determined by z.

The labels in each of the pairs p,q and r,t are distinct
and nonperpendicular. For p,q perpendicular the edge 45
would give a four-cycle. For r,t use either the edge 23 or
their simultaneous selection. To compare spectra only,
orient unit representatives so \(c=p\cdot q>0\),
\(d=r\cdot t>0\). Both are strictly below one.

The eigenvalues of B on \(p+q,p-q\) and their common
normal are respectively
\[
                 -c(1-c)/2,\quad c(1+c)/2,\quad 1 .
\]
Those of \(-A\) in the corresponding directions for r,t are
\[
                 -(1-d)/2,\quad (1+d)/2,\quad d .
\]
Both forms are nonsingular, each with one negative eigenvalue.
The ratio of the sum of the two smaller absolute eigenvalues
to the largest is c for B and one for \(-A\). Thus the forms
are not proportional. By §4 there are at most four possible z
and each has degree at most four over F.

## 3. Two triangles and a matched pair

In case B let z again be vertex 6, now in \(s^\perp\).
The directions at 0 and 1 are determined from z and the
supports p and q. The directions at 5 and 4 are therefore
given by the homogeneous quadratic expressions
\[
     u=(z\cdot z)p-(p\cdot z)z,\qquad
     v=(z\cdot z)q-(q\cdot z)z.
\]
Vertex 2 is the common perpendicular of r and u, and
vertex 3 that of r and v. Their perpendicularity gives
a binary quartic on \(s^\perp\),
\[
                   (r\cdot r)(u\cdot v)-(u\cdot r)(v\cdot r)=0 .
\]
It is nonzero. To check this polynomial identity, take real
orthonormal vectors e,f spanning \(s^\perp\) and substitute
the formal complex vector \(z=e+\mathrm i f\), extending the
dot product bilinearly. Since \(z\cdot z=0\), the left side is
\[
                  -(p\cdot z)(q\cdot z)(r\cdot z)^2.
\]
A real vector with zero dot product against this z must be
parallel to s. All three factors are therefore nonzero.

Thus again z has at most four possibilities, each of degree
at most four. The substitution above is used only to test
nonvanishing. All placements under consideration are real.

## 4. Elementary degree argument for two conics

Let two nonsingular ternary quadratic forms over F be
nonproportional. Pick a coordinate axis over F on which
the first form is nonzero and call its coordinate t.
In an affine chart on the other two coordinates write u
for their parameter. The first equation is quadratic in t
with constant nonzero leading coefficient. Eliminating
the square of t from the second yields
\[
                   a(u)t+b(u)=0,\qquad
                   \deg a\le1,\quad \deg b\le2 .
\]
The two polynomials cannot both vanish identically.

If a vanishes at a solution, then b vanishes there too,
so u has degree at most two and t adds at most a quadratic
step. At the other solutions substitute \(t=-b/a\) into
the first equation and multiply by \(a^2\). The resulting
polynomial has degree at most four. If a is nonzero as a
polynomial then this substitution polynomial is nonzero.
Indeed an identity would give a rational function root
of a monic polynomial over \(F[u]\), hence a polynomial
root by reducing the fraction to lowest terms. That would
factor the first conic, contradicting nonsingularity.

These arguments in two affine charts give finiteness of
the projective solutions and the stated degree bound.
For the count, rechoose the axis outside the finitely
many projective lines joining two distinct real solutions
and choose one chart containing them all. This is possible
over the infinite field F. Distinct solutions now have
distinct u. If a is identically zero the polynomial b gives
at most two choices. Otherwise the nonzero substitution
polynomial also vanishes whenever \(a=b=0\). It accounts
for every solution with at most four roots.
