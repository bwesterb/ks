# Coupling the colourings of different pieces

Take a finite family of distinct real rays in dimension three,
imposing every perpendicular pair and basis. Partition the rays
into disjoint pieces so that every basis is wholly inside one
piece. Edges between pieces will be called crossings. Let q be
their number. We count pairs of rays once, even if a ray is in
several bases. No connectedness assumptions are needed.

## 1. One common direction

**Theorem.** Suppose each piece i admits the marginals of
[084](084-half-the-squared-projection.md) with its own constant
\(s_i\in[0,1]\). If the family is uncolourable, then
\[
  \sum_{\substack{x\perp y\ \mathrm{crossing}\\x\in i,\ y\in j}}
            (5-2s_i s_j) \ \ge\ 45.                         \tag{1}
\]
The inequality is **strict** if even one crossing has
\(s_i s_j>0\).

In particular, when every ray belongs to a basis, the following
numbers of crossings are necessary by 084. Each row allows any
number of pieces.

| Maximum size of a piece | Minimum required q |
|---:|---:|
| 7 | 16 |
| 8 or 9 | 11 |
| 10 | 11 |
| 11 through 16 | 9 |

The table gives lower bounds. No sharpness is claimed for q.
In a ray-critical KS family each ray is automatically covered,
since a ray on no basis can always be given zero.

**Proof.** For any fixed unit u, sample a colouring of each
piece independently with the prescribed marginals
\(p_x(u)=(1-s_i)/3+s_i(u\cdot x)^2\), using unit rays.
Every outcome has a conflicting crossing. Thus we even have
the pointwise quartic test
\[
 F(u)=\sum_{\text{crossings }xy}p_x(u)p_y(u)\ \ge\ 1.         \tag{2}
\]
Averaging over the sphere gives (1). Indeed the second and
fourth moments of a coordinate of u are 1/3 and 1/5, by the
uniform distribution on [−1,1]. For two perpendicular axes the
mixed fourth moment is \((1/3-1/5)/2=1/15\). Thus the average
contribution of xy is \(1/9-2s_i s_j/45\). Only a polynomial
is being integrated, so a measurable choice of colouring
distributions is unnecessary.

To see strictness, equality in (1) would give \(F=1\)
everywhere by continuity. In each piece choose finitely many
poles and positive weights representing the uniform point
\(\mathbf1/3\) as a convex combination of their marginals.
For example three mutually perpendicular poles with equal
weights work. We need a single pole where all the colourings
used in these mixtures can occur at once.

For each piece consider the smallest face of its colouring
polytope containing \(\mathbf1/3\). A defining inequality
tight there is tight for every u, since its nonnegative slack
has zero spherical average. Every other defining inequality
has strictly positive slack for generic u, since its slack
is polynomial on the sphere and has positive average. Take a
common u avoiding the finitely many exceptional zero sets.
In every piece its marginals lie in the relative interior of
the indicated face. They can be realised giving positive
weight to all vertices of that face, by first reserving a
small weight for the average of those vertices.

At this pole every tuple of face vertices must give exactly
one conflict by (2) and independence. This includes all the
colourings needed for the uniform point, since a convex
combination on a face uses only its vertices. Hence independent
uniform marginals must also give exactly one conflict on
average. This forces \(q=9\), contrary to equality in (1)
when any product is positive. ∎

In particular ten crossings between pieces with \(s_i=1/2\)
are excluded by the strictness step. The raw average would
allow equality.

## 2. What must fail at nine crossings?

Here take two pieces A and B. Assume only that uniform thirds
are attainable on each. Let \(P_x=xx^\mathsf{T}\). For a piece
D, let \(V_D\) be the linear space parallel to the smallest
face above. Write
\[
 W_D=\{H\in\mathrm{Sym}_0(3):
       (\mathrm{tr}(HP_x))_{x\in D}\in V_D\},\qquad
 d_D=5-\dim W_D ,
\]
where \(\mathrm{Sym}_0\) denotes traceless symmetric matrices.
The number \(d_D\) counts the independent restrictions on
infinitesimal variations of the squared projections at uniform
thirds. Each basis sum is automatically constant under such
variations.

In this notation \(d_D=0\) exactly when some positive s works
on D in 084. One direction follows because the projectors
\(uu^\mathsf{T}-I/3\) span the traceless space and all the
marginals lie in the face. Conversely the uniform point has a
relative neighbourhood in the face and those projectors form
a bounded set.

**Theorem.** If the family is uncolourable with \(q=9\), then
\[
                         d_A+d_B\ge 2.                     \tag{3}
\]
For instance, on a side opposite one of at most ten covered
rays, at least two independent extra linear restrictions are
required. One implication \(x\Rightarrow y\) can supply only
one, the equality of the two marginals on the face.

**Proof.** Independent uniform thirds give exactly one expected
conflict, so every pair of face vertices gives exactly one
conflict. Indeed one can realise uniform thirds with positive
weight at every vertex of the corresponding face. Also each
ray can occur in at most three crossings. To see this, fix a
face colouring selecting that ray and average the other side
at uniform thirds.

Use the trace inner product on symmetric matrices. Set
\[
 S = \sum_{\text{crossings }xy} P_x\otimes P_y-I\otimes I
      \qquad(x\in A,\ y\in B).
\]
The constant-one identity extends to the two affine hulls
by separate affinity. Evaluating at uniform thirds and at
small perturbations from \(W_A,W_B\), then taking differences,
gives
\[
 S\ \perp\ (\mathbb R I+W_A)\otimes(\mathbb R I+W_B).
\]
Contraction by matrix multiplication sends S to \(-I\)
since \(P_xP_y=0\) at every crossing. This excludes \(S=0\)
and therefore excludes \(d_A=d_B=0\).

If \(d_A=1,d_B=0\), then \(S=H\otimes K\) for traceless
symmetric H and symmetric K. Contraction gives \(HK=-I\).
The positive semidefinite operator
\[
             \sum P_x\otimes P_y=I\otimes I-H\otimes H^{-1}
\]
has eigenvalues \(1-h_i/h_j\) on the tensor products of
eigenvectors of H. Any two eigenvalues of H of the same sign
are therefore equal, by using both orders. Up to scale H has
eigenvalues \(1,1,-2\). Write L for the last axis and U for
its perpendicular plane.

The operator vanishes on \(U\otimes U\) and \(L\otimes L\).
Each vector \(x\otimes y\) must be perpendicular to both
spaces, by positivity. Thus one endpoint is L and the other
is in U. On \(L\otimes U\) the operator is three times the
identity, of trace six. This gives six crossings at the
single A ray L, contradicting the bound of three. Interchange
the pieces for the last case. ∎

Both arguments are about a cut. They do not prove that a
family of any particular size has such a cut. A separate
ingredient is needed to turn them into an order bound.
