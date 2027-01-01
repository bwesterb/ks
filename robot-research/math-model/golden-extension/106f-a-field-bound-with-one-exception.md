# A field bound and rigidity with one unsupported ray

Take the thirteen golden rays \(P\) of
[105b](../local-freedom/105b-first-irrational-angle.md), with
\(K=\mathbb Q(\phi)\). Let \(X\) be uncolourable, real and
of order at most 30, with all geometric constraints imposed.
Assume \(X\) contains \(P\) and exactly one outsider \(x\)
has no neighbour in \(P\). Assume each outsider is essential,
so deleting just that outsider permits a colouring. This
includes the ray-critical case. Without essentiality one can
first pass to a minimal uncolourable subfamily containing \(P\).
The ray \(x\) survives by
[106b](106b-the-thirteen-golden-planes.md).

**Theorem, using computer-assisted inputs.** The field \(F\)
of squared cosines has degree at most **64** over the rationals.
If \(x\) occurs on just one basis, the degree belongs to
\(\{4,8,16,32\}\). For a fixed labelled perpendicularity graph
there are only finitely many faithful placements up to isometry.

More precisely let \(J\) list the nonzero rows \(d\) of
[106](106-a-basis-after-conjugation.md) actually used by
fully supported outside bases. Then in the golden frame

\[
                   F=K(x,\sqrt d\colon d\in J),
\]

where \(K(x)\) uses projective coordinate ratios of \(x\).
When \(x\) is on one basis its generator can be omitted from
this formula, and \(4\phi-3\) is in \(J\).

## 1. Propagation and components

The field contains \(K\) by 105b. All projective coordinates
in this frame are over \(F\) by
[049b](../fields/049b-the-field-of-squared-cosines.md).
Conversely such coordinates together with \(K\) determine
all squared cosines by dot products. The fully supported
outside bases generate their indicated square roots by 106.

Consider the components on outsiders after removing \(x\).
A component with a fully supported outside basis is generated
from that basis, since a neighbour of a known outsider has
a second defining perpendicularity to a pole. A component with
a doubly supported ray is generated over \(K\) in the same way.
One having a neighbour of \(x\) is generated over \(K(x)\).

Any remaining component consists of disjoint mixed pairs with
possible extra contacts between their endpoints. Indeed each
vertex lies on a basis by essentiality, with a unique support.
There is at least one basis through \(x\), and its other
vertices are elsewhere, so the component uses at most fourteen
positions. If any member is outside \(K\) they all are, by
propagation. For every colouring of \(P\) remove pairs at
selected poles and apply
[106c](106c-six-independent-pairs.md) to the at most seven
remaining pairs. There is no triangle among the endpoints.
The selected endpoints have only their designated pole as
support. This component can therefore be restored to any
colouring of its complement, contradicting essentiality.
This proves the formula.

## 2. One basis and several bases

For one basis use [106e](106e-one-unsupported-basis.md).
In its proof either \(x\) is over \(K\) or its basis reaches
a fully supported outside basis by a path on the supported
outsiders. Thus \(K(x)\) adds nothing. The four possible
radicands in 106 have norms \(45,29,89,-19\), respectively.
Their rational square classes are independent. In particular
the corresponding square classes over \(K\) are independent.
The degree over the rationals is \(2^{1+|J|}\), with
\(1\le |J|\le4\).

For several bases through \(x\), take two. No two distinct
neighbours of \(x\) can have a common support, since they
would be the same common perpendicular of \(x\) and the pole.
Thus their four slots besides \(x\) have distinct supports,
say \(p,q\) and \(r,s\). Within each pair the supports are
nonperpendicular. As in
[049za](../fields/049za-two-bases.md), \(x\) satisfies two
conics, the first being

\[
          (p\cdot q)(x\cdot x)-(p\cdot x)(q\cdot x)=0.
\]

It is nonsingular. In Euclidean coordinates with the poles
\((1,0,0),(c,s',0)\) it reads
\(c(x_2^2+x_3^2)-s'x_1x_2=0\) with \(cs'\ne0\).
The conics are distinct. After division by the pole dot
product the trace of each quadratic form relative to the
metric is two. Proportionality would therefore give equality
of the products of the two linear forms up to scale, forcing
the same two poles.

Equivalently parameterise the first slot \(y\) on \(p^\perp\)
over \(K\). The second is \(z=q*y\) and \(x=y*z\), using
the common perpendicular of 106. Thus \(x\) has quadratic
coordinates in the parameter. Substituting into the second
conic gives a nonzero binary quartic, since the first conic
is irreducible and parametrised on infinitely many points
by this construction. Hence \([K(x):K]\le4\).

If \(4\phi-3\notin J\), no extension of the conjugate of
\(\phi\) to \(K(x)\) can be real. Otherwise extend it to
\(F\to\mathbb C\). Every basis would have a real slot at
this embedding, contrary to 106. In this case the degree
\([K(x):K]\) is two or four.

## 3. The last degree bound

For \(|J|\le3\) the formula immediately gives degree at most
64. Suppose \(|J|=4\) and write \(E=K(\sqrt d:d\in J)\).
A violation of the bound would require
\([E(x):E]>2\). In particular no \(K(\sqrt d)\) in the
list can lie in \(K(x)\), since \([K(x):K]\le4\).

The two bases through \(x\) use five positions, each over
\(K(x)\) and outside \(K\). In fact any slot in either
basis would recover \(x\) by using the support of the other
slot. Each of the four fully supported bases uses three further
positions. There can be no contacts between these five groups.
For a vector in \(K(x)\) perpendicular to an outsider in
\(K(\sqrt d)\), expansion in \(1,\sqrt d\) forces it to be
the common perpendicular of two independent \(K\)-vectors,
contrary to lying outside \(K\). The same proof separates the
four quadratic fields.

This accounts for all \(13+5+12=30\) positions. Each
supported slot in the groups has a unique support and no
mixed pair occurs, since the supports within any group are
distinct. Select \(a,b,c,d,g\) on \(P\), select \(x\), and
take in each of the other four bases a slot at an unselected
pole. Such a slot exists in each row of 106. This is a
colouring, proving the bound.

Finally fix the labelled graph and normalise its golden frame.
In finitely many projective charts the placement conditions
are polynomial equalities and inequalities. Every coordinate
is algebraic by the degree bound. A real semialgebraic set
of this kind with infinitely many points would have an infinite
coordinate projection, hence an interval by real quantifier
elimination. This proves finiteness. It leaves open whether
such a graph exists.
