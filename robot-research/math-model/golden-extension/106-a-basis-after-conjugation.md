# A basis that leaves the real field after conjugation

Let \(P\) be the thirteen rays of
[105b](../local-freedom/105b-first-irrational-angle.md), specified by the
required pairs and triples

    chl dim ghk gij af ak am be bj bl cf de ek fj lm.

Use its coordinates with \(c,h,l\) the axes, \(a=(1,1,1)\), and

\[
 K=\mathbb Q(\phi),\qquad \phi=(1+\sqrt5)/2,\qquad
 D=\operatorname{diag}(\phi,\phi^2,1).
\]

A support of a ray outside \(P\) is a neighbour in \(P\).
A ray is defined over a field if it admits a representative over it
in these coordinates. For the squared-cosine field of a family
containing \(P\) these coordinates are available by
[049b](../fields/049b-the-field-of-squared-cosines.md).

**Theorem.** A finite uncolourable family of distinct real rays
containing \(P\) must have a basis **all three of whose rays are
outside \(P\) and undefined over \(K\)**. In fact there is such
a basis with one of the following properties.

* At least one of its rays has no support.
* The three supports in order are \(c,d,j\) or \(c,d,k\), with
  two possible placements in either case. Every slot generates
  \(K(\sqrt{4\phi-3})\) over \(K\).

In particular, if every ray outside \(P\) is supported, the
squared-cosine field contains this specific quartic field. The
conclusion holds without a bound on the number of rays. It
strengthens the restriction on real embeddings in 105b by
locating a single basis where a conjugation fails. Only the
classification of supported placements in §2 uses computation.

## 1. A colouring from a complex embedding

Here is a general lemma. Fix coordinates over a real field \(F\)
for a finite family of real rays, with a positive definite metric
over \(F\). Suppose there is an embedding \(F\to\mathbb C\) taking
the metric to a **real** symmetric matrix \(J\) of signature
\((2,1)\), with two positive squares. Call a ray real at this
embedding if its image as a complex projective point admits a
real representative.

**Lemma.** There is an independent selection meeting every basis
with at least one real ray at this embedding.

Indeed use the bilinear and Hermitian forms

\[
  B(x,y)=x^TJy,\qquad H(x,y)=\bar x^TJy,\qquad h(x)=H(x,x)
\]

on the image vectors. Every \(B(x,x)\) is nonzero by injectivity.
The sign of \(h(x)\) is projectively well defined. If \(x,y\)
are perpendicular, \(x,\bar y\) are Hermitian orthogonal. They
cannot both have nonpositive \(h\) if one is negative, since the
Hermitian orthogonal complement of a negative line is positive
definite. If both have \(h=0\), they must be the same projective
line after this conjugation, since a totally isotropic subspace
has dimension at most one. Thus each null ray has at most one
null neighbour. It is distinct from its conjugate by \(B(x,x)\ne0\).

Select every negative ray and one from each adjacent pair of
null rays. This is independent. Consider a basis with a real
representative \(p\) for one member. If \(p\) is negative the
basis is met. If positive, choose real coordinates of signature
\((1,1)\) on its perpendicular plane. The other members have
representatives \((s,t)\) and \((t,s)\) in those coordinates.
Their Hermitian signs are opposite or both zero. Exactly one
is selected in either case.

For the theorem take \(F\) to be the field of squared cosines.
Extend the nonidentity embedding of \(K\) to \(F\to\mathbb C\)
by choosing algebraically independent images of a transcendence
basis and then extending algebraically. The new metric is real of
signature \((2,1)\). On \(P\) the selection is \(c,d,j,k\).
Uncolourability implies that some basis is missed. None of its
slots is real at this embedding. This argument works separately
for **every** extension of the specified embedding of \(K\).

## 2. A finite list for the fully supported case

In a basis \(x,y,z\) outside \(P\), choose any respective
supports \(p,q,r\). They must be distinct, since a repeated
support would be the third slot itself. Two perpendicular
supports would give a four-cycle. Write the inner product in
the metric \(D\) as a dot, and put \(u*v=(Du)\times(Dv)\)
using the ordinary cross product on the right. Then

\[
 x\perp p,\qquad y\parallel x*q,\qquad z\parallel x*r,\qquad
 (x\cdot q)(x\cdot r)-(x\cdot x)(q\cdot r)=0 .
\]

The last identity follows by projecting \(q,r\) onto \(x^\perp\),
where their projections are perpendicular. For \(a'=p*q\) and
\(b'=p*a'\) take \(x=t a'+b'\). The omitted direction \(a'\)
does not satisfy the identity since \(q\cdot r\ne0\), so this
gives a genuine quadratic. This is the reduction of
[049m](../fields/049m-dominating-nineteen.md) over \(K\).

Here are all support triples, sorted by the field \(K(\sqrt d)\).
All slots have exactly one support. Each triple on the first row
gives one basis and each on a later row gives two.

| \(d\) | Supports | Bases |
|---|---|---:|
| \(0\) | aci acj aeg aej ail ajl bdh bdk bfg bfk bhm bkm cei cej dfh dfk egl eil fgm fhm | 20 |
| \(6+3\phi\) | ace bdf | 4 |
| \(5+4\phi\) | aei bfh | 4 |
| \(9+8\phi\) | ael bfm | 4 |
| \(4\phi-3\) | cdj cdk | 4 |

Only in the last row is the conjugate of \(d\) negative.
In each nonzero row the quadratic has no root in \(K\), and
every slot generates the indicated field by the same
common-perpendicular operations in reverse. This proves the
theorem. In particular it would be insufficient to exhibit just
an entirely outside basis with irrational coordinates.

## 3. Verification

Run the standard-library [checker](golden.py) with assertions enabled.

    python3 -B golden.py

The checker takes all triples of pairwise nonperpendicular poles,
computes the discriminant \(\Delta\) and tests square roots in
\(K\) exactly. If \(\Delta\) is positive and nonsquare it
identifies the unique indicated row by testing \(d\Delta\)
for a square. Both real roots are checked for distinctness from
the poles, all perpendicularities and their precise supports.

For the square test the inputs are algebraic integers. Any square
root in \(K\) is an algebraic integer \(u+v\phi\) with \(u,v\)
integers. For input \(w\) the norm \(k\) of such a root satisfies
\(k^2=N(w)\). Try both signs. The identities
\((2u+v)^2=\operatorname{Tr}(w)+2k\) and
\(5v^2=\operatorname{Tr}(w)-2k\) give the only possibilities up
to overall sign. Multiplying back checks each candidate.
