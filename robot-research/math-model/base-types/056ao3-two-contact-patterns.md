# Which positions can coincide in the two nine-triple patterns?

Use the nine labelled triples of
[056ao §1](056ao-three-full-triples.md) and its marked pole X,
with three full triples \(f,m,g\) and six binary triples
at \(A,\ldots,F\). Work over the reals in dimension three.
All triples are distinct and avoid X. In each binary triple
assume the unbarred slot has squared cosine at most \(1/2\)
with X.

Consider two patterns of required perpendicularities **between
disjoint original triples**. No other perpendicularities are
excluded.

* The ordinary pattern uses the table of 056ao §1.
* The merged pattern replaces \(m_2\perp D\) in that table by
  \(m_2\perp f_1,g_1\). Keep \(f_1,g_1\perp\bar D\).

**Proposition.** The only possible coincidence in either
pattern other than \(m_2=\bar D\) is \(H_B=H_D\). The
coincidence \(m_2=\bar D\) is mandatory in the merged
pattern and impossible in the ordinary one. All four
possibilities occur. In both patterns the argument in
056ao §1 rules out a colouring selecting X.

Thus the least orders including X are respectively 27 and 26.
At order 26 the only placements are the two quintic ones of
[056ao2](056ao2-quintic-poles.md). With 27 positions there
are two different possibilities for where the single shared
ray occurs.

## 1. Possible identifications

Two binary triples cannot share an active slot. The other
active slot is its unique mate in the plane through that
slot and X. Also active and horizontal slots cannot coincide.
Forbid identifications within a context and between contexts
linked by a required contact. If a formal square occurs, at
least one pair of opposite positions must coincide since two
distinct rays have a unique common normal. Apply this to the
graph including the original bases and \(X\perp H_U\).

The [short checker](three_full_aliases.py) gives precisely
the following lists after these necessary tests. One may
independently add either or both \(H_A=H_C,\ H_B=H_D\)
to each row.

| Pattern | Active identifications |
|---|---|
| Ordinary | None |
| Ordinary | \(m_0=f_0\) |
| Ordinary | \(m_1=g_0\) |
| Ordinary | \(m_0=f_0,\ m_1=\bar B\) |
| Ordinary | \(m_1=g_0,\ m_0=\bar B\) |
| Merged | \(m_2=\bar D\) |

Indeed in the merged case \(f_1,g_1\) are distinct since
their triples have the contact \(f_2\perp g_2\), so their
common normal forces the displayed equality.

The last two ordinary rows are already impossible. For
example \(m_1=\bar B\) gives \(\bar B\perp\bar C\). Both
squared cosines with X are at least \(1/2\). Equality holds
for both, and X lies in their span, so the two binary triples
would coincide.

## 2. A bound from the two outer triples

For unit representatives,
\[
 |\bar B\cdot\bar D|\le1/3 .
\]
Indeed take \(f_2=e_1,\ g_2=e_2\). Write
\(f_0=(0,c,s),\ g_0=(d,0,t)\), so we may take
\(f_1=(0,-s,c),\ g_1=(-t,0,d)\). The two common normals
have representatives
\[
 f_0\times g_0=(ct,sd,-cd),\qquad
 f_1\times g_1=(-sd,-ct,-st).
\]
The three coordinate products have equal absolute value and
their sum has that same absolute value. Apply Cauchy–Schwarz
to the vectors of absolute values.

It follows that
\[
 c(X,\bar B)+c(X,\bar D)\le4/3,\qquad
 c(X,B)+c(X,D)\ge2/3 ,
\]
where \(c\) denotes squared cosine. The first inequality uses
the largest eigenvalue of the sum of the two rank-one
orthogonal projections. The second follows since the
horizontal members have squared cosine zero.

Use the horizontal chart \(R\sim(g(R),1)\) of 056ao2 §1
and denote
\[
 e=g(E),\quad e'=g(F),\quad U=e\cdot e,\quad V=e'\cdot e',
 \quad w=e\cdot e',\quad S=UV,\quad \Delta=S-w^2 .
\]
Here \(U,V\ge1\). The vectors \(e,e'\) are independent since
their dot products with \(g(D)\) are both \(-1\), and E,F
are distinct. Write \(\alpha,\beta,\gamma,\delta\) for the
chart vectors of \(A,B,C,D\) in order. The contacts give

| Vector | Product with e | Product with \(e'\) |
|---|---:|---:|
| \(\alpha\) | U | −1 |
| \(\beta\) | U | V |
| \(\gamma\) | −1 | V |
| \(\delta\) | −1 | −1 |

Inverting the Gram matrix of \(e,e'\) gives
\[
 L=\delta\cdot\delta=\frac{U+V-2w}{\Delta}\ge1,
 \qquad \beta\cdot\beta=SL .
\]
Since \(c(X,D)\le1/2\), we have \(c(X,B)\ge1/6\).
Hence \(1\le S\le SL\le5\). Also \(w>-1\). Otherwise
\(\rho=\sqrt S>1\) and
\[
 SL\ge\frac{\rho^2(2\rho+2)}{\rho^2-1}
      =\frac{2\rho^2}{\rho-1}\ge8 .
\]

## 3. Excluding \(m_0=f_0\)

Suppose this equality holds. Use representatives
\(D=(\delta,1)\), \(\bar C=(\gamma,-|\gamma|^2)\),
and \(f_0=(\mu,1)\). Since \(m_1\) is perpendicular to
\(f_0,\bar C\), the ray \(m_2\) is the projection of
\(\bar C\) to \(f_0^\perp\). Consequently
\[
  (D\cdot\bar C)|f_0|^2=(D\cdot f_0)(f_0\cdot\bar C). \tag{1}
\]
The two defining conditions at \(f_0\) read
\(\mu\cdot\alpha=|\alpha|^2,\ \mu\cdot\beta=|\beta|^2\).
They give
\[
 \mu=\alpha+\beta-\frac{\alpha\cdot\beta}{U}e.
\]
Indeed e has product U with both vectors, which are
independent by the table in §2.

Set \(J=S+1+2w=\Delta+(1+w)^2\) and
\(M=U-V-S+2Uw-w^2\). The same table gives
\[
\begin{aligned}
 |f_0|^2 &= 1+ SJL/\Delta,&
 D\cdot f_0 &= M/\Delta,\\
 D\cdot\bar C &= -(V+1)(S+w)/\Delta,&
 f_0\cdot\bar C &= -2V(U+1)(1+w)/\Delta .
\end{aligned}
\]
For example these follow by using for any two rows
\((a,b),(c,d)\) their product
\((Vac-w(ad+bc)+Ubd)/\Delta\).
Equation (1) now requires
\[
 (V+1)(S+w)(\Delta+SJL)=2V(U+1)(1+w)M.
\]
The left side is positive. We must have \(M>0\), hence
\(w>0\) since \(U\le S\). But
\[
 M\le 2Sw-1-w^2,\quad
 2V(U+1)\le(V+1)(S+1),\quad
 \Delta+SJL\ge (S+w)^2+2\Delta .
\]
Thus we would need
\[
 (S+w)((S+w)^2+2\Delta)\le
 (S+1)(1+w)(2Sw-1-w^2).
\]
Subtract the right side from the left. The result is
\[
 S^2(S+2+w-2w^2+w^3/S)+Sw+S+1+w+w^2>0.
\]
Indeed \(w+w^3/S\ge2w^2/\sqrt S\), so the parenthesis
is at least \(2-S+2\sqrt S>0\) for \(1\le S\le5\).
This contradiction excludes the identification. Exchanging
E and F, and so A and C and the corresponding full slots,
also excludes \(m_1=g_0\).

## 4. Excluding \(H_A=H_C\)

Such an equality gives collinear chart vectors
\(\alpha,\gamma\), so \(UV=1\) by the table in §2.
Thus \(U=V=1\). Use the symmetric chart of 056ao2,
available because E,F have equal horizontal lengths. In
its notation \(v=h^2>0,\ T=r^2=1+v\), and
\(Y=1/h,\ b_0=1/r\). The equation \(F_0=0\) from
\(f_2\perp g_2\) still applies since it uses neither the
middle triple nor any identifications there. But
\[
 v^2(1+v)^2 F_0
 =2(1-v^2)^2+v(1-v^2+v^4)+2v^4>0.
\]

## 5. Realising all four possibilities

The examples of 056ao give the ordinary pattern with or
without \(H_B=H_D\), and the merged pattern with that
equality. The [checker](three_full_aliases.py) verifies the
strict unbarred height bounds on their existence intervals.
For the remaining case perturb either merged example.

Use \(E=(1,h,r),\ F=(1,-h,r+\epsilon)\). Construct all
slots by common normals as in 056ao §§2–3 using
\(m_2=\bar D\). Impose just
\(f_2\cdot g_2=0,\ m_0\cdot m_1=0\).
At \(\epsilon=0\) these two left sides are nonvanishing
smooth factors times \(P(v,T),Q(v,T)\) of 056ao2 with
\(v=h^2,\ T=r^2\). Their Jacobian with respect to h and r
is nonsingular. To see this, Q has a simple positive root
\(T(v)\) at each solution, the other root being negative.
The resultant is a nonvanishing factor times the product
of P evaluated at the two roots of Q. It has a simple zero
there by 056ao2, so \(P(v,T(v))\) has a simple zero.
The coordinate change from h,r to v,T is nonsingular too.

The implicit function theorem now supplies solutions for
all sufficiently small \(\epsilon\). For nonzero small
\(\epsilon\), the chart lengths of E and F differ. The
table in §2 then forbids collinear \(\beta,\delta\), so
\(H_B,H_D\) separate. All previously distinct pairs remain
distinct by continuity. The strict height bounds and the
disjointness of triples linked by contacts persist as well.

From this directory run

~~~sh
python3 -B three_full_aliases.py
~~~

The script uses the slot numbers of 056ao §5. It branches on
both possible identifications of opposite labels whenever
a square appears. At a square-free intermediate quotient it
keeps the result and tries each further permitted equality of
representatives. This gives 16 and 4 lists respectively in §1.
