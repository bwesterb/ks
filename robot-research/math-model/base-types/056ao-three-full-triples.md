# Nine triples suffice to exclude a prescribed ray

**Theorem.** In real dimension three there are configurations
of 26, 27 and 28 distinct rays, including a marked ray X, with
all the following properties.

* There are exactly nine geometric bases, none containing X.
  Every other ray belongs to a basis.
* Three bases are full at X, meaning that all three members
  are nonperpendicular to X. The other six are binary, with
  two such members and one perpendicular to X.
* The configuration is colourable, but every colouring sets
  X to zero. No other ray has a fixed value.
* Deleting any one basis requirement or any one
  perpendicularity outside the bases allows X to be one.

The 28-ray example has **nine disjoint bases**. The 26-ray
example has two shared positions, one active and one horizontal
at X. It admits at least two inequivalent real placements.

Consequently [056am](056am-two-full-triples.md) is sharp in its
bound of two full triples among nine. By
[027c](../zero-arcs/027c-nine-required.md), nine is also the
least number of triples that can exclude a prescribed ray.
These examples are obstructions to a prescribed choice in a
colourable system.

## 1. The contradiction by hand

Use the following three full bases and six further bases.
Write \(\bar U\) for the other active slot at U, and
\(H_U\) for the horizontal slot.

\[
 (f_0,f_1,f_2),\quad (m_0,m_1,m_2),\quad (g_0,g_1,g_2),
 \qquad
 (U,\bar U,H_U)\quad (U=A,B,C,D,E,F).
\]

Use the following perpendicularities besides \(X\perp H_U\).
A row indicates one ray on the left perpendicular to every
ray on the right.

| Ray | Perpendicular to |
|:---|:---|
| \(f_0\) | \(\bar A,\bar B\) |
| \(g_0\) | \(\bar B,\bar C\) |
| \(f_1,g_1\) | \(\bar D\) |
| \(f_2\) | \(g_2\) |
| \(m_0\) | \(\bar A\) |
| \(m_1\) | \(\bar C\) |
| \(m_2\) | \(D\) |
| \(A\) | \(\bar E,F\) |
| \(B\) | \(\bar E,\bar F\) |
| \(C\) | \(E,\bar F\) |
| \(D\) | \(E,F\) |

If X is one, exactly one of each \(U,\bar U\) must be one.

* If B is one, then E and F are one. This sets A, C and D to
  zero, so \(\bar A,\bar C,\bar D\) are one. Thus \(f_2,g_2\)
  must both be one, impossible.
* Hence \(\bar B\) is one. Now \(\bar D\) cannot be one
  since again \(f_2,g_2\) would both be one.
* Therefore D is one. This forces E and F to zero. With
  \(\bar E,\bar F\) both one, A and C must be zero.
  The selections \(\bar A,\bar C,D\) now block all three
  slots of the middle full basis.

This argument also works with \(H_B=H_D\), and with the
further identification \(m_2=\bar D\).

## 2. A construction using two scalar equations

Take \(X=(0,0,1)\). For a nonhorizontal direction U other
than X, use the actual vector formulas
\[
  H_U=X\times U,\qquad
  \bar U=U\times H_U .
\]
Thus \(\bar U\) is the perpendicular mate of U in the
plane of U and X. Choose positive parameters \(h,r,s\) and put
\[
 E=(1,h,r),\quad F=(1,-h,s),\qquad
 \begin{array}{ll}
 A=\bar E\times F,& B=\bar E\times\bar F,\\
 C=E\times\bar F,& D=E\times F .
 \end{array}
\]
Set
\[
 f_0=\bar A\times\bar B,\qquad g_0=\bar C\times\bar B.
\]
For \(u=f,g\), take
\[
 u_1=u_0\times\bar D,\qquad u_2=u_0\times u_1.
\]
This imposes all the desired conditions outside the middle
full basis except the equation
\[
 f_2\cdot g_2=0. \tag{1}
\]

For the 28- and 27-ray examples take
\[
 m_0=A\times X+tA,\quad m_1=\bar C\times m_0,\quad
 m_2=m_0\times m_1.
\]
The remaining scalar equation is
\[
 m_2\cdot D=0. \tag{2}
\]
At 28 take \(r=1.255,\ s=1.24\) and vary h. At 27 take
\(h=0.95,\ r=s\) and vary r. In this symmetric case both
B and D lie in the first and third coordinate plane, so
\(H_B=H_D\) as rays.

## 3. Merging one more position

At 26 take \(r=s\) again. For the middle basis now put
\[
 m_2=\bar D,\qquad m_0=m_2\times\bar A,\quad
 m_1=m_2\times\bar C .
\]
We must arrange \(m_0\perp m_1\). Up to scaling,
\[
 A=(a,b,1),\quad C=(a,-b,1),\quad
 D=(-r,0,1),\quad m_2=(1,0,r),
\]
where
\[
 v=h^2,\quad T=r^2,\quad
 a=\frac{1+v-T}{2r},\qquad b=\frac{1+v+T}{2rh}.
\]
Thus with \(d=a^2+b^2\), the two other middle slots
can be represented by \((-r,\pm(ar+d)/b,1)\).
Here
\[
 \frac{ar+d}{b}=\frac{(1+v)^2+(1-v)T}{2rh}.
\]
The equation \(m_0\cdot m_1=0\) becomes
\[
 ((1+v)^2+(1-v)T)^2=4vT(1+T).
\]
Throughout the two intervals in §4 take its positive root
\[
 L=6v-v^2-1,\qquad J=(1-v)(1+v)^2-2v,\qquad
 T=\frac{J+\sqrt{J^2+L(1+v)^4}}{L},\qquad r=\sqrt T .
\]
Here \(L>0\). This leaves (1) alone as an equation in h.

## 4. Exact existence and incidences

All decimal endpoints here are rationals. A pair of signs
gives the signs of the indicated left side at the two
endpoints, using the vector scales of §§2–3.

| Order | Variable in (1) | Interval | Signs | Interval for t in (2) | Signs |
|---:|:---:|:---|:---:|:---|:---:|
| 26 | h | [0.972542627, 0.972542629] | − + | | |
| 26 | h | [0.917470958, 0.917470960] | + − | | |
| 27 | r | [1.249534189, 1.249534191] | − + | [−0.914, −0.913] | + − |
| 28 | h | [0.935060269, 0.935060271] | + − | [−0.939, −0.938] | + − |

The intermediate value theorem gives the first root. At
orders 27 and 28 the second pair of signs holds throughout
the first interval, so another application gives the second
root. Every formula is continuous on its box.

The [short checker](three_full_examples.py) verifies the
signs and incidences using rational intervals. To enclose a
square root it uses integer square root at denominator
\(2^{90}\), rounding the lower endpoint down and taking the
next grid point above the rounded upper endpoint. The formulas
and equations prove all required equalities. Over the whole
box every vector has a component excluding zero, each pair
of distinct rays has a component of its cross product
excluding zero, and every nonedge has a dot product
excluding zero. This also shows that the six binary bases
have exactly one horizontal slot each.

For the two placements of the 26-ray graph the squared cosines
of D with X lie respectively in \((0.39190,0.39191)\)
and \((0.39310,0.39311)\). X is the unique uncovered ray.
D is the only private member of the unique basis containing
two shared positions. Thus these placements are inequivalent
even without labels.

At 27 and 28 we have continuous freedom. The strict interval
checks persist under small perturbations of the fixed h at
27, or of r at 28 with s fixed. At 27 the squared cosine of
\(H_E,H_F\) varies as \(((1-h^2)/(1+h^2))^2\). At 28 the
ratio of the tangents of the inclinations of E and F above
the horizontal is \(r/s\). Each construction therefore gives
uncountably many inequivalent placements.

## 5. Criticality for this prescribed value

From this directory run

~~~sh
python3 -B three_full_examples.py
~~~

The script numbers the full bases in the order \(f,m,g\)
from 0 to 8. Positions 9 through 14 are A through F, 15
through 20 their barred mates, 21 through 26 their
horizontals, and 27 is X. At order 27 identify 24 with 22.
At order 26 identify also 18 with 5.

| Order | Bases | Edges | Colourings |
|---:|---:|---:|---:|
| 26 | 9 | 49 | 631 |
| 27 | 9 | 50 | 998 |
| 28 | 9 | 51 | 2,109 |

Branch on an unmet basis, selecting each still available
member in turn and blocking all its neighbours. Once every
basis is met, put all unused positions at zero. This lists
all colourings with X zero since every other position is
covered. Their intersection is empty and their union omits
only X. Starting with X selected gives no colouring. Removing
each basis constraint individually while keeping all edges,
or removing each nonbasis edge individually, permits a
colouring starting at X. These tests are exhaustive on the
graph specified in §1 and the indicated identifications.
