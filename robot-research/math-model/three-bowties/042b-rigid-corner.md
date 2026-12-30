# A rigid configuration on three bow-ties

**Theorem.** Take three disjoint bow-ties X,Y,Z on real rays in
dimension three. Call an orthogonal pair *extra* if it is in no
orthogonal triple. A CW arrow Y → X is an extra pair between the
centre of Y and a wing of X. A WW is an extra pair between two
wings. Assume that

* Y → X and Z → X land in different bases of X,
* both XY and XZ have three extra pairs each.

Then any arrow between Y and Z excludes every WW between them.
If YZ has at least two extra pairs, all are WW and there are just
three one-parameter forms below, up to swapping Y,Z. In particular
**if YZ also has three extra pairs, all fifteen rays are unique
up to isometry and relabelling**. They exist, with

    r³+r = 1,      r > 0,      cos(angle of the X targets) = r².

The result is local. It does not assume uncolourability, a bound
on the total number of bases or a library of small graphs.
For the events used in [042](042-thirty-rays.md), the first two
pairs and any two additional YZ pairs together cost at least
**2.120** units of F defect before omitting any ends. Charging
the first two pairs independently in 042 only gives 0.664.

## Coordinates

In X write the centre x and its two wing pairs as follows.

    x = (0,0,1),     a = (1,0,0),    b = (0,1,0),
                     c = (h,g,0),    d = (−g,h,0),
    h,g > 0,         h²+g² = 1.

Let the arrow targets be a,c. The centres y,z of Y,Z can be
represented by

    y = (0,1,t),      z = (−g,h,s),

where t and s are nonzero and we can take t positive. These
normalisations use only signs and isometries. Write L = g²,
r = ts and R = h+r.

By the two-bow-tie argument of
[026b](../flat-winners/026b-no-38.md), the other two XY pairs
are WW into c,d respectively, using different bases of Y.
The two XZ pairs similarly use a,b and different bases of Z.
Consequently the wing pairs of Y and Z are forced, with
unnormalised representatives

| Y | Z |
|---|---|
| U = c × y | P = a × z |
| U′ = y × U | P′ = z × P |
| V = d × y | Q = b × z |
| V′ = y × V | Q′ = z × Q |

In particular R cannot vanish. If y were perpendicular to z,
the product U·P = hR would also vanish, giving a square.
Similarly y·P and U·z cannot vanish, since they would complete
triples at a or c on extra pairs.

## The remaining contacts

The following table consists of dot products before normalisation.
Letters A through G label the only possible WW entries.

| | z | P | P′ | Q | Q′ |
|---|---|---|---|---|---|
| y | R | ht−s | gR | tg | L+s²−hr |
| U | hs−t | hR | gsR | gR | −hsR |
| U′ | −gR | −gtR | A | B | g(h²+t²+r²+hr) |
| V | −gs | −gR | C | D | E |
| V′ | L+t²−hr | −htR | −g(h²+s²+r²+hr) | F | G |

    A = h(h²+t²+s²+r²) − Lr,
    B = hs(1+t²) − Lt,          C = ht(1+s²) − Ls,
    D = hr−L,                  E = g(t(1+s²)+hs),
    F = −g(s(1+t²)+ht),        G = h(r²+hr−L).

The two bracketed entries outside A through G are nonzero since
h²+r²+hr is positive. We refer to a zero by its letter.

An arrow Y → Z must use Q′ and requires hr > L. It leaves only
the P,P′ base of Z available for WW, hence only A or C. But
A implies r > 0 and hr < L by dropping the positive terms
h(h²+t²+s²). Also C implies hr = Ls²/(1+s²) < L. The reverse
arrow is symmetric. This proves the first assertion.

On any two WW the endpoints at either bow-tie must be distinct.
Otherwise the common endpoint is the other centre, being
perpendicular to two of its wings. At most one of D,E,F,G is
possible since these all use the same pair of bases. Also A,B,C
require r > 0 and hr < L, whereas D requires equality and E,F
require r < 0. Thus the only possible pairs are

    AG, BC, BG, CG.

Swapping Y,Z interchanges BG and CG. The only possible triple
is BCG.

## Solving the equations

Put T = t² and S = s². In all four cases t,s are positive.

* **BC.** Multiplying B and C by s and t gives T = S. Then
  T = S = r = L/h−1.
* **BG.** We have r²+hr = L, so r is fixed by h. Multiply B
  by t to get hr(1+T) = LT. Thus T = h/r and S = r³/h.
* **AG.** Again r²+hr = L. Substituting in A gives
  T+S = r³/h−h² and TS = r², determining T,S up to exchange.

There is a [puncture in BG](../../for-math-model/007-two-small-gaps.md)
and, by exchange, CG. Exclude **h = r = 1/√3**. Indeed in BG
s/t = r²/h. The condition s = ht is equivalent to r = h,
and then 3h² = 1. At that value y is perpendicular to P, so
y,a,P is a base and ya ceases to be extra. The other forbidden
condition hs = t would require r² = 1. In BC the equality t = s
rules out both conditions. In AG either condition would give
r(1+h²) = r³−h³, impossible since 0 < r < 1. The cost estimate
below also holds at the omitted parameter.

For BCG the first two rows force r² = h. The remaining equation
is r⁴+r³+r² = 1, or (r+1)(r³+r−1) = 0. The positive solution is
unique. Conversely take this root, h = r² and t = s = √r. The
listed six bases and nine extra pairs hold by construction and
substitution. The small exact interval test in [core.py](core.py)
uses 0.6823278 < r < 0.6823279. For every other pair the squared
projection is strictly between 1/25 and 9/10. Thus there are no
unintended coincidences, extra pairs or further triples.

## The cost in squared projections

For an extra pair vw, at each wing endpoint v use
F((w·u)²) with F(p) = (1−2p)² and u either base mate of v,
now using **unit** representatives. Count no term at a centre.
Write H = h², a₀ = 1/(1+T), b₀ = 1/(1+S). For compactness
write a,b for a₀,b₀ in the formulas that follow. The five
arguments to F from XY are

    a,    La,    Ha/(1−La),    Ha,    La/(1−Ha).

Indeed the CW contributes F(1−a) = F(a) and the two pairs cU,dV
use squared projections onto y or x. Swap a,b for XZ. For YZ
we need the projections of U′,V,V′ onto z. They are

    L(ha+ra)² b/(1−La),     L(1−b)a/(1−Ha),
    (1−(H+hr)a)² b/(1−Ha).

The projections of P′,Q,Q′ onto y follow by swapping a,b.
Each of the two YZ contacts uses two entries according to its
row and column in the dot product table.

Run `python3 -B core.py`. The checker verifies a sum of F of
at least 2.120 by bisecting the single variable h on [0,1].
It uses directed arithmetic from [enclosures.py](../enclosures.py).
All quantities entering F are squared projections, so a denominator
interval reaching zero allows the whole interval [0,1].
For BC it uses a = b = h/L, ra = rb = 1−a. For BG and AG use

    r = (√(4−3h²)−h)/2.

For AG order T ≥ S and put k = r³−h³. Then k ≥ 2hr is necessary.
With j = k+√(k²−4h²r²), the reciprocals are
a = 2h/(2h+j) and b = j/(j+2hr²). This keeps the variables
bounded even at the open ends of the parameter range. The
three checks take fewer than 500 intervals together.
