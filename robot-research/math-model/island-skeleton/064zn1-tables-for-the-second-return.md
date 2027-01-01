# Coordinates and tests for the second return

These are the tests used in [064zn](064zn-a-return-to-the-second-interior.md).
The three projected right angles are ABD, BAE, CAE in the
notation of [064q](064q-witness-types.md).

## 1. Parameters

Use [064zl §1](064zl-a-return-to-the-first-interior.md)
with the change from CAD to CAE. Thus

    A = (1,0,0),    B = (1,b,0),    C = (−bt,u,1),
    D = (1,0,−bm),  E = (1,b,−bz),         b > 0,
    f_A = (0,a,1),  f_B = (b,−1,a),  f_C = (1+a²,b,−ab).

The first two right angles give the forms of D,E. The
blockers span by [064zb](064zb-three-blockers-span.md).
For the third right angle use (C·C)(A·E) = (A·C)(C·E).
The resulting identities are

    L = 1+u²,       t = (u−a)/(1+a²),     g = u−t ≠ 0,
    M = L/(b²t),    z = u+M,              Z = C·C = L(M+t)/M.

Here M replaces the fixed m of 064zl. The actual m is now
free and nonzero. Likewise t,z are nonzero. We may assume
u ≠ 0, since otherwise ABC,BAE,CAE is the excluded
[type 0](064ze-one-common-interior.md). Simultaneously
negating u,a,t,M,m,z is allowed by reflection.

Put

    p = 1/√(1+b²),      P = p² = Mt/(L+Mt),      K = 1−P,
    w = u+L/M,          j = Pw = Pu+Kt,
    h = L/t−u,          ρ = 1+M/t,              f = (1+ua)/(u−a),
    U = 1+b²(1+z²),     H = PU = 1+K z²,        V = 1+b² m².

If j = 0 we have BAC,ABD,CAE, the excluded
[type 3](064zi-the-last-blocker-uses-b.md). The following
identities will be useful.

    M w = 1+u z,           j h = 1+K g z,
    h−f = a²L/(u−a),       ρ/z−h = (t−u)(1+u z)/(t z),
    U−w h = b² z(M+t),     U−w/j = b² z²,
    U−z h = (1+u z)/P,     U−(z+w)h = z w.

All follow by substitution. We will also use

    |t| ≤ (|u|+√L)/2,        4t(t−u) ≤ 1

from the quadratic in a.

## 2. Two-star tables

Drop the two indicated selections and keep the other three.
For a dropped interior, prescribe the axis of the dropped
blocker as well. For two blockers use
[064zj](064zj-axes-are-free.md) to dispense with any axis.

The following tables all use [064m §2](064m-five-for-one-miss.md).
The headings give the **factors** multiplying the entries to
obtain actual slopes. Products of slopes must exceed −1 within
each column and products across the columns multiplied by the
transverse overlap must exceed −1.

For A,B the columns on C,D,E have entries

    (u,0,−1/z),       (j/p,p/m,0)

with overlap p as in 064zl. Since 1+u j > 0 by 4t(t−u) ≤ 1
and j = Pu+Kt, the test only fails if one of

    u/z,     j/z,     P/(mz),     −j/m,     −Pu/m                 (1)

is at least one.

For B,E and A,D take the common normals and transverse
directions of 064zl §3. Use jh = 1+Kgz for the C row.
The B,E overlap is 1/√H and the A,D overlap 1/√V.

            B ×p      E ×1/√U               A ×1         D ×1/√V
    A         0          −z          B        0            m
    C         1/j         h          C        1/u          (1−Lm/M)/u
    D         m/P         m/P−z      E       −z            m−z
    f_B      −a          −a          f_A      1/a          1/a.

Thus in B,E raw products must exceed −1/P within B and
−U otherwise. In A,D they must exceed −1 within A and
−V otherwise.

For C,E take the common normal J = (−bM,−u,−1). The
transverse unit vectors are (0,−1,u)/√L and the unit
vector along J × E. Their overlap is √(ρ/U).

             C ×1/√ρ               E ×1/√U
    A          0                    −w
    B          ρ/z                   h
    D          ρ u m/(M−m)          −(M w+m h)/(M−m)
    f_C        f                     f.

Indeed J·J = Lρ and J × E = (b M w,−1−b² M z,−h).
The first raw column on a vector X = (x₁,x₂,x₃) is
ρ(−x₂+u x₃)/(J·X), the second is ((J × E)·X)/(J·X).
Use this table only for m ≠ M. The raw products must exceed
−ρ within C and −U otherwise.

## 3. Dropping A,B,C

Use this when u > 0 and j(P+u j) > 0. With
W = (0,1,0), W′ = p(−b,1,0) and N = (0,0,1), take normals

    H_A = sign(j) ((j/p)N − W′),     H_B = uN − W,   H_C = N.

Their products are strictly positive. Write P_X for projection
to X⊥. Orient D,E as D′ = N−A/(bm), E′ = N−B/(bz).
The products with the normal at the left are

                     D′                       E′
    H_A              sign(j)(j/p−p/m)          |j|/p
    H_B              u                        u+1/z
    H_C              1                        1
    P_A H_A          |j|/p                    sign(j)(j/p+p/z)
    P_B H_B          u−P/m                    u
    P_C H_C          1−(1+t/m)/Z              1−(1−g/z)/Z.

Whenever this table is positive we only need **six further
positive products** by [064zd](064zd-three-stars-by-inner-products.md)
and [064zf](064zf-three-projections-suffice.md). Indeed
P_A D′ = P_B E′ = N and P_C E′ is a positive multiple of
H_B by CAE and positivity against H_B. Any product using
one of those three projections at the corresponding end
passes by the invariant cone of 064zd §3. The other three
are X = P_B D′, Y = P_A E′ and V′ = P_C D′. The checks are

    X·Y       = 1−P/(mz),
    X·V′      = 1+P/m²−(1+j/m)(1+t/m)/Z,
    Y·V′      = 1−(1−u/z)(1+t/m)/Z,
    X·P_C Y   = 1−P/(mz)−(1+j/m)(1−u/z)/Z,
    X·P_A V′  = 1−(1+Pu/m)(1+t/m)/Z,
    Y·P_B V′  = 1−P/(mz)−(1−j/z)(1+t/m)/Z.                      (2)

## 4. Dropping B,D,E in the rectangle lemma

Assume z,m,j > 0 and a < 0. Use the orthonormal frame
p(−b,1,0), N, pB and rescale each vector separately.
The centres become

    B = (0,0,1),      E = (0,−e,1),        D = (1,d,−c),
    c = p/√K,         e = √K z,            d = m/p.

The prescriptions A,C,f_B have representatives

    (1,0,−c),        (1,p/j,−c(1−u/j)),       (1,−pa,0).

Thus [064zn2](064zn2-three-centre-rectangle.md) applies if

    P ≤ 1/5,      m z ≥ H,     0 < z ≤ j,     |a|j ≤ 1,
    0 ≤ 1−u/j ≤ 7/3.

Indeed dce = mz and for ℓ = p/j we have ℓce = Pz/j ≤ 1/5.

## 5. Dropping B,C,E on a bounded region

The following check is optional.
[064zzj](064zzj-a-single-interval-for-the-second-return.md)
gives a larger region by hand.

Here use the simultaneous sign choice

    u = −v < 0,       a = −r < 0,        z > 0,        t > 0.

Write m₀ = P/z. We claim the three-star test works with
A,D,f_B as prescriptions throughout

    0 < v ≤ 1/2,       0 < r ≤ 8,         1/2 ≤ z ≤ 5/4,
    1/8 ≤ t ≤ 1/2,     0 < m ≤ m₀,        z ≥ H w,
    v(1+K m₀²/P) ≤ m₀.                                           (3)

Use the same frame as in §4 and rescale the coordinate axes.
In the metric diag(1,1/P,P/K) the resulting vectors are

    B = (0,0,1),     E = (0,−Pz,1),     C = (w,1,−K(v+t)/P),
    A = (1,0,−1),    D = (1,m,−1),      f_B = (1,Pr,0).

Here w = (1−vz)/M > 0. Since D is a convex combination
of A and the extreme D at m₀, it suffices to do all tests
with m₀. They are linear in each prescription separately,
and the pair tests include equal prescriptions. No independence
is needed for the auxiliary extreme vectors.

The three normals can be taken as

    (1,0,0),      (1,−j,0),      (1,−1/h,−Kz/(Ph))

with positive mutual products. For X in A,D,f_B order put

    ℓ_X = 0, 1/z, r        β_X = −z, 1/z−z, r
    λ_X = t, t+m₀, j+Pr.

These are X₂/P, X₂/P+zX₃ and P(C·X) respectively.
Since β_X ≤ ℓ_X, positivity against the normals and their
remaining projections follows from

    1−jℓ_X > 0,      h−ℓ_X > 0,      1−w λ_X/Z > 0.

Indeed P(C·C) = Z. The B and E projections are
(1,Pℓ_X,0) and (1,Pβ_X/H,Kzβ_X/H).
Write G = 1−Kz(v+t). For each X,Y check the following
products, where G = jh is used in the E to C projections.

    C plane        X·Y − λ_X λ_Y/(P Z)
    B,E            Q = 1 + P ℓ_X β_Y/H
    E plane        S = 1 + P β_X β_Y/H
    B,C            1 + P ℓ_X ℓ_Y − (w+ℓ_X) λ_Y/Z
    E,C            S − (w+β_X G/H) λ_Y/Z
    C,B,E          Q − (w+β_Y/H) λ_X/Z
    B,E,C          Q − (w+ℓ_X G/H) λ_Y/Z
    B,C,E          Q − P (w+ℓ_X)(w+β_Y G/H)/Z.

A row with three letters uses the middle projection between
the end projections. The B plane alone gives a positive
product directly. These are all the tests of 064zf.

Run `python3 -B witness_box.py` with assertions on. The
[checker](witness_box.py) subdivides the closed box in
v,r,z, pruning by (3). Endpoints are integers in units of
2⁻³⁴. Products take all four corners, division uses a positive
reciprocal interval, and both round outwards. A box is accepted
only when all lower bounds are strictly positive or (3) is
impossible there. There are **15,871 terminal boxes** at
maximum depth 21. This proves the claim without any rounding
assumption on the actual coordinates.
