# Two rigid obstructions with four pairs, both over the same cubic

Fix X in real dimension three. An active ray is different
from X and nonorthogonal to X. Ask for a pairwise nonorthogonal
selection of active rays meeting

* every active orthogonal triple, and
* a specified collection of orthogonal pairs spanning X.

**Theorem, computer-assisted.** Use at most nineteen active
rays, at most four specified pairs and at most ten requirements
in total. Up to relabelling and orthogonal transformations,
there are exactly **two** obstructions minimal under deleting
active rays. They have eighteen and nineteen active rays. Both
use six triples and four pairs with distinct normals.

After adjoining the four normals and X, the first is
[091](091-ten-bases-forcing-zero.md) on 23 rays. The second,
on **24 rays with 45 perpendicular pairs and ten bases**, is
given below. Both forbid precisely the word 0000 on their four
coplanar terminals. Both have the same squared-cosine field

    ℚ(x),     x³−x−4 = 0,     x > 0.

Even their possible Cartesian fields of placement agree.
The new obstruction can be made from the old by completing
one blocked basis the other way. A different such switch would
introduce a compulsory eleventh basis.

This sharpens [091m](091m-forced-zero-through-twenty-three.md).
That proof of the degree bound uses only conflict tests and
does not depend on the algebra here. We have no classification
here at five or more specified pairs on nineteen active rays.

## 1. The second example

Use numbers as in 091. Retain rays 0 through 15, followed
by a new basis 16,17,18, then the four old terminals and X
renumbered 19 through 23. The new basis must have its three
slots perpendicular to 3,10,13 respectively.

Here is the switch formula. For blockers a,b,c suppose a
known completion starts at P perpendicular to a. With
A = P × a define

    C = (b·c)(A·A) − (b·A)(c·A),
    L = −(P·b)(A·c) − (P·c)(A·b),
    U = LA−CP,    V = b × U,    W = U × V.

Use (a,b,c,P) = (3,10,13,16) from the **old** table.
The known completion is 16,17,14. Its last slot is already
in use. The new basis is U,V,W. To see the formula, a first
slot Z must satisfy

    (b·c)(Z·Z) − (Z·b)(Z·c) = 0.                              (1)

Indeed the other two slots have to be b × Z and its
perpendicular in Z⊥. If Z is parallel to b the identity
still holds. Substitute Z = uA+vP. The equation becomes
u(Cu+Lv) = 0. Here L is nonzero and both possible first
slots are nonparallel to b. Thus there are only the two
completions.

The checker [other_cubic.py](other_cubic.py) computes every
pair and basis, and verifies that all 23 rays besides X
are necessary to prevent its selection. Every basis is
necessary too. The counts in order of increasing nonzero
binary mask with weights 1,2,4,8 on the four terminals are

    5  7  7  7  5  24  12  4  17  16  15  12  14  18  10.

The same extension as in 091 §4 works with any further
rays perpendicular to X. The normals X × i for active i
repeat only on the four pairs. No two are perpendicular.

## 2. Nine remaining graphs

Use [091c](091c-ten-contexts-and-four-pairs.md) on eighteen
or fewer active rays. On nineteen all four pairs are necessary
by [091i](091i-three-pairs-on-nineteen.md). Repeat the
calculation of 091m through both depth 34 and depth 64.
There are nine remaining matrices.

Use letters A through S for active rays 0 through 18. The
four specified pairs are AB, CD, EF, GH in every row. Each
two-letter word below means an additional perpendicular pair.
Rows 0 to 6 have the six triples

    ACI   BEJ   IKL   JKM   NOP   QRS

and the two additional edges DM, FL in common. Besides
those they require

    0    AG CN DQ EN FG FQ HO KR PS
    1    CQ DG EQ FG HN HR KO PS
    2    CG DQ EG FQ HN HR KO PS
    3    CG DQ EG FQ HN KO KR PS
    4    CN DQ EG FQ GO HR KP KS
    5    CQ DN EQ FN GO HR KP OS
    6    CQ DN EQ FN GO HR KS PR

Rows 7 and 8 have the following full lists besides the four
specified pairs.

    7    ACI BJK DLM INO JNP QRS   BE CG DP DQ EG FL FO HJ HM KR NS
    8    ACI BJK ILM JLN MOP QRS   BE CG CQ DN DO EG FM FR HJ HS KP

The [replay](rigid_four.py) checks equality of the complete
multiset of adjacency matrices, including X and the four
formal normals.

## 3. The first seven rows force a golden ratio

Use A,C,I as coordinate axes. The planes of AB,CD contain
X. All its coordinates are nonzero since the axes are
active. Change signs and write

    X = (x,y,1),     B = (0,y,1),     D = (x,0,1),    x,y > 0.

Write E = (1,z,−yz) since E is perpendicular to B.
A vanishing first coordinate would put E in X⊥, and
z = 0 would give A. Put s = z(1+y²). The common
perpendiculars give

    J = (s,−1,y),            K = (1,s,0),
    L = (s,−1,0),            M = (−ys,y,1+s²).

Thus DM implies xys = 1+s², so s > 0. Since EF spans X,
the ray F is the projection of X onto E⊥. With
n = 1+z²(1+y²) this is X−(x/n)E. Using FL gives

    xs(1+s²) = y(1+y²+s²),       (1+s²)² = y²(1+y²+s²).

In particular, for t = s²,

    Y = y²/(1+t) > 0,            Y²+Y = 1.                        (2)

The two perpendicularities of F to E,L also give
F = (1,s,(1+Y)x). Use the rescaled coordinate vectors
e₁, s e₂, x e₃. Multiplying the metric by Yt gives diagonal

    (Yt, Yt², 1+t).

In these coordinates the following representatives are
polynomial in t,Y.

    X = (1+t,Y(1+t),Yt),     D = (1+t,0,Yt),
    E = (1+Y(1+t),1,−Yt),    F = (1,1,1+Y),    K = (1,1,0).

## 4. Testing blocked bases over the quadratic field

For blockers a,b,c let x,y,z be their squared norms and
p,q,r their inner products in order ab,ac,bc. If the
three blockers are perpendicular respectively to the slots
of an orthogonal basis, then

    B(a,b,c) = xyz − p²z − q²y − r²x − 2pqr ≥ 0.                (3)

Indeed in that orthonormal basis the expression is
(a₂ b₃ c₁ − a₃ b₁ c₂)².

In the following instructions write [a,b] for the common
normal. Compute it by crossing the two vectors after
multiplying each by the diagonal metric. The parameters
in §3 fix G through S where needed as follows. In rows
0 to 3, after constructing G put H = [[X,G],G].

    0   G=[A,F]   N=[C,E]   Q=[D,F]   R=[K,Q]   S=[R,Q]
        P=[N,S]   O=[N,P]   Need H·O = 0.
    1   G=[D,F]   Q=[C,E]   R=[H,Q]   S=[R,Q]
    2   G=[C,E]   Q=[D,F]   R=[H,Q]   S=[R,Q]
    3   G=[C,E]   Q=[D,F]   R=[K,Q]   S=[R,Q]
        In 1 to 3 need B(H,K,S) ≥ 0 by NOP.
    5   N=[D,F]   Q=[C,E]   P=[N,K]   O=[N,P]   S=[O,Q]   R=[Q,S]
    6   N=[D,F]   Q=[C,E]   S=[K,Q]   R=[Q,S]   P=[N,R]   O=[N,P]
        In 5 and 6 need B(O,R,X) ≥ 0 by G,H and their normal.

Every expression required to vanish or be nonnegative
is strictly negative for all t > 0, with these choices
of signs and no rescaling of the common normals.

Row 4 needs a further step. Put Q=[D,F], S=[K,Q], R=[Q,S].
From G perpendicular to E write

    Z = 1+Y(1+t),           G = (1+t−tv, vZ, Z).

This includes the projective limit at v infinite. Since H
is the projection of X onto G⊥ and is perpendicular to R,
we need the first of

    av²+bv+c = 2((X·R)(G·G) − (X·G)(R·G)) = 0,
    dv²+ev+h = 2 B(C,K,G) ≥ 0.

The second is necessary by NOP. The coefficient a is
strictly positive for all t > 0, excluding the infinite
parameter. For 0 < t ≤ 2 we have 4ac−b² > 0. For t ≥ 2
put p = ae−db and q = ah−dc. The second polynomial on
the two roots of the first has sum and product

    (2aq−pb)/a² < 0,           (p²c−pqb+q²a)/a³ > 0.

Thus if real, both values are negative. This excludes row 4.

Here is the entire sign test in [golden.py](golden.py).
Reduce coefficients by (2). For a required positive
polynomial f of degree n and cut l, test f(l) > 0 and
nonnegativity of every coefficient of

    (1+t)ⁿ f(lt/(1+t))      for the lower interval,
    f(l+t)                  for the upper interval.

The sign of a+bY is the sign of 2a−b+b√5, decided by integer
squares. Use cut 1 on rows 0,1,2,3,5,6. The degrees of the
negated expressions are 40,88,88,60,86,86. Use cut 2 in
row 4. The degrees for a, the negative discriminant and
the indicated numerators with sign chosen positive are
19,38,46,73.

## 5. The cubic from a different set of right angles

Return to numerical labels in row 7. The graph through
ray 15 has all the incidences used initially in
[091b §§1–2](091b-fields-of-the-marked-system.md). The
final basis has changed, so the equation from 10
perpendicular to the **old** 17 is no longer available.
Use the relation from 3,11,12 instead.

In the frame 0,2,8 write X = (a,b,1) with a,b positive.
As in 091b we have

    1 = (0,b,1),      3 = (a,0,1),       9 = (−q,1,−b),
    6 = (1,0,u),      7 = (u,uq−b,−1),   4 = (bu,1,−b),
    14 = (q,−1,0),    abq = 1+q²,        (aq−b)u = q+ab.

Thus q > 0. Put y=b², r=q², v=bqu, D=1+y(1+u²).
Ray 5 is the projection of X onto the perpendicular plane
of 4, multiplied by D. Its coordinates are

    (a(1+y), b(D−au), D+ayu).

Perpendicularity to 14 gives b(D−au) = qa(1+y).
Because 11 and 12 are the slots in the basis through 3
blocked by 5 and 7 respectively, the projections of 5
and 7 onto the plane perpendicular to 3 must themselves
be perpendicular. In that plane use the orthogonal
vectors (1,0,−a) and (0,1,0). After cancelling a this gives

    yu(u+a)² = (1+a²) q(1+y)(uq−b).

Put d=1+r−y, w=1+2r, L=yr+(1+r)². We have d ≠ 0 since
(aq−b)u > 0, and v=yw/d. Then v+1+r=L/d and v−y=y(r+y)/d.
Substitution in the last two constraints on 5 gives

    A = −r(1+y)d³ + y³w² − (1+r)ywd = 0,
    B = −ywL + (1+y)(r+y)rd² = 0.

The difference A−B factors as (r+1)(2r+1)(y+1) times

    P = −r² + (2y−1)r + y².

Reducing A by P gives y(Cr+E), where

    C = 6y³−9y²−2y−1,        E = 2y⁴−3y³−2y²−1.

Hence

    0 = y²C²−(2y−1)CE−E² = y²(2y−1)³(y³−y−4).

At y = 1/2 we have 16A = −(2r+1)³(3r+2), impossible.
Thus y = x of 091. The equation P = 0 has exactly one
positive r. All of a,b,q,u are determined. Since the old
coordinates satisfy these conditions, they give the unique
possibility up to isometry for the first sixteen rays.
Section 1 finishes the placement uniquely.

The squared cosine of 1,2 is x/(1+x). All new rays are
obtained by rational vector operations in the orthogonal
frame 0,2,8, and have representatives of the form
(c,√x d,e) with c,d,e in ℚ(x). Indeed this form is
preserved by linear combination over ℚ(x) and by common
perpendicular up to scale. This proves the claimed field
of squared cosines. The placement criterion of 091b
still applies. Its necessity uses just 0,1,2,3,8, and
its sufficiency works on every such representative.

## 6. The compulsory eleventh basis

In row 8 the initial rays 0 through 10 are unchanged.
Rays 11 through 15 now play the roles of old 13 through 17.
Thus 091b applies directly. Its uniqueness argument for
these rays does not need the old 11,12. The last three
slots are blocked respectively by 2,5,7. Use §1 with
(a,b,c,P) = (2,5,7,3) in the old numbering.

One completion starts with the existing ray 3. In the
other the new ray 18 is perpendicular to both 7 and 9.
These are perpendicular already, so this is a seventh
active triple. All active triples are imposed and the
allowance was six. This excludes the last row.

## 7. Replay

From this directory use assertions and a C++20 compiler.

    python3 -B rigid_four.py

Alternatively supply the complete classification log from
091m with `--log`. The two algebra checks can also be run
independently with standard Python.

    python3 -B golden.py
    python3 -B other_cubic.py
