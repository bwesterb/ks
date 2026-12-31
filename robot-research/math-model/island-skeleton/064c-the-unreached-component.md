# How many rays can one island fail to reconstruct?

Take a ray-critical uncolourable family X of at most thirty real
rays in dimension three. Impose all perpendicularities and all
geometric bases. Suppose S is independent, meets all bases except
F, and admits orientations with all mutual dot products positive.
This includes the selection of any island. Close S under adding
rays of X with two neighbours already known. Write R for the
closure, O for X−R, m for its size and T for the number of bases.

**Theorem, partly computer-assisted.** Suppose T ≤ 14 and S does
not generate the whole system. Then one of these holds.

* **m = 3.** Only F is missing. All three axes have degree three
  and their three distinct neighbours in R are forced to one in R.
* **m = 7.** Necessarily |X| = 30 and T = 14. The graph on O is
  F with a pentagon attached at one axis. R forces two rays to
  one on 23 rays and eleven bases.
* **m ≥ 13.** Then R has at most seventeen rays.

In particular **at twelve or thirteen bases, if an island recovers
eighteen rays it recovers everything except possibly the missed
basis itself**. The first two cases describe necessary conditions,
without asserting the existence of either system. The proposed
23-ray test in [051g](../connectivity/051g-low-degree-mates.md)
would also remove the second case. This proof does not assume it.

The calculation uses only the leftover graph through twelve
vertices. There are three small geometric obstructions at the
end, each ruled out by hand. At any T and even without the sign
hypothesis the only possibilities below ten are m = 0,3,7.

## 1. The interface

By [064](064-one-failure-generators.md), if O is nonempty it is
connected, contains F, and every x in O has exactly one neighbour
in R, its blocker in S. The three blockers of the axes are
distinct and each occurs in at least one basis of R by 064 §2.
The only triangle in O is F. Every other basis meeting O uses
a matched edge in O with its blocker as normal. These edges
form a matching covering every vertex outside F in O. In fact
every ray is in a basis by criticality, and the blocker and
the ray leave room for only one mate. Write q for the number
of matched edges. If e axes are matched, then

    m = 3+2q−e,       0 ≤ e ≤ 3.

The graph in O has minimum degree two. In X each vertex has
degree at least three, since a degree-two ray in a basis is
always restorable by looking at its two mates. There is no
four-cycle by uniqueness of the common perpendicular.

Call an axis available when it can be selected in O with F
and every matched edge required to be hit. This test amounts
to giving every blocker zero on the O side only.

**An available axis forces its blocker to one in R.** Otherwise
take a colouring of R giving its blocker zero. On the O side
take the test selection, dropping the vertices whose blockers
received one. The chosen axis stays, all other obligations
are met and there are no other cross edges. This would colour X.

Consequently, by [037b](../prescribed/037b-forced-one.md), at
m ≥ 8 no axis is available. An available axis cannot be matched
at any order. If it were, delete its mate. R would still force
the blocker, so the mate could be restored at zero, contrary to
criticality. If all axes are available we must have O = F since
R with F is already uncolourable.

## 2. A second test using R with the missed basis

Let H be the induced graph on R ∪ F. It has at most 33−m rays
and exactly T−q bases. Indeed every basis crossing between R
and O uses a matched pair and hence a vertex outside F.

Label each matched edge by its blocker and each unmatched axis
by its own blocker. Temporarily treat the labels as separate,
even if they denote the same ray. A bit word on these labels
specifies the following test in O.

* At a one forbid all vertices of that label.
* At a zero require the corresponding edge to be hit if there
  is one.
* Always require F and impose all perpendicular pairs in O.

Retain only **unsuccessful** words in which the three axis bits
are not all one. The word induced by **any colouring of H**
must be retained. Indeed keep its R part and choose a new F
together with the rest of O if the test succeeds. Thus any
label never on in a retained word is **forced zero in H**.
Splitting repeated labels in the test only weakens the deduction.

Use the following exclusions at T ≤ 14.

* m = 10, q = 5. No axis label can be forced zero. It occurs
  in a basis of R. Selecting it leaves at most eight bases,
  possible by [027c](../zero-arcs/027c-nine-required.md).
* m = 11, q = 5. No label can be forced zero. A covered label
  is as before. An uncovered label would be an external ray
  forbidden at one by at most nine bases on at most 21 covered
  rays, contrary to [056bm](../base-types/056bm-external-zero.md)
  or 027c.
* m = 11, q = 4. A forced zero must be uncovered. Otherwise
  select it and discard its incident bases. At most nine
  geometric bases remain, on at most 21 covered rays, as before.
  All geometric bases on their union are retained since the
  selected ray is absent. Two **distinct** uncovered forced
  zeros are impossible. Delete one, which can always be restored
  at zero. The other would be forced by at most ten bases on
  at most 21 rays including itself, contrary to
  [056bl](../base-types/056bl-forced-zero.md). Two labels
  with vertex sets at distance one or two in O are necessarily
  distinct. In one plane the perpendicular partner is unique,
  and a common neighbour of distinct rays of the plane must be
  the blocker outside O. In the distance-one test here both
  forced labels are matched edges, since axis labels are covered.
* m = 12. H itself has at most 21 rays and at most nine bases.
  Use 056bl directly.

We make no exclusion from this test at m = 10, q = 4.


## 3. Exhausting the small graphs

Run [remainder.py](remainder.py) with Python 3.10 or later and
nauty geng. An optional first argument specifies its path.

    python3 -B remainder.py /path/to/geng

Generate connected square-free graphs (no four-cycles even with
chords) of minimum degree two by `geng -cqfd2 m`. Require exactly
one triangle F. Enumerate the matchings of §1 by repeatedly
taking an unmatched non-axis vertex and trying each still
available neighbour. Apply the axis test of §1, then the type
test of §2. Both independent-set tests branch on each remaining
choice at a missed requirement.

The last filter uses only signs. Apply it first on O, then
with any subset of matched edges whose normals are pairwise
known distinct by the distance test of §2. Add these normals
with the two incident edges each. This induced graph is known
exactly by the blocker condition, and all added normals are in S.

For oriented representatives and a path p,x,y,q of perpendicular
pairs, allowing p = q, put D(x,y,p) = sign det(x,y,p).
The three vectors in each such determinant are independent
since y and p are distinct rays perpendicular to x. Use

    D(x,y,p) = −D(x,p,y),
    sign(p·q) = −D(x,y,p) D(y,x,q).

Indeed only the component along x × y contributes to p·q.
Prescribe all mutual dot signs positive on the added normals
and each self sign positive. Test consistency of these equations
by binary elimination with the minus sign encoded by one.

| m | Graphs | With matching | Axis test | Type test | Sign test |
|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 1 | 1 | 1 |
| 4 | 0 | 0 | 0 | 0 | 0 |
| 5 | 2 | 0 | 0 | 0 | 0 |
| 6 | 3 | 2 | 0 | 0 | 0 |
| 7 | 10 | 6 | 1 | 1 | 1 |
| 8 | 28 | 18 | 0 | 0 | 0 |
| 9 | 112 | 67 | 0 | 0 | 0 |
| 10 | 533 | 346 | 12 | 2 | 2 |
| 11 | 3,126 | 1,928 | 196 | 4 | 2 |
| 12 | 22,707 | 13,749 | 1,795 | 5 | 1 |

From the matching column onwards counts include repeated
isomorphic matchings. The checker verifies isomorphism of every
survivor, including its matching, to the corresponding row here.

| m | F | Matched pairs | Other edges outside F |
|---:|---|---|---|
| 3 | abc | | |
| 7 | beg | ad cf | af cg dg |
| 10 | cgj | fj ae dh bi | bf ag ah bh ci ei dj |
| 11 | cgh | bf ai dj ek | ae dg ah bi di ej fj bk ck |
| 12 | gjl | ag ej dl ch fi bk | bg ah dh ai ei cj dk ek fl |

At m = 7 the axes b,e are available. For either, choose a,c
from the two pairs. Thus R forces two ones and needs at least
23 rays. Its T−3 bases must number at least eleven since ten
geometric bases forcing one need 24 rays by
[056bk](../base-types/056bk-costs.md). Fewer than ten are
impossible by selecting a neighbour of the forced one in a
basis through it, using 027c for the other bases. This gives
the stated exception.

## 4. The three sign contradictions

In the orthonormal frame F orient the three axis blockers
coherently. Choose axis signs making all their nonzero entries
positive. Indeed each pair shares just one coordinate, in
which the signs must agree. Any further blocker must be
orientable to agree with every one of them.

### Twelve vertices

Use axes g,j,l. The ray k is perpendicular to d and e. Hence
its projections to the planes of the j and l blockers are those
blockers, by the matched edges ej and dl. Neither projection
vanishes since k differs from j,l. Each projection has both
coordinates nonzero and of the same sign. Thus k = (1,y,z) with y,z positive. The blocker of bk is
parallel to the projection of g onto the plane perpendicular
to k, so one representative is

    (−y²−z², y, z).

Its dot product with the g blocker is positive but its dot
product with the j blocker (1,0,z) is negative.

### Eleven vertices

Use axes c,g,h. Write the rays a,d,k as vectors

    A = (a,1,0),    D = (1,0,d),    K = (0,k,1)

using the same lower-case letters for their three nonzero
parameters. By the edges in the table take

    I = A × D,     E = A × K,     J = D × E,
    B = I × K,     P = B × J

for i,e,j,b,f. Four blockers are represented by

    V₀ = B × P,     V₁ = A × I,     V₂ = D × J,     V₃ = E × K.

Write U = 1+adk and W = (1+a²)d−ak. Direct products give

    V₀·V₁ = (k(1+d²)−ad) W²,    V₀·V₂ = a d² U W,
    V₀·V₃ = d k² U²,             V₁·V₂ = a² U,
    V₁·V₃ = −k W.

All products must be nonzero. The sign of V₀·V₁ must equal
both the sign of aW by the triangle 012 and the sign of
−dkW by 013. Hence adk < 0. But then W has the sign of d,
and k(1+d²)−ad has the sign of k, opposite to aW.

### Ten vertices

Use axes c,g,j. The axis blockers are proportional to
(0,1,u), (1,0,v), (1,t,0) with u,v,t positive. Write

    f = (t,−1,0),    i = (0,w,1),    a = (−r,0,1).

Here r,w are nonzero. By perpendicularity take

    b = (1,t,−tw),    h = a × b = (−t,1−L,−rt),    L = rwt.

The blockers of ae, bi, dh respectively have representatives

    G = (r,(r²+1)w,r²),
    C = (t(1+w²),−1,w),
    J = (rt²,rt(L−1),−t²−(1−L)²).

These follow by projecting i onto a⊥, c onto b⊥ and j onto
h⊥, with a sign reversal on the last projection.

The displayed C is correctly oriented since C·(1,t,0) = tw².
Thus uw > 1, so w > 0. Likewise J·(1,t,0) = r²wt³ is positive.
Now J·(1,0,v) > 0 gives r > 0, hence G also has its correct
orientation. From J·(0,1,u) > 0 we obtain

    L(L−1) > uw (t²+(1−L)²) > t²+(1−L)²,

or L > 1+t². But

    C·J = (1+t²−L)(C·G),

contradicting positivity. This finishes the proof.
