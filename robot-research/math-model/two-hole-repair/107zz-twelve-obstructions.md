# Twelve obstructions at nineteen rays, all projecting

Use nine real bases in dimension three including all
geometric bases on their union. Mark rays with at most
five marks, counted per occurrence. Call the remaining
rays available and weight them by occurrence count. Use
every perpendicular pair.

**Theorem, computer-assisted.** Suppose exactly nineteen
rays are available. If no independent selection of available
rays meets eight bases, there are exactly **twelve possible
weighted sets of available rays** up to isometry. Each has
five lists of size three, three pairs and one singleton,
and exactly three rays of weight two. None admits Euclidean
representatives over any totally real number field.

**Corollary, any order.** Take an uncolourable family of
real rays with all geometric bases and all perpendicularities.
Two compatible choices x,y meet all but nine bases.
Mark the slots perpendicular to either choice in those nine
bases. At **most five marks and at most nineteen available
rays** imply that x,y extend to an independent selection
meeting **all but one basis**. There is no assumption on
multiplicities.

At 30 rays in the covered flat case with thirteen geometric
bases, take any two compatible ordinary rays x,y, each in
two bases. The corollary applies whenever **M ≤ 5 and
ζ ≤ 4**, with M the marks and ζ the number of ordinary
rays perpendicular to either choice. Indeed, at M = 5
there are 7−ζ remaining available ordinary rays and thus
22−(7−ζ) = 15+ζ available rays in total. At M ≤ 4 use
[107zg](107zg-four-marks-repair.md). This removes the
restriction on isolated bases in
[107zq](107zq-one-isolated-triple.md). It allows extra
perpendicularities between ordinary rays.

## 1. Resolving the weighted graphs

Use the output of [107zy](107zy-nineteen-available-graphs.md).
O is the unique placement of
[090h §3](../matching-cuts/090h-three-repeats-fail-on-thirty.md).
That proof determines its nineteen available rays using
their own edges. For the other graphs use the following
seeds (a,b,c,d), numbered from zero in
[nineteen_available.txt](nineteen_available.txt).

| Graph | Seed | Polynomial h(z) | Signs of (X,Y) at real roots |
|:---|:---|:---|:---|
| A | 18,13,15,12 | 92z⁴−120z³+36z−9 | ++ ++ +− +− |
| B | 14,12,13,0 | 27z⁶−18z⁵+57z⁴−28z³+13z²+14z−1 | ++ ++ |
| C | 5,10,12,14 | 8z⁴−19z³−4z²+13z−2 | +− ++ +− ++ |
| D | 14,15,3,5 | 2z²−7z+4 | +− ++ |
| D | same | 2z²+z−2 | +− ++ |
| E | 0,9,8,6 | z⁴−12z³−20z²+4 | ++ −+ ++ −+ |
| F | 18,17,14,1 | z⁴−2z³−4z²+5z+5 | ++ −− −− ++ |
| G | 13,1,3,16 | 4z⁶−12z⁴+6z²−1 | ++ ++ |

The only perpendicularities on each seed are ab,ac. Use
a positive metric diag(X,Y,1) and write

    a = (1,0,0),    b = (0,1,0),    c = (0,1,1),    d = (1,1,z).

Indeed after fixing the three axes starting with a,b,
the last two entries of c and first two of d are nonzero.
Rescale the axes and individual representatives to give
these forms. We have Y+z ≠ 0 since c,d are nonorthogonal.

As in [073e §4](../three-colours/073e-nineteen-weighted-rays.md)
successively form normals of pairs of known rays to obtain
the other fifteen. Common factors of the three entries may
be cancelled since a cross product of distinct rays must
be nonzero. Take the unspent edge equations at each step.
In each nonzero equation retain each distinct irreducible
factor once, omitting factors of strict sign. This last
test requires coefficients of one sign, even powers of z
and a term independent of z.

Add tXY(Y+z)−1 and compute a lexicographic Gröbner basis
in t,X,Y,z. The part free of t gives X,Y as polynomials
of z and a univariate polynomial with the irreducible
factors h in the table. The signs in order of increasing
real root are certified by rational interval arithmetic.
For each factor reduce the representatives and dot
products modulo h. All rays are distinct. The required
graph is exact except for F, which forces the additional
edge 7,17, eliminating it. Thus each remaining positive
root gives one labelled placement up to isometry.

To see that the parameter is intrinsic, write C for
squared cosine and D = X+Y+z². Then

    C(b,c) = Y/(1+Y),       C(a,d)/C(b,d) = X/Y,
    C(b,d) = Y/D,           C(c,d) = (Y+z)²/((1+Y)D).

These recover Y, X, D, z² and finally z. Distinct roots
therefore give distinct labelled placements. The field of
squared cosines is exactly ℚ(z).

For each of A through E the weighted graph has only the
identity automorphism. For G it has two automorphisms.
The nonidentity changes at least one of the four displayed
squared cosines, checked by cross multiplication modulo h.
It must interchange the two labelled placements. So O
contributes one weighted set, A through E two each and G
one, totalling twelve.

For B and G the squared-cosine field itself has nonreal
embeddings. For A,C and both factors of D some embedding
has Y < 0 and hence C(b,c) outside [0,1]. For E some
embedding has X/Y < 0. No such embedding can extend to
a real embedding of a field of Euclidean representatives
since their squared cosines must still lie in [0,1].
This excludes every totally real field of representatives,
as already established for O in 090h.

## 2. Two choices force a colouring in every obstruction

For at most eighteen available rays use
[107zf](107zf-all-failures-through-eighteen.md).
At nineteen, O is handled by
[107zv](107zv-projecting-nineteen.md). Assume one of the
other weighted obstructions occurs. The nine missed bases
include all geometric bases on their union, since x,y do
not belong to that union.

Complete each of the three pairs to a basis. Write n₀,n₁,n₂
for their normals and s for the singleton. The three
normals are linearly independent in every list assignment,
verified in the fields above. One choice, say x, must be
perpendicular to two of them, so try each of the three ways
to leave nₖ for y. Write N for common normal. The two
missing mates p,q of s must be blocked one by each choice,
since neither choice equals s. This forces, with indices
modulo three,

    x = N(nₖ₋₁,nₖ₋₂),     p = N(s,x),     q = N(s,p),     y = N(nₖ,q).

All required cross products are nonzero. Exclude an
assignment if x,y are perpendicular or either blocks an
available ray. In all remaining assignments the 26 rays
are distinct and the first 24, including the marks, give
exactly the nine bases. Each list assignment occurs in
at least one such trial. Maximum independent weight on
the available rays is seven by direct check. Thus these
are actual failures at nine bases, verifying existence in
the first theorem.

Now choose an independent S consisting of x and choices
on the first 24 rays meeting all nine bases. **Such S
always exists, and every such S passes**

    N(y,u) · N(y,v) ≠ 0       for all distinct u,v in S.

An enumeration modulo each factor h suffices, since all
contacts are tested by equality to zero. The counts are
per factor, independent of which positive root is taken.

| Graph | Trials | Valid | Passing S across valid trials |
|:---|---:|---:|---:|
| A | 15 | 15 | 344 |
| B | 9 | 8 | 169 |
| C | 15 | 15 | 321 |
| D, first factor | 15 | 14 | 284 |
| D, second factor | 15 | 15 | 306 |
| E | 15 | 15 | 326 |
| G | 3 | 3 | 56 |
| Total | 87 | 85 | 1,806 |

As in [107zd §2](107zd-projecting-a-choice.md), every
basis still missed contains y. At least one of its mates is
compatible with all of S, since otherwise the two mates
are perpendicular normals N(y,u), N(y,v). Choices of a
mate in different bases through y are automatically
compatible. This colours the whole family, contradicting
the hypothesis and proving the corollary.

## 3. Replay

Use Python 3.10 or later with SymPy and assertions. Run
`python3 -B nineteen_geometry.py`. The [checker](nineteen_geometry.py)
uses the eight representatives checked in 107zy, the
polynomial construction of 073e and the independent choices
of 107zd. All arithmetic tests use integers or rationals.
