# Any interior gives the exact field through 31

Let X be a ray-critical uncolourable family of at most 31 distinct
real rays in dimension three. Use every perpendicular pair and
all T geometric bases. Suppose an independent set S meets every
basis except F and generates X by common perpendiculars. Write

    K = ℚ(c(x,y) for x,y in X),    L = ℚ(c(x,y) for x,y in S),

where c denotes squared cosine.

**Theorem, partly computer-assisted.** If **even one member of S
has no zero coordinate in F**, then K = L.

The argument eliminates the four possible interiors of
[107k](107k-an-interior-and-the-field.md) by using the three short
chains of [107l](107l-counting-three-chains.md). Their scalar
projection equations already give a **finite list of algebraic
parameters**, without the graph on the remaining rays. For each
entry a reduction modulo a prime certifies a colouring that works
for a whole family of completions. No angular tolerances enter
the proof.

The hypotheses about generation and an interior are separate.
Through 31 the first holds whenever one axis of F has at least
two blockers by [064g](../island-skeleton/064g-through-thirty-one.md).
Through 30 with T ≤ 14 use [107i](107i-two-generating-classes.md).
A failure of generation can itself cost a square root as in
[064i](../island-skeleton/064i-one-square-root.md). This proof
also leaves open the case of S entirely in the three planes of F.

## 1. Parameters and budget

Suppose K differs from L with h positive, where h counts the
interiors of S. Use 107k and 107l. Write the six blockers of
S in the three coordinate planes in the form

    A(a) = (0,1,a),     B(b) = (b,0,1),     C(c) = (1,c,0).

Parametrise their slopes by

    a = w√(q/p),   a′ = √(q/p)/w,    b = √p u,    c = v/√q,

where p+q = 1, p,q > 0 and 0 < w < 1. Each of u,v ranges
independently over two nonzero numbers with product −1. The
possible selected interiors are among the four rays

    t(u,v) = (1−wuv, √q(v+wu), −√p(u+wv)).

For each actual selected interior the two placements determine
its index pair by 107k §2, orienting their unit representatives
so their difference is perpendicular to A(a). Put

    r = w²,    x = u²,    y = v²,    K₀ = wuv = abc.

Here one choice of each parameter has been fixed. The other
choices have squares 1/x and 1/y. All of p,q,r,x,y are in L
by the slope products and squared coordinates of 107k. But K₀
lies in K and changes sign under the other embedding over L by
107l §2. In particular K₀ is outside L and K₀² = rxy.

Use one shortest obstruction chain for each of the three axes,
as in 107l §1. A chain has j contacts and j+1 sides, with
retained choices at its ends. The sum J of the three j values
satisfies

    j_A ≥ 2,    j_B,j_C ≥ 1,    4 ≤ J ≤ 8−h,    2 ≤ h ≤ 4.

Here J ≤ 8−h follows from N ≥ 15+2h+2J and N ≤ 31. By 107l
and [056x](../base-types/056x-twelve-through-thirty.md), it
suffices to consider N = 30 or 31, with 11 ≤ T ≤ 14. For 31
rays at least eleven bases are needed simply by coverage.

## 2. Projection equations

For a chain let d be the inner product of the transverse unit
directions in its two planes. Use H for a transverse to axial
ratio at an end, as in 107l §2. The two retained choices have

    H₁H₂ dʲ = −1.                                                (1)

They are both blockers or both interiors. Write

    P = p+rq,   Q = q+rp,    D_A = r/(PQ),
    M = 1+px,   L₁ = 1+p/x, D_B = q²/(M L₁).

Here D denotes d². At C exchange p,q and u,v in the B
calculation. Indeed the change of coordinates (X,Y,Z) to
(X,−Z,−Y) exchanges the two parameters of each interior.
It exchanges the two A slopes after reciprocation. The C
blocker parametrised by v becomes the B blocker parametrised
by −1/v.

For two blocker ends use 107l §3.

* At A the chain has even j. By the same exchange of coordinates
  we can require its ends to be the two B blockers with shorter
  slope a at both end normals. Then P = D_A^(j/2).
* At B the chain has odd j, with both ends the larger A blocker.
  Equation (1) gives r = D_B^((j+1)/2). Use the exchanged rule
  at C.

The case of blocker ends at all three chains is impossible.
Indeed P ≤ D_A implies P²Q ≤ r, which gives r ≥ pP(1−r) by
PQ = r + pq(1−r)². Hence r ≥ p²/(1+p²). If p ≤ 1/2, the
C chain requires r ≤ p²/(1+q)², too small. Otherwise the B
chain requires r ≤ q²/(1+p)², again too small.

### Which interior ends to use

At an end t(u,v) the two possible A ratios are

    −(Pu+wv)/(√P(1−wuv)),        −(wu+Qv)/(√Q(1−wuv)).

At B call the end **matched** when its normal has parameter u
and **unmatched** when the parameter is −1/u. The ratios are

    (M−wquv)/(√(q M)(v+wu)),     (q−wv(u+p/u))/(√(q L₁)(v+wu)).

For either chain the end parameters must differ in **exactly
one** position. Here are details of the sign test. Multiply
the numerators and denominators of the A ratios by 1+wuv and
the B ratios by v−wu. The numerators, ignoring the common
minus at A, split into the following two terms.

| Ratio | First term | Second term |
|---|---|---|
| A short | u(P+r v²) | wv(1+P u²) |
| A long | v(Q+r u²) | wu(1+Q v²) |
| B matched | v(M+r q u²) | −wu(M+q v²) |
| B unmatched | v(q+r(u²+p)) | −w(uq+v²(u+p/u)) |

The second term divided by the first is a nonzero L-multiple
of K₀. Its sign is that of uv at A and of −uv at B. Factor
out each first term divided by its denominator in (1). The
combined factor, including dʲ, belongs to L or to K₀L by the
displayed formulas. In the first case the two ratios of terms
must sum to zero. In the second case their product must be −1.
Either condition requires opposite signs, proving the test.
In particular the number of different end indices is at most h.

### A chain with interior ends

For even j use the exchange of coordinates to start on the
shorter A normal. Write D = D_A and k = j/2. For odd j the
budget requires j = 3. Read the chain in the direction starting
on the shorter normal. Exchanging coordinates and reversing
the chain if necessary, take u fixed in the odd case.

| Tag | Condition on ends | Equations |
|---|---|---|
| Fv | Same v, even j | x = 1,  y = (1−P Dᵏ)/(r(1−Dᵏ/P)) |
| Fu | Same u, even j | y = 1,  x = (P−r Dᵏ)/(P(r−P Dᵏ)) |
| O | Same u, j = 3 | y = 1/(1+D),  x = (1−Q D²)/(r−P D²) |

To check this, write the ends as (u,v) and (s,t). For even j
clear the denominators of (1). We have

    (Pu+wv)(Ps+wt) + P D^(−k)(1−wuv)(1−wst) = 0.

The part changing sign under conjugation after taking the
products forces u+s = 0 for fixed v, or v+t = 0 for fixed u.
This gives the first two rows by substitution. The Fu row
with j = 2 is impossible since r/P = D Q < D. For j = 3
the equation is

    (Pu+wv)(ws+Qt) + w D^(−2)(1−wuv)(1−wst) = 0.

Divide by w and compare the two parts at s = u, t = −1/v.

### B chain with interior ends

Here D = D_B, and k = (j+1)/2 in the odd rows. In this table
x and y are the squares at the **first** end. The other end
changes u to −1/u or v to −1/v, as indicated by which stays
fixed. Denote by

    f(M) = (1−M D/q)/(1−q D/M),     f(L₁) = (1−L₁ D/q)/(1−q D/L₁).

| Tag | Fixed | j | Ends | Equations |
|---|---|---:|---|---|
| D | v | 1 or 3 | Both unmatched | x = 1,  y = (r−Dᵏ)/(1−r D^(k−1)) |
| B | v | 3 | Both matched | x = 1,  y = (r−D^(k−1))/(1−r Dᵏ) |
| L | v | 2 | Matched then unmatched | x = f(M),  y = (r−D)/(1−rD) |
| M | u | 2 | Both matched | y = 1,  rx = f(M) |
| U | u | 2 | Both unmatched | y = 1,  rx = 1/f(L₁) |
| O | u | 3 | Matched then unmatched | y = 1/(1+D),  rx = (1−M D²/q)/(1−L₁ D²/q) |

For a check, let U₁,U₂ be the numerators in the B ratios and
let m₁,m₂ denote M or L₁ according to the actual normal at
each end, using the same two numbers M,L₁ at both ends.
The cleared equation is

    U₁ U₂ + R (v+wu)(t+ws) = 0,

where R = q² D^(−k) for odd j, and R = q m₁/D for j = 2.
Separate the terms linear in w from the others. At fixed v
and odd j the linear terms require u−1/u = 0 in both rows.
The both-matched case at j = 1 would give y < 0. With fixed
v and j = 2 the linear terms give x = f(M), equivalently

    p x² + 2 q x − 1 = 0.

For fixed u and j = 2 they require v−1/v = 0. For fixed u
and odd j, reading from the matched end, they require

    (D^(−k)−1)v + (D^(−k)−1/D)t = 0.

This is impossible for j = 1 and gives row O for j = 3. The
remaining equations in the table are the constant and quadratic
terms combined. No zero denominator has been dropped. In the
A rows the corresponding numerators are positive, and in the
B rows M D/q = q/L₁ < 1 and similarly for L₁.

## 3. Eliminating the parameters

The [verifier](field_chains.py) labels a chain with blocker ends
P. Interior ends have labels 0,1,2,3. Their two bits change u
and v respectively, with the low bit changing v. Try J through
six, keeping at most 8−J different interior labels. For an A
chain with interior ends, we can independently relabel the two
parameter pairs to make the first end 0. With blocker ends at A,
we can use 0 for some interior end. Reversing a chain permits
ordering the ends unless a specified end must come first for a
mixed pair. This leaves 117 lists.

Use the equations of one interior-end chain to specify two
variables. In B row L solve for p = (1−2x)/(x²−2x), and
similarly at C. The denominator cannot vanish by that row.
Substitute into the remaining equations. For the resulting
two variables the program uses the following exact checks.

* Take polynomial numerators and factor over the rationals. A
  factor of constant sign can be removed. For this test change
  an input z in (0,1) to Z/(1+Z) and clear the denominator.
  If all nonzero coefficients have the same sign it cannot
  vanish on positive inputs.
* For every choice of one remaining factor per equation take
  pairwise resultants in the second variable. Their greatest
  common divisor, including any equations in the first variable
  alone, is nonzero. Factor this eliminant, omitting factors
  without roots in the required interval.
* For each irreducible factor f, reduce the equations as
  polynomials in the second variable over ℚ[α]/(f). Compute
  their greatest common divisor. A constant excludes this case.
  A linear polynomial gives the second variable in the field.
  For any higher degree repeat the elimination in the opposite
  direction with f added. This suffices in all cases. Discard
  undefined substitutions, zero parameters, and p or r equal
  to one.

There remain 30 representations of p,r,x,y by rational
polynomials in one root α. Their degrees are at most 27,
meaning the degrees of f. They can include extraneous entries.
In every actual case α belongs to L, since it is one of
p,r,x,y. Thus K₀ still lies outside ℚ(α).

## 4. A list of bases covering all blocked leaves

Use the ten formal centres consisting of the six blockers and
all four possible interiors. The list consists of

* F and all the sides of the three chains,
* for every ordered pair s,t of different formal centres,
  the basis (s,n,s×n) where n = s×t.

Indeed, the first pair of each chain starts with the normal
to the first centre and the retained end choice. The second
leaf of that pair is the common normal to its centre and first
leaf. Continue with the new leaf and the next centre. Thus
all these labelled rays are obtained by taking perpendiculars.

In any actual completion **every met basis with a blocked
leaf occurs in this list**. That leaf is perpendicular to
its centre and a second member of S, giving the second rule.
The calculation can include labels which are absent from X,
and different labels may represent the same ray. An independent
selection of labels meeting the required bases still works on
restriction to X. Take the rays of X having at least one selected
label. This gives at least one ray per actual listed basis and
at most one by independence.

The remaining bases have two free leaves, both private. Here
and below they exclude the chain sides. Let m be their number
and W their set of distinct selected centres. Relative to the
count of [107l §1](107l-counting-three-chains.md) each such
basis costs one more private leaf. Thus

    11 + h + J + T + m ≤ N ≤ 31.
    T − 4 − J ≥ h + number of blockers in W.

The second inequality holds because the T−4−J met bases outside
the chains must accommodate all h interiors of S as well as
each such blocker. Therefore m ≤ 3 since T ≥ 11, J ≥ 4, h ≥ 2.

First try forcing **all centres of W** when colouring the list.
This meets every remaining basis too. Enumerate W using the
inequalities above, replacing h by its lower bound given by
the union of the interior chain ends and the interiors of W.
Of 273 tests over the 30 representations, only eleven fail.

In all eleven, the same count gives m = |W|. Thus each remaining
basis has its own centre. By the generation hypothesis there
is a first one of the 2m private leaves inserted by closure
from S. Besides its centre, it has a known neighbour c. Since
it is free, c lies outside S. Since no remaining leaf has yet
been inserted, c has a label in the list of §4 outside the
ten centre labels, either as an F axis, a chain leaf, or in a
met basis with a blocked leaf. The remaining basis with this
first leaf therefore has form

    (s, s×c, s×(s×c)),       s in W.

For each choice of s and of the label of c, append just this
basis and force W except s. All 3,648 tests admit colourings.
This handles the remaining bases without enumerating their
contacts.

## 5. Certifying the colourings modulo a prime

To verify the independent selections, it suffices to certify
**nonzero inner products**. In each representation work in
scaled coordinates with metric

    diag(1, qy, px),

corresponding to frame vectors e₁, √q v e₂, √p u e₃. All ten
centres then have representatives over ℚ(α,K₀). For example
the A slopes after scaling are K₀q/(px) and K₀q/(rpx).
Writing U = 1 or −1/x and V = 1 or −1/y, the four interiors
become

    (1−K₀UV, V+K₀U/y, −U−K₀V/x).

For perpendiculars use the ordinary coordinate cross product
followed by the inverse diagonal metric.

For each irreducible f use one prime ℓ with the following
properties.

* Its reduction preserves the degree of f. All rational
  coefficient denominators in the representation are units.
* There is a root a of f modulo ℓ at which p,q,r,x,y are
  nonzero and rxy has a nonzero square root b.

The verifier finds and checks the prime, root and square root.
Map α to a and K₀ to b. This preserves all zero identities
used in computing inner products. Indeed normalise f to a monic
polynomial over rationals with denominator prime to ℓ. Adjoin
its root and then the root of Z²−rxy, still irreducible over
ℚ(α) since K₀ lies outside. Reduction by these two monic
polynomials gives unique representatives in the generated
ring. All required inverses have nonzero images. Hence a
nonzero dot product after reduction was nonzero originally.
The same reasoning applies to every real placement described
by the representation, independently of the real root chosen.

For the list of §4, forbid every pair with zero reduced dot
product. Branch on a listed basis with fewest available
choices. Verify the resulting selections against the full
list and all their pairwise dot products. In the appended
basis tests, choose one of the two new leaves and forbid all
labels perpendicular to it before the same search. This
completes the proof.

## 6. Reproduction

Use Python with assertions and SymPy. I used Python 3.14 and
SymPy 1.14. The [script](field_chains.py) prints the surviving
chain identifiers, degree, prime, residue of α and any sets W
needing the second test. Uppercase A,B,C denote the first
blockers in each pair and lowercase the second.

    nice -n18 python3 -B field_chains.py

| Chain lists | Representations | Force tests | Needing the second test | Appended bases | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 117 | 30 | 273 | 11 | 3,648 | 0 |

Repeating the prime search from 2,000,000,011 instead of
1,000,000,007 gives the same counts with different primes.
