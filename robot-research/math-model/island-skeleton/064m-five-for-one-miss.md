# Five selected rays are needed to miss just one basis

**Hand theorem.** Take any finite family of distinct real rays
in dimension three with a list of required orthogonal triples
and all perpendicular pairs imposed. If it is uncolourable,
any independent selection meeting all but one required basis
has **at least five rays**. Any independent selection meeting
all but two has at least four.

Equivalently **four pairwise nonorthogonal centres with any
number of bases through them, plus one arbitrary further basis,
always admit a colouring**. The centres need not be coplanar.
Three such centres allow two further bases. The colouring
may change which centres are selected. No bound on the number
of rays is used.

For example, writing r(x) for the number of listed bases through
x and T for the total, in an uncolourable system

    Σ_{x∈S} r(x) ≤ T−2         for |S| ≤ 4,
    Σ_{x∈S} r(x) ≤ T−3         for |S| ≤ 3,

whenever S is independent. At thirteen bases, four rays each
in three bases cannot be pairwise nonorthogonal. At fifteen,
an independent set cannot have multiplicities 4,4,3,3.

The earlier bound in [064 §2](064-one-failure-generators.md)
was four for one miss. To improve it, first try changing a
single centre. Failure specifies a right angle after projection.
Several such angles leave only two cases. In each, changing
two centres together works.

## 1. Changing one centre

Suppose an independent set S meets all listed bases except F.
If an axis of F has no blocker in S, add it and we are done.
Here a blocker means a perpendicular ray. A member of S cannot
block two axes since it would be the third axis of F. So there
are three nonempty and disjoint sets of blockers.

Write R(A,B,C) when the projections of B and C onto A⊥ are
perpendicular. For arbitrary nonzero representatives this says

    (A·A)(B·C) = (A·B)(A·C).                                    (1)

For distinct members of S this is possible at only one of
the three vertices. Indeed, with unit representatives the
absolute overlap on BC is strictly smaller than on AB and AC.

Suppose f in F has just one blocker A. Remove A, select f
and keep the rest of S. Any now missed basis is through A
and does not contain f. Its two other slots are both compatible
with f. Indeed in A⊥ the only perpendicular to f would have f
as partner. Pairs from different such bases are mutually
compatible for the same reason. If every pair has a slot
unblocked by S minus A, choose such slots and finish.

Otherwise the two slots of some pair are blocked by B,C
in S minus A. They are different since their common perpendicular
would be A. Projecting onto A⊥ gives R(A,B,C).
In particular |S| = 3 is impossible in a counterexample
since it would demand all three right angles on one triple.

## 2. Changing two centres

Here is the extension test used below, related to
[091j §1](../cubic-zero/091j-two-stars-and-two-bases.md).
Drop two different centres U,V. Pick a unit common normal H.
We have prescriptions P, an independent set to retain or add
which already meets F and every basis away from U,V. Suppose
all its members are nonorthogonal to H.

Choose unit directions W₁,W₂ perpendicular to H, in U⊥,V⊥
respectively, so p = W₁·W₂ ≥ 0. For a prescribed ray Y write

    sᵢ(Y) = (Y·Wᵢ)/(Y·H),
    Lᵢ = max({0} ∪ {sᵢ(Y) : Y in P}),
    Nᵢ = max({0} ∪ {−sᵢ(Y) : Y in P}).

The following inequalities suffice for extension to both stars.

    N₁ max(L₁,p L₂) < 1,      N₂ max(L₂,p L₁) < 1.              (2)

Indeed add H if present, or work with it temporarily as a
further selected ray and discard it at the end. A remaining
pair at star i has nonzero H coordinates and can be written

    H + t Wᵢ,       H − Wᵢ/t,       t > 0.

Choose the first member for t ≤ qᵢ = max(Lᵢ,p L₃₋ᵢ), the
second otherwise. Each is compatible with every prescription
by (2) and the threshold. Only choices of opposite signs
could conflict between the stars. A first choice at parameter
t in star i could block a second choice at parameter p t
in the other star, but p t ≤ p qᵢ ≤ q₃₋ᵢ. Thus they do not
conflict. This proves the test, including repeated slots.

## 3. Three different single blockers

Now |S| = 4. Suppose A,B,C block different axes of F and
D blocks none. Each of A,B,C has a right angle as in §1.
At least one must use the other two among A,B,C. Otherwise
each uses D and some other single blocker with strictly
smaller absolute overlap with D, impossible at the smallest.

Name the centres so that R(A,B,C) holds. The angles at B,C
both use D. They cannot both use each other, since the triple
B,C,D has at most one right angle. Thus, after interchanging
B,C if necessary, we have

    R(A,B,C),      R(B,A,D),      R(C,A,D) or R(C,B,D).          (3)

Use A as first coordinate axis, and the two perpendicular
projections as the other axes. Every centre has a nonzero
first coordinate. After sign choices and rescaling we have

    A = (1,0,0),    B = (1,b,0),    C = (1,0,c),    b,c > 0,
    D = (1,b,d).

The second coordinate of D follows from R(B,A,D). When
R(C,A,D) holds, d = c and we can name B,C so b ≤ c.
For R(C,B,D) we have (1+b²)(1+c²) = 1+cd.
In either case

    d > 0,           (1+b²)cd > b².                             (4)

Let f be the axis blocked by A alone. Since C does not
block f we can write f = (0,s,1). The projections of B,C
in f⊥ are perpendicular, being nonzero along the other two
axes in some order. Thus

    1+s² = bcs,         0 < s < bc.                              (5)

Drop A,B and prescribe C,D,f. Use H = (0,0,1), W₁ = (0,1,0),
W₂ = p(−b,1,0) with p = 1/√(1+b²). The two columns of
projected ratios are

| Prescription | s₁ | s₂ |
|:---|---:|---:|
| C | 0 | −pb/c |
| D | b/d | 0 |
| f | s | ps |

Only N₂ is nonzero. Its test is

    p²(b/c) max(s,b/d) < 1,

which is precisely what (4) and (5) provide. This finishes
the case.

## 4. One doubly blocked axis

Suppose A,B block different axes alone, and C,D both block
the remaining axis. There must be a right angle at A and
another at B.

They cannot both use C,D. Indeed use the frame F to write

    A = (0,1,a),     B = (b,0,1),     C = (1,c,0),     D = (1,d,0)

with a,b positive by reflection. No displayed parameter is
zero since no centre is an axis. By (1), R(A,C,D) would need
cd = −(1+a²)/a² < −1, whereas R(B,C,D) needs cd = −1/(1+b²).

Therefore we can exchange A,B and C,D as necessary to have
R(A,B,C). The angle at B is R(B,A,D) or R(B,C,D).

### If R(B,A,D) holds

Use again the coordinates of §3, including the first two
coordinates of D. The projections of B,C onto f⊥ are
perpendicular as before. The same holds for B,D, since D
blocks the same axis as C. Thus (5) holds and

    (1+b²)(1+s²) = bs(bs+d),      d = c+b/s.

Hence cd = c² + 1 + 1/s² > 1, giving (4). The very same
prescriptions and thresholds as in §3 work.

### If R(B,C,D) holds

Use the frame F coordinates at the beginning of §4.
The two right angles say

    b(1+a²) = ac,        cd = −1/(1+b²).

In particular c > 0, d < 0 and 0 < 1+cd < 1. Now drop C,D,
prescribe A,B and meet F by the common normal H = (0,0,1).
Put u = √(1+c²), v = √(1+d²). Use

    W₁ = (−c,1,0)/u,     W₂ = (−d,1,0)/v,     p = (1+cd)/(uv).

The ratios are

| Prescription | s₁ | s₂ |
|:---|---:|---:|
| A | 1/(au) | 1/(av) |
| B | −bc/u | −bd/v |

Only N₁ is nonzero. All three required products are below one,

    N₁/(au) = bc/(au²) = c²/((1+a²)u²) < 1,
    N₁p/(av) = N₁/(au) · (1+cd)/v² < 1,
    N₁p(−bd/v) = −b² cd(1+cd)/(u²v²) < 1.

The last uses −b²cd < 1. So (2) finishes this case and
proves the one-miss result.
## 5. Two missed bases

Suppose S has size at most three and misses precisely F,G.
If any axis can be added, either this meets both or we have
one miss with at most four selections. Thus all three axes
in each basis are blocked. There must be three members of S,
and each blocks one axis in each basis.

The bases F,G are disjoint. Indeed a shared axis would have
the same unique blocker. Another blocker determines a second
axis as its common perpendicular with the shared axis, forcing
the two bases to coincide. There is at most one perpendicular
pair between these disjoint bases. Two with a common end would
put that end in both bases. Two with distinct ends would give
two common perpendiculars to two different rays.

Thus for at least two of the three centres A, the two axes
it blocks are mutually compatible. Select both axes in place
of A. As in §1, any pair at A still needing a selection is
compatible with both axes. Hence failure requires the
right angle at A with the remaining two centres. This is
impossible for two different A on the same triple.
