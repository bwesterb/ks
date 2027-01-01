# Two stars and two further bases always extend

**Hand theorem.** Fix a real ray X in dimension three and two
distinct rays A,B in X⊥. Take any finite list of orthogonal
triples, imposing at most one selection on every perpendicular
pair. Suppose at most **two** listed triples contain none of
X,A,B. Then X can be selected while meeting every listed triple.

There is no bound on the number of triples through A,B, called
the two stars. Additional unlisted geometric bases are allowed.
The two stars may intersect. In particular any two specified
rays A,B can simultaneously receive zero if their common normal
and the two rays together meet all but two of the listed bases.

This extends the projection paths of
[056br](../base-types/056br-two-stars.md) and
[056br2](../base-types/056br2-two-star-consequences.md)
to deal with simultaneous choices on two additional bases.

### A prescribed choice

Use unit representatives for squared heights |X·v|². Call
rays other than X nonorthogonal to X active, and rays in X⊥
horizontal. With X selected, a listed basis through X is met.
In each remaining basis through A or B choose one of the
other two slots, its leaves. Both leaves are active.

We prove the following stronger extension result.

* In addition to both stars, take one **full basis** G of
  active rays. Prescribe any ray f of squared height at least
  **1/3**, possibly X itself. One can select X and f together
  with an independent choice on the stars and G.

This proves the theorem if either exceptional basis is full.
Call it G, and choose a highest slot f in the other exceptional
basis, or X if there is no other. Such a slot has squared height
at least 1/3.

If neither is full, all requirements away from X are pairs of
active rays whose planes contain X. Select a highest leaf of
each pair. Two such selections can be perpendicular only when
both have squared height 1/2 and their plane contains X. But
the partner of a leaf is unique, given by projecting X into
its perpendicular plane. Thus the same pair would occur twice.
Use the same choice at repetitions.

## 1. The leaves forced by one ray

Discard repetitions and delete all bases containing X. The
remaining two stars are disjoint. Their leaf sets could
intersect only at X and each leaf is active. Identify X with a
unit representative. Choose
unit vectors U,V in X⊥ so that

    A⊥ = span(X,U),      B⊥ = span(X,V),      0 ≤ p = U·V < 1.

Each pair of leaves has representatives

    Pᵢ = X + tᵢ Wᵢ,        Nᵢ = X − Wᵢ/tᵢ

for Wᵢ equal to U or V and tᵢ > 0. Leaves of different pairs
at the same centre have no contacts. Contacts across stars are

    Pᵢ ⟂ Nⱼ   precisely when   tⱼ = p tᵢ.

These arrows i → j form disjoint directed paths, since each
pair has at most one predecessor and successor and t decreases.
On each path a valid choice takes N on an initial segment
and P thereafter.

A prescribed active ray excludes any perpendicular leaves.
This gives lower and upper bounds on the length of the initial
segment. A ray is called **forbidden** if these conditions are
inconsistent on some path. A leaf itself is always possible, as
is X, which excludes no leaves.
For a ray that is possible, the bounds force certain leaves,
namely those selected at every allowed length.

For any two individually possible prescriptions f,g, a common
extension over the stars exists unless g is perpendicular to
f or to a leaf forced by f. Indeed an empty intersection of
two allowed intervals means that one of the leaf exclusions
from g contradicts a forced choice from f. This works also
when one of the prescribed rays is itself a leaf, since
selecting it excludes its partner.

### Individually forbidden rays

Recall the bounds of 056br2 §1. A forbidden unit ray g has
to exclude Nᵢ and Pⱼ on one path with i before j. These pairs
must belong to opposite stars, since g cannot exclude two
distinct leaves at one centre. Hence p > 0. Put

    h = X·g,      u = U·g,      v = V·g.

For the length m ≥ 1 from i to j the slope formula gives

    h² = −pᵐuv,       uv < 0.

As −uv ≤ (u−v)²/4 ≤ (1−p)(1−h²)/2,

    h² ≤ p(1−p)/(2+p(1−p)) ≤ 1/9.

Also the squared component of g along (U−V)/‖U−V‖ exceeds
1/2. Indeed, denoting that component by e and the component
along (U+V)/‖U+V‖ by d gives

    (1−p)e² = (1+p)d² + 2h²/pᵐ.

Thus G has at most one forbidden slot. The prescribed f is
individually possible by its height.

## 2. Six vectors suffice for the forced choices

Rescale f to X+z, with z in X⊥, so ‖z‖² ≤ 2. Put

    s = z·U,    t = z·V,
    a = X+sU,   b = X+tV,   a′ = X+psV,   b′ = X+ptU.

**Every leaf forced by f lies in the positive cone of**

    X, f, a, b, a′, b′.                                           (1)

Here take nonnegative combinations and orient all rays
towards X. Indeed if f excludes a leaf then it forces its
partner, which is the projection of f onto the plane of
that pair. This is a or b. All further forced choices
propagate from these initial ones along a path. Each step
again projects to the other plane. Starting with a gives
a′, then X+p²sU, then X+p³sV and so on. Every later choice
is on one of the segments from X to a or a′. The same
holds from b.

To prove the prescribed extension, if G has no forbidden
slot it suffices to show that the six-vector cone cannot
supply perpendiculars to all three slots. If G has one
forbidden slot g, we must show that it cannot supply
perpendiculars to both other slots. We do these separately.

## 3. Three perpendicular contacts are impossible

For unit vectors y₁,y₂,y₃ perpendicular to successive slots
of an orthonormal basis,

    |y₁·y₂| + |y₂·y₃| + |y₃·y₁| ≤ 3/2.                            (2)

In these coordinates each product has only one contributing
term. Apply 2|ab| ≤ a²+b². Each of the six off-diagonal
entries is used once.

Write C(y,w) for the signed inner product after normalising
y,w. The following lower bounds apply to (1).

| Pair, also allowing the interchange a ↔ b and a′ ↔ b′ | Lower bound |
|:---|---:|
| X with any vector, also f,a and a,a′ | 1/√3 |
| f,a′ | 2/5 |
| a,b | 9/20 |
| a′,b′ | 3/4 |
| b,a′ | 21/40 |

The sum of the three bounds for any three vectors in (1)
strictly exceeds 3/2. The smallest candidate sum is

    1/√3 + 2/5 + 21/40 > 3/2.

Repetitions also work, using one for identical vectors.
This extends to unit vectors in the cone. Indeed each is a
nonnegative combination of normalised generators with
coefficient sum at least one by the triangle inequality.
All pair products are positive. Dividing each set of
coefficients by its sum can only decrease the total of
the three products. The result is a weighted average over
triples of generators. Thus (2) is impossible.

### Checking the lower bounds

For X use the norm bound √3 on the six vectors. The other
two cases of the first row follow by projection. For instance
C(a,a′) = ‖a′‖/‖a‖.

Put r = p|s| and d = t−ps. Decomposing z and V along and
perpendicular to U gives

    |d| ≤ √(2−s²) √(1−p²) ≤ √2−r,

the last step by Cauchy. Therefore

    f·a′ = 1+pst ≥ 1+r²−r|d| ≥ 1−√2 r+2r²
        > (2√3/5)(1+r²/2) ≥ (2/5) ‖f‖ ‖a′‖.

For the strict step the quadratic difference has positive
leading coefficient and discriminant 4√3−174/25 < 0.

For the third and fourth rows use

    q = st ≥ p−1,
    s²+t²−2pq = (1−p²) ‖z‖² ≤ 2(1−p²).

The first bound follows from (s−t)² ≤ 4(1−p). By bounding
the product of the norms by their mean square,

    C(a,b) ≥ (1+pq)/(2−p²+pq)
           ≥ (1−p+p²)/(2−p) > 9/20,

    C(a′,b′) ≥ (1+p³q)/(1+p²(1−p²)+p³q)
             ≥ 1−p²(1−p²) ≥ 3/4.

Indeed the first fraction is nondecreasing in q, and
2−11p+20p² > 0. In the second line the denominator is at
least 1+p²(1−p).

Finally b,a′ lie in one plane. The tangent of their angle
is |d|/(1+pst). The denominator is positive and

    1+r² > (r+5/8)(√2−r) ≥ (r+5/8)|d|.

Here the quadratic difference has discriminant
25/64 + 15√2/4 − 6 < 0. Thus 1+pst > 5|d|/8, giving

    C(b,a′) > 5/√89 > 21/40.

This finishes the case of three slots.

## 4. Two contacts opposite a forbidden slot are impossible

Suppose G contains a forbidden unit slot g. Use h,u,v
as in §1 and put c = |h| ≤ 1/3 and w = g−hX. We will show
that the projections of all generators in (1) onto g⊥ have
strictly positive pairwise products. The same then holds for
all nonzero vectors in their cone. This suffices. Vectors
perpendicular to the two other slots of G would have
perpendicular projections in g⊥.

For each generator y the product of its projection with
the projection of X is

    1−h(g·y) ≥ 1−c√3 > 0.

If st ≥ 0 take U,V with s,t nonnegative, by changing both
their signs if needed. Since uv < 0 there is a positive
combination of U,V perpendicular to g. This vector lies in
g⊥ and is perpendicular to X. Every generator has nonnegative
product with it. These two perpendicular directions prove
the claim in this case.

### Opposite signs of s,t

Suppose st < 0. First record a useful strengthening of the
individual forbidden-slot bound.

    u²+v²+2p|uv| = (1−p²)(1−c²),       p|uv| ≥ c²,
    u²+v² ≤ 1−3c²,                    u²,v² ≤ 1−5c².              (3)

For the last bound, v²+p²(1−c²) ≥ 2p|uv| ≥ 2c² since
|u| ≤ √(1−c²). Substitute into the identity, and interchange
u,v for the other bound.

All unnormalised products of two generators in (1) are
at least

    1−p|st| ≥ 1−p(1−p) ≥ 3/4,

by inspection and §3. For y = X+j denote w·j by L(y).
It has absolute value at most √2. Whenever L(y), L(y′)
have opposite signs or one is zero,

    (g·y)(g·y′) = (h+L(y))(h+L(y′))
                ≤ c²+c√2 < 3/4.

Thus subtracting this product leaves a positive result.
The remaining distinct pairs lie within {f,a,b} or
within {a′,b′}. Indeed su,tv have the same sign,
sv,tu have the opposite sign, and

    L(f) = (su+tv−p(sv+tu))/(1−p²).

For f,a we have, using (3),

    |(g·f)(g·a)| ≤ √3(c+|su|)
                 ≤ s² + √3 c + 3u²/4
                 ≤ s² + 19/20 < f·a.

The quadratic √3 c + 3(1−5c²)/4 has maximum 19/20.
The same reasoning applies to f,b.

Finally take either a,b or a′,b′. Put

    S = √(s²+t²),        W = √(u²+v²),        J = 1−p|st|.

In either pair y,y′, Cauchy and AM–GM give

    |(g·y)(g·y′)| ≤ c² + cSW + S²W²/4 = (c+SW/2)².

Indeed the horizontal contributions are su,tv for the
first pair and psv,ptu for the second. We have J ≥ 3/4
and S² ≤ 2J by §3. Consequently

    (c+SW/2)/√J ≤ 2c/√3 + W/√2
                 ≤ √(4/9+1/2) √(3c²+W²) < 1

by (3). Since y·y′ ≥ J, the required strict inequality
follows. This completes the proof.

## 5. Consequences

In any list of T bases that forbids X at one, **at least
three** bases contain none of X,A,B for every two distinct
horizontal rays A,B. If there are no other horizontal
labels, at least three bases must be full. For example
with ten listed bases, eight pair contexts in two planes
are impossible in such an obstruction, regardless of its
number of rays.

In a real KS system this applies to every pair A,B with
X their common perpendicular, whether or not X belongs
to the system. The conclusion concerns the number of
listed bases outside these rays. No minimality or order
assumption is needed.
