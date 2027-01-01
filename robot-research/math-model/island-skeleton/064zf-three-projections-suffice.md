# Three projections suffice in every sign case

**Hand theorem.** In [064zd](064zd-three-stars-by-inner-products.md)
it suffices to check (1) on nonempty words **without repeating
an index**, for either sign of the product of the three centre
overlaps. The length bound three is sharp even with just one
prescribed ray.

Thus after the sign tests on common normals and prescriptions
there are just three kinds of products, written here using
the projections P,Q,R to the three different planes in all
orders. For each pair X,Y of oriented prescriptions, including
equal rays, check

    X·P Y > 0,    (P X)·(Q Y) > 0,    (P X)·R(Q Y) > 0.

As before this is an exact test of the strict sector criterion.
It gives a sufficient condition for a colouring.

## 1. Signs on a shortest failure

Only the negative product case needs proof. Orient the three
unit centres with **all** pair products negative as in 064zd
§3. The cone K there is spanned by the three dual vectors.
Its dual K* is spanned by the centres. A vector belongs to K
precisely when its products with the three centres are all
nonnegative.

Suppose the reduced tests pass and choose a shortest word,
over all X,Y, with

    Y·Pₘ ⋯ P₁ X ≤ 0.

Here Cᵢ is the centre used at step i and Pᵢ projects onto Cᵢ⊥.
An arrival from either end has strictly positive product with
every nonzero vector of K by 064zd §3 and self-adjointness.
In particular each arrival is a **strictly positive combination
of the three centres**.

There are no consecutive equal indices by idempotence.
There is no immediate return to a plane either. Indeed,
for unit common normal H and p the absolute overlap,

    P Q P = p² P + (1−p²) H Hᵀ.

The second term gives a strictly positive product between
any two arrivals, and the first would give a shorter failure.
Thus the word proceeds cyclically and m ≥ 4.

Set

    u₀ = X,  uᵢ = Pᵢ uᵢ₋₁,   aᵢ = Cᵢ·uᵢ₋₁,
    vₘ = Y,  vᵢ₋₁ = Pᵢ vᵢ,   bᵢ = Cᵢ·vᵢ.

Deleting letter i raises the product by aᵢ bᵢ. Hence
**aᵢ,bᵢ have the same strict sign**.

At every uᵢ the two products with the centres other than
Cᵢ have opposite strict signs. Otherwise uᵢ is in K or −K,
both impossible. The first would give uᵢ·vᵢ > 0 and the
second contradicts positivity against K. The same applies
in reverse. For 2 ≤ i < m these two products are

    −(Cᵢ₋₁·Cᵢ) aᵢ,     aᵢ₊₁.

They therefore give opposite signs to aᵢ and aᵢ₊₁.
Using the reverse word for the first two positions, we see
that **the signs alternate along the entire word**.

## 2. Four letters are impossible

Suppose the word is A,B,C,A with corresponding projections
P,Q,R,P. It cannot fail with X = Y. Indeed the first and
last signs would have to be opposite, although a₁ = A·X
and b₄ = A·Y.

On A⊥ put T = P R Q restricted to that plane. Its determinant
is (A·B)(B·C)(C·A) < 0. Put x = P X, y = P Y.
The two-by-two matrix with entries u·T v for u,v in the
list x,y has nonpositive determinant, by change of basis or
linear dependence. Its diagonal entries are positive by the
preceding paragraph. Since y·T x ≤ 0, **both** off-diagonal
entries must be negative.

Thus the same word fails with X,Y interchanged. In the
original word a₂ = B·x and b₄ = A·Y have the same sign.
Also b₃ = C·y has the opposite sign, so B·y has the same
sign as A·Y by the two products rule at y. This contradicts
alternation at the first two letters of the interchanged word.

## 3. Five consecutive letters can be shortened

Suppose m ≥ 5. Take the first five letters A,B,C,A,B.
Absorb all remaining projections into the backwards arrival
Y′ = v₅. Write P,Q,R for projection normal to A,B,C and put

    p = −A·B,     q = −A·C,     r = −B·C,     k² = 1−p²,
    W = (B+pA)/k,      W′ = (A+pB)/k,         W·W′ = p.

Take unit common normal H of A,B with z = C·H > 0, and set

    L = −C·W = (r+pq)/k,       M = −C·W′ = (q+pr)/k,
    c = 1−z²,                  D = p−LM.

We have

    L > pM,    M > pL,    LM ≤ c,    D = p z² − qr < p z².       (2)

The first two follow by subtraction. For the last two,
L,M are products with unit vectors in H⊥ up to sign, and
LM = pc + qr by c = q² + L².

Scale P X and Q Y′ positively to

    x = H + s W,       y = H + t W′.

The scalings exist since H belongs to K. The signs of s,t
are those of a₂,b₄, so they agree. Moreover

    s > −L/z,         t > −M/z.                                  (3)

Indeed X is a strictly positive combination of A,B,C.
After projection to A⊥ only B,C contribute, with projections
k W and z H − L W. Similarly Y′ is a strictly positive
combination of the centres.

Replacing the first five letters by A,C,B would give,
in the same positive scales,

    F₃ = y·R x = c + z(sL+tM) + stD > 0.

But the original five letters give

    F₅ = (P y)·R(Q x) = c + pz(sM+tL) + p² stD ≤ 0.

If s,t > 0, subtraction gives

    F₅ − p² F₃ = (1−p²)c + pz[s(M−pL)+t(L−pM)] > 0.

Otherwise write s = −aL/z, t = −bM/z with 0 < a,b < 1
by (3). Then

    F₅ − F₃
       = aL(L−pM) + bM(M−pL) − ab(1−p²)LM D/z²
       ≥ ab(1−p²)(c − LM D/z²) > 0.

Here L² + M² − 2pLM = (1−p²)c by expanding, and the final
inequality is (2). Both signs contradict F₅ ≤ 0. This
eliminates every longer failure and proves the theorem
by 064zd.

## 4. Two projections can miss a failure

Take the three centres and one prescription

    A = (−2,1,−2),   B = (0,−1,1),   C = (1,1,0),   X = (2,1,2).

Their dual basis is

    (−1,1,1),    (−2,2,3),    (−1,2,2).

All its products are positive and X has positive product with
all three. Since the centre products are negative this passes
both sign checks in 064zd. The three projections of X, in
positive scales, are

    9P X = (4,16,4),    2Q X = (4,3,3),    2R X = (1,−1,4).

Their mutual products are positive. Thus every check with
one or two projections passes. Yet

    (2R X)·(9P)(2Q X) = (1,−1,4)·(14,38,5) = −4.

This is a failure of length three.
