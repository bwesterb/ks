# A rectangle of prescriptions for three centres

This is a hand lemma for [064zn](064zn-a-return-to-the-second-interior.md).
Use real three-space with orthonormal coordinates. Consider
the three centres

    B = (0,0,1),     E = (0,−e,1),     D = (1,d,−c),

where

    0 < c ≤ 1/2,       e > 0,       H = 1+e²,       d ≥ H/(ce).

Write λ = 7/3. All independent prescriptions in the rectangle

    X = (1,y,−f),      0 ≤ y ≤ ℓ,      0 ≤ f ≤ λ c,     ℓ c e ≤ 1/5

can be kept while filling arbitrarily many bases at B,E,D
with those centres zero. As usual the prescriptions must
already meet any listed bases away from these stars.

## Proof

Use [064zd](064zd-three-stars-by-inner-products.md) and
[064zf](064zf-three-projections-suffice.md). Put

    V = 1+c²+d²,    F = 1+λ c² ≤ 19/12,
    d ≥ 4,      ℓ/d ≤ 1/(5H),      ce/d < 1/4.

The planes at B and E have common normal (1,0,0). Their
respective common normals with D are

    (1,−1/d,0),       (1,−1/(d−ce),−e/(d−ce)).

The three normals have positive mutual products. Each has
positive product with X by ℓ < d−ce, as do the projections
of the last two into the opposite E or B plane. The
projection of the first into D⊥ has product 1−q_X with X,
where

    q_X = (1+d y+c f)/V ≤ (F+dℓ)/V < 1.

This proves both initial sign checks of 064zd. Write P,Q,R
for projections at B,E,D respectively. For X as above,

    P X = (1,y,0),       Q X = (1,s,es),      s = (y−ef)/H,
    R X = (1−q_X, y−d q_X, −f+c q_X).

We need the pair products of projected prescriptions, also
with the remaining projection inserted for two different
planes. Use Y for another prescription, possibly equal to X.
Products using only P,Q are positive by ℓλce/H < 1.
For the product of R X and R Y use the lower bound

    1 + y_X y_Y − (F+d y_X)(F+d y_Y)/V
        ≥ 1 − F²/d² − 2Fℓ/d > 0.

A mixed product with R Y as one endpoint is of the form

    1−q_Y + s′ [y_Y − (d−r c) q_Y − r f_Y].

Here r = 0 or e. For r = 0, s′ is y_X or s_X. For r = e,
it is s_X or y_X/H. This includes P X against Q R Y and
Q X against P R Y. The bracket is at most ℓ and at least
−dF/V−r λ c, since d² ≤ V. Thus the loss from 1 is at most

    F/V + (1+F) dℓ/V + λ ℓ c e/H
        ≤ [F e²/4 + (1+F+λ)/5]/H < 1.

We used 1/V ≤ c² e²/H² and 1+F+λ < 5.

Finally

    (P X)·R(Q Y) = 1 + y_X s_Y − (1+d y_X)(1+(d−ce)s_Y)/V.

For s_Y ≥ 0 this is at least 1−(1+2dℓ)/V. For s_Y < 0
it is at least 1−λℓce/H−(1+dℓ)/V. Both bounds are strictly
positive by the estimates at the start. This proves all
the required products.
