# At most one other blocked slot or mate per endpoint

Use the real level pairs on three coplanar leaves in
[101zr](101zr-cubic-for-a-mate-contact.md). Fix one
completely blocked basis h₁,h₂,h₃ and write e = Σ aᵢhᵢ
with all aᵢ positive. Put Aᵢ = aᵢ² and

    mᵢ = hᵢ−aᵢe,
    Hᵢˢ = mᵢ + s aᵢe,       Wᵢˢ = mᵢ − s (1−Aᵢ)/aᵢ e,       s = ±1.

Consider the **twelve rays** Hᵢˢ,Wᵢˢ, identifying any
coincidences. It is harmless to include rays from this list
absent from a given family. Let X = m₂ + t e be a blocker
of label 2, and u,v the endpoints of its level pair. They
are nonhorizontal and perpendicular to no leaf. Count
contacts of u,v with the twelve rays, excluding X itself.
Write A,B,C for A₁,A₂,A₃ and a,b,c for their square roots.
The pair exists precisely for t² ≠ B by 101zr.

**Hand theorem.** Each endpoint has **at most one contact**.
If both endpoints have a contact, the possibilities are
exactly the following, up to exchanging labels 1,3.

| Contact rays | Necessary and sufficient conditions |
|:---|:---|
| H₁⁺, H₁⁻ | 1−B+t² = A/(1−A) |
| W₁⁺, W₁⁻ | t = 0 and AC = (1−A)²(A+C) |
| W₁ˢ, W₃ˢ | A = C and s t/b = −(3+B)/(1−B) |

Thus the two contacts always have the same kind. A contact
with an H slot automatically gives two contacts. A lone
contact must be with a mate W. These statements concern
the entire list of twelve, so for a partial family one
must allow either contact in the table to be absent.

**Field consequence.** Put K = ℚ(A,B,C). When both endpoints
have a contact the squared cosines of the entire local
configuration generate at most a **quadratic extension**
of K. With two mates they generate K itself. All three rows
occur, and the quadratic bound for two H slots is sharp.

## 1. Excluding mixed contacts

At label 2 every slot considered lies in the same leaf
plane as X. A distinct one perpendicular to u or v would
make that endpoint the leaf. At another label two distinct
slots of that label cannot both touch a single endpoint
for the same reason. Neither H nor W can touch when its
label has squared height 1/2 by
[101r §2](101r-reflected-endpoints.md#2-exactly-when-a-blocked-basis-touches-a-pair)
and 101zr. These are the only possible coincidences
between the H and W slots.

By 101r, contact with either H₁ slot is equivalent to the
first equation of the table and yields one contact at each
endpoint. If a slot H₃ also touches then A = C, giving

    1−B+t² = (1−B)/(1+B) < 1−B,

an impossibility.

Suppose the same endpoint touches H₁ˢ and W₃ʳ. Then X lies
in their span. Its expression is determined by horizontal
projection, since a m₁ + b m₂ + c m₃ = 0. Thus

    X = −(a/b)H₁ˢ − (c/b)W₃ʳ,        bt = −sA + r(1−C).

Equal signs would give t² = B. With opposite signs one gets

    (1−A)(t²−B) = 4A(A+B)(1−A)/B > 4A² > 2A−1,

contradicting the first equation of the table. This proves
all assertions involving H slots.

## 2. Two mates

By [101zr](101zr-cubic-for-a-mate-contact.md), at t ≠ 0
at most one sign of W₁ can touch. At t = 0 the condition
for either sign is exactly the second equation of the
table by [101zq](101zq-two-mate-contacts-fix-the-heights.md).
When it holds the two contacts use different endpoints.

Suppose W₁ˢ and W₃ʳ both touch. Then t² > B and both A,C
are below 1/2. Indeed t² < B would require both to exceed
1/2 by 101zr. Thus |A−C| < B. The positive branch in 101zr
requires a difference greater than 8B, so s t/b and r t/b
are both less than −1. Write x for their common value.

By the cubic test of 101zr we need G(A,x) = G(C,x) = 0, with

    G(A,x) = (1−A)(1−2A)(x−1)
             − B(x+1)[1 + 2(1−A)(x−1) + A(1−A)(x−1)²].

Two direct factorisations now suffice. Using A+B+C = 1,

    G(A,x)−G(C,x) = −(A−C)(x−1)(Bx−B−1)(Bx+B−1).

Since x < −1 this forces A = C. Substitution gives

    4G(A,x) = B(Bx−B−x−3)[(1+B)x²+1−B].

This proves the last equation of the table, and conversely
it gives both contacts. They use distinct endpoints. In fact
if an endpoint were perpendicular to both W₁ˢ and W₃ˢ,
the span calculation of §1 would give x = (1+B)/B > 0.

## 3. Reading off the field

Take the local configuration consisting of the twelve rays,
the leaves, their horizontals mᵢ, e and the basis on X,u,v.
The squared cosines include A,B,C. Put y = t/b. Then

    cos²(e,X) = By²/(1−B+By²),
    cos²(H₂⁺,X) = (1−B+By)²/(1−B+By²).

The first recovers y² over K, and the second recovers y.
Conversely use the orthogonal coordinate vectors a h₁, b h₂,
c h₃ with diagonal Gram matrix over K. The ray X is defined
over K(y), since bX = b h₂ + B(y−1)e. As in 101zr §3 a
contact gives the remaining pair by common perpendiculars
over this field. Thus the local field is **exactly K(y)**.

In the last two rows y belongs to K. In the first row y²
belongs to K. For A = 3/5 and B = C = 1/5 we have y² = 7/2,
giving a quadratic extension. The second row occurs with
A = 3/4, B = 2/11 and C = 3/44. The third occurs at every
0 < B < 1, with A = C = (1−B)/2 and the indicated t.
When the blocker itself is W₂ˢ, the last relation reduces
to (1−B)² = B(3+B), giving B = 1/5 and A = C = 2/5 as in
101zq.
