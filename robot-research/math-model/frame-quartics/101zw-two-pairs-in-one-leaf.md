# Two pairs on the same leaf basis need at most a square root

Use the real level pairs and the list of twelve blocked slots
and mates from [101zv](101zv-one-contact-per-endpoint.md).
Let the two blockers X,X′ be **mates in the same leaf basis**,

    X = m₂ + t e,        X′ = m₂ + t′ e,       X·X′ = 0.

Write A,B,C for the squared heights at labels 1,2,3 in a
completely blocked basis, b = √B and K = ℚ(A,B,C). Assume
there is a level pair on each blocker. A contact means a pair
endpoint perpendicular to a ray of the list of twelve, other
than its own blocker. We can include all twelve in the test
even if some are absent from the family.

**Hand theorem.** Suppose each pair has at least one contact.
Then the field of squared cosines of the two local configurations
together has degree **at most two over K**. It equals K unless
one of the following holds, up to exchanging labels 1,3.

* Both pairs touch H₁⁺,H₁⁻. Then t′ = −t, t² = 1−B and
  A = 2(1−B)/(3−2B).
* Both pairs touch the **same mate W₁ˢ**, and each has just
  this one contact. Then C > A+8B.

Each exception really can give degree two. In particular a
cubic extension in [101zr](101zr-cubic-for-a-mate-contact.md)
forces the pair at the other blocker, if present, to avoid
every other ray on the list.

## 1. Opposite blockers

Put D = 1−B, y = t/b and y′ = t′/b. Then

    yy′ = −D/B,          1/(D+t²) + 1/(D+t′²) = 1/D.             (1)

The combined field is K(y) = K(y′). Indeed 101zv §3 gives
this for the local field of either contact. In the same
orthogonal coordinates aᵢhᵢ over K, both blockers and all
four endpoints are defined over K(y), giving also every
squared cosine across the two configurations.

An H₁ contact forces D+t² = A/(1−A). In particular y²,
hence also y′², then belongs to K. If the other pair has
a W contact we have K(y′) = K(y′²) by 101zr, so K suffices.
If the other pair has an H₃ contact, (1) would require

    D²/(AC) = 1+2D,

impossible since the left side is at least four. Thus with
two H contacts both labels agree, forcing the first case
of the theorem by (1).

## 2. Two W contacts at different labels

Take contacts W₁ˢ and W₃ʳ and write x = sy, x′ = ry′.
By (1) we have xx′ = ±D/B. In the notation of 101zv §2,

    G(A,x) = G(C,x′) = 0.

Set L = 1−A. The coefficients aᵢ of G(A,z) in increasing
powers of z are

    a₀ = AC−DL²,             a₁ = L(1−2A)−B(1−AL),
    a₂ = −BL(2−A),           a₃ = −ABL.

Write cᵢ for the corresponding coefficients with A and C
exchanged.

If x has degree three over K then G(A,z) is proportional
to z³ G(C,±D/(Bz)) with the indicated sign. Comparing the
linear and cubic terms gives

    a₁ c₀ − D² a₃ c₂/B² = 0.

The same applies after exchanging A,C. But direct expansion
using A+C = D gives

    a₁ c₀ + c₁ a₀ − D² (a₃ c₂+c₃ a₂)/B²
         = −2AC [3BD + (3−2B)AC] < 0.

This rules out degree three. Degree two would give another
real root of each cubic, requiring both C > A+8B and
A > C+8B by 101zr. Thus K suffices in this case.

## 3. Two W contacts at the same label

Now take W₁ˢ and W₁ʳ, and x,x′ as before. Both are roots
of G(A,z). If x = x′, its square belongs to K by (1),
so x itself belongs to K by 101zr.

Otherwise the third root, counted with multiplicity,
belongs to K by the root product formula since xx′ = ±D/B.
The extension is at most quadratic. If quadratic, the two
distinct roots x,x′ already force C > A+8B and A < 1/2 by
101zr. Their signs cannot agree. Indeed the only possible
two roots of the same sign are both positive. In that case
xx′ = D/B, so the third root is

    (AC−DL²)/(ALD) > −L/A.

This exceeds even the sum of all three roots, −(2−A)/A.
We conclude that xx′ < 0, so s = r. A further contact on
either pair would force K by 101zv, since both contacts on
that pair would have to be W slots.

## 4. Sharp examples

For two H contacts take B = 1/3, A = 4/7 and C = 2/21.
The choices y = √2, y′ = −√2 meet (1) and the H₁ condition,
giving a quadratic extension.

For the repeated W contact let A = 1/4 and take a real root
B in (0,1/20) of

    F(B) = 160B³−360B²+210B−9.

There is one by the endpoint signs. Put C = 3/4−B and

    R = (6−5B)/(3D),            Q(z) = z²+(7+R)z−D/B.

By expansion

    G(1/4,z) + 3B(z−R)Q(z)/16 = −z F(B)/(48 D²).

Take y,y′ to be the two real roots of Q. They are nonzero,
satisfy (1) and avoid ±1 since neither is a root of G(1/4,z).
Both pairs thus touch W₁⁺.

To see that Q is irreducible over K = ℚ(B), its discriminant
at F(B) = 0 simplifies to

    (48B²−73B+24)/(3BD²).

The cubic F is irreducible over ℚ since it has no root modulo
11. Its residues on 0 through 10 are 2,1,9,7,9,7,4,3,7,8,9.
There is another real root in (1,363/349), since F takes the
values 1 and −351/42508549 at the endpoints. Throughout this
interval 48B²−73B+24 is increasing and its value at the
right endpoint is −15/121801. The displayed discriminant
therefore has a negative conjugate and cannot be a square
in K. This proves sharpness also for the second case.

These examples use individual level bases and impose no
uncolourability assumption.
