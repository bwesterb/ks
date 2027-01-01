# Six bases at every pole

**Theorem, by hand.** In any uncolourable family of real orthogonal
triples in dimension three, at **every** unit pole p there are six
distinct required bases with

    Σ (1−Kₚ(B)) > 58/25,      Kₚ(B) = Σ_{v in B} (p·v)⁴.            (1)

Use unit representatives and forbid every perpendicular pair.
In particular the sum of Kₚ over all T bases is less than T−2.32.
The conclusion even holds if the only obstruction is that one
cannot prescribe p as selected. The pole need not be a listed ray.
In that case prescribing it just forbids all rays perpendicular to p.

The six can be specified in advance. Sort bases by **increasing
largest squared height**, treating all maxima at most 1/2 as tied.
Use the first six, with arbitrary tie breaks. This localizes and
strengthens [103c](103c-five-thirds-in-the-fourth-moment.md) for
one miss and unit weights. That note still gives a weighted bound
for many misses.

## 1. Leave a few bases undecided

Write h(v) = (p·v)². Heights in a basis sum to one. Define

    dᵢ = min(1/2, 1−max_{v in Bᵢ} h(v)),
    1/2 ≥ d₁ ≥ d₂ ≥ …,       a = d₂, b = d₃, c = d₄.

An uncolourable system has at least six bases. With five or fewer,
choose one slot of the first basis and mark all perpendicular rays
unavailable. The remaining unhit bases each have at least two
available slots, so the [four-context lemma](../zero-arcs/027e-propagating-margins.md#1-four-contexts-with-two-available-rays-apiece-suffice)
finishes the colouring. In the more general prescribed-p statement
we can pad with zero-cost bases through p if necessary. The stronger
[nine-base bound](../zero-arcs/027c-nine-required.md) also guarantees
enough bases in that setting, but is unnecessary here.

For k from zero to four with dₖ₊₁ < 1/2 select p and the unique
winner of height greater than 1/2 in every basis after k. These
choices are independent. In an unhit basis each chosen ray can
block at most one slot, since a ray perpendicular to two slots
would be its third. A slot blocked by a winner from Bⱼ has
height at most dⱼ, by Bessel's inequality. Slots blocked by p
have height zero. In particular different blocked slots of positive
height in the same basis need distinct witnessing bases.

At k = 0 we get d₁ = 1/2. For k = 3,4, some unhit basis has at
most one available slot by the four-context lemma. Two of its
heights sum to at most dₖ₊₁+dₖ₊₂. Any two sum to at least dₖ.
If dₖ₊₁ = 1/2 the numerical inequality holds automatically. Thus

    b ≤ c+d₅ ≤ 2c,       c ≤ d₅+d₆.                               (2)

Also **some one of the first three bases has two heights at most c**.
For c = 1/2 this holds in every basis.

## 2. Costs and a fully blocked basis

Use the concave polynomials

    f(d) = 2d(1−d),
    q(m,r) = 1−(1−m)²−r²−(m−r)² = f(m)+2r(m−r).

Each cost Qᵢ = 1−Kₚ(Bᵢ) is at least f(dᵢ). If the largest height
is at most 1−m and the second largest at most r, with

    1−m ≥ r ≥ m−r ≥ 0,

then the cost is at least q(m,r). Indeed (1−m,r,m−r) majorizes
the ordered triple of heights. Equality requires that very triple.
By (2) we have

    Q₄+Q₅+Q₆ ≥ 2f(c),

since f(d) ≥ 2(1−c)d for d ≤ c.

First suppose b < 1/2 and the selection at k = 2 fully blocks
an unhit basis. Its largest height is at most b and the next
two at most c, so b+2c ≥ 1. This basis costs at least q(1−b,c).
The other two of the first three bases each cost at least f(b).
The very same bounds hold if b = 1/2, by the last assertion of
§1 applied to the first three bases, all with maximum at most b.
Thus the total cost is at least

    q(1−b,c) + 2f(b) + 2f(c).

On the triangle c ≤ b ≤ 1/2, b+2c ≥ 1 the values at (1/3,1/3),
(1/2,1/4), (1/2,1/2) are 22/9, 19/8, 5/2. Concavity proves (1).

## 3. Two forced choices and a shared blocker

We now have b < 1/2 and no complete blockage at k = 2. Both B₁
and B₂ must be unhit, each with a single available ray, say X,Y,
and X ⊥ Y. Indeed, shared available rays solve both bases at once.
If a shared ray is blocked then the other slots of one basis are
compatible with the other slots of the second, by uniqueness of the
common perpendicular. Between disjoint bases there is at most one
perpendicular pair. Two contacts at one endpoint force a shared ray.
Two with different endpoints give a four-cycle, also impossible.

If a < 1/2, Y is the winner of B₂, so h(X) ≤ a and the two
blocked slots of B₁ have heights at most b ≤ a. For a = 1/2
the maximum in B₁ is already at most a. Thus

* the maxima in B₁,B₂ are at most a,1−a respectively,
* their second largest heights are at most b,
* a+b+c ≥ 1, by summing heights in B₁.

We claim a further restriction on the third and fourth bases,

    b + 2c ≥ 3/4.                                                  (3)

In B₁ let S be the higher of its two blocked slots. Define U
similarly in B₂. Put s = h(S), u = h(U), D = s+u, and w = h(E)
where E is the unit normal to X,Y. The other blocked slot in
each basis has height at most c. Consequently

    D ≥ 1+w−2c.

If either s or u is at most c, then b+3c ≥ 1, giving (3)
as b ≥ c. Otherwise the winner of B₃ **must block both S and U**.
Write L = |S·U| = |S·E||U·E|, using S ⊥ X and U ⊥ Y.
Project p onto the plane perpendicular to that winner.
Its squared length there is b. The largest eigenvalue of
SSᵀ+UUᵀ is 1+L, so

    D ≤ b(1+L).

On the other hand, expanding along X,Y,E and using Cauchy gives

    √s+√u ≤ √((1−w)(2−h_E(S)−h_E(U))) + 2√w
          ≤ √(2(1−L)) + 2√w,

where h_E uses E in place of p. Multiply by √b and use s,u ≤ b.

    D ≤ √(4b−2D) + 2√(bw)
      ≤ 4b−2D + 1/4 + b/3 + 3w.

Combining with the lower bound on D gives 52b+72c ≥ 33.
Since b ≤ 2c, the left side is at most 44(b+2c), proving (3).

## 4. The three-basis test

By §1 some one of B₁,B₂,B₃ has two heights at most c.

**Case I.** If this happens for B₁ or B₂, call that basis A
and put m = 1−a or m = a respectively. Its maximum is at most
1−m, so m ≤ 2c. The other basis of the first two has maximum
at most m. By §2 the total over the first six is at least

    q(1−m,b) + q(m,c) + f(b) + 2f(c).

**Case II.** If B₃ has two heights at most c, use m = a.
Then the total over the first six is at least

    q(1−m,b) + q(m,b) + q(b,c) + 2f(c).

Here are both small concavity checks. Common inequalities are

    c ≤ b ≤ 2c,       b ≤ m,       1 ≤ m+b+c.

Case I adds m+b ≤ 1 and m ≤ 2c. Case II adds m ≤ 1/2
and b+2c ≥ 3/4. These inequalities imply all the order
conditions for the q terms. For instance 1−m ≤ b+c ≤ 2b.
The vertices, obtained by imposing three boundary equalities
at a time, and the values of the respective lower bounds are

| (m,b,c) | I | II |
|---|---:|---:|
| (1/3,1/3,1/3) | 22/9 | 22/9 |
| (2/5,2/5,1/5) | 58/25 | 58/25 |
| (1/2,1/4,1/4) | 19/8 | 19/8 |
| (1/2,1/2,1/4) | 19/8 | 19/8 |
| (1/2,1/2,1/2) | 5/2 | 5/2 |
| (2/3,1/3,1/3) | 22/9 | |
| (7/16,3/8,3/16) | | 297/128 |
| (1/2,3/8,3/16) | | 299/128 |

Every lower bound is concave, being a sum of constants minus
squares of affine functions. Thus the sole possible equality in
either case is the second row.

## 5. Equality is impossible

At that row a = b = 2/5, c = 1/5. Equality in the tail bound
of §2 forces d₅ = 1/5 and d₆ = 0. Equality in the q and f
terms gives the following triples of heights, in fifths.

| Basis | Heights multiplied by five |
|---|---|
| B₁ | 2,2,1 |
| B₂,B₃ in some order | 3,1,1 and 3,2,0 |
| B₄,B₅ | 4,1,0 |
| all later bases | 5,0,0 |

At k = 1 every slot of B₁ must be blocked. Its two higher
slots require the two winners of height 3/5. Both contacts
saturate Bessel's inequality. In particular these winners
are the projections of p away from the respective higher slots.
Neither is perpendicular to the low slot R of B₁. So R requires
one of the two winners of height 4/5.

Now consider the basis with heights (3,1,1)/5. At k = 3
neither B₁ nor the basis with heights (3,2,0)/5 can have
two blocked slots, since only heights at most 1/5 can be
blocked. Hence the basis with heights (3,1,1)/5 has both
its low slots blocked, requiring **both** winners of height 4/5.
One of those winners already blocks R. At a saturated contact
the lower ray is uniquely determined by the winner, again by
projection. Thus R is one of these low slots and is perpendicular
to that basis's winner of height 3/5, a contradiction.

This proves (1). The local tests in (2) and (3) and the height
bounds in §3 can also be used before summing costs. In §2's
fully blocked case (3) already follows from b+2c ≥ 1.
