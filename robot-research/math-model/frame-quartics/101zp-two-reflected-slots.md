# Two reflected slots at a least height

Use the coplanar leaves d₁,d₂,d₃ of
[101n](101n-a-unique-hexagon.md), with unit normal e,
and the same quartic P. Suppose H is a completely blocked
basis. Use the coordinates of
[101p](101p-swapping-a-leaf.md), so e = Σ aⱼ hⱼ on H,
aⱼ > 0, Aⱼ = aⱼ² and Hⱼ⁺,Hⱼ⁻ are the original and reflected
slots with label j. Write mⱼ for the line of hⱼ−aⱼ e.
Take i with Aᵢ **least**.

**Hand theorem.** There is no level basis avoiding horizontals
in which Hᵢ⁺ and Hᵢ⁻ are perpendicular to **two different
slots**. Thus selecting these two rays preserves at least two
slots of every full triangle of available **nonhorizontal**
rays. It preserves both slots of every available pair by 101p.

Here horizontal means perpendicular to e. The restriction
in the first assertion matters. A horizontal unit w with
(hᵢ−aᵢ e)·w = −aᵢ exists because Aᵢ ≤ 1/3. Then the two
rays e ± w are perpendicular to the corresponding H slots
and their P values sum to zero. Their common perpendicular
is horizontal, giving a level basis.

## 1. The level test

Reorder i,j,k as 1,2,3. Write A,B,C for their squared heights
and put

    a = √(A/(1−A)),     t = a² ≤ 1/2.

Use orthonormal coordinates along d₁, m₁, e in that order.
With suitable signs and nonzero scales write

    H₁⁺ = (0,1,a),     H₁⁻ = (0,1,−a),
    d₂ = (−p,1,0),    d₃ = (−q,−1,0).

Here p = √(AB/C) and q = √(AC/B). For example take unit
d₁ along h₁ × e with an appropriate sign and the other leaves
from h₂ × e and h₃ × e. Then the product P up to a nonzero
constant is

    f(X,Y,Z) = X Z (A X² + λ X Y − Y²),     λ = p−q.

Suppose two different slots in a basis avoiding horizontals
are perpendicular to the indicated H slots. Write them

    u = (x,−a,1),     v = (y,a,1),     xy = t−1.

Both x,y are nonzero and the third slot is
w = u × v = (−2a,y−x,a(x+y)). In particular x² ≠ 1−t,
as equality makes w horizontal.

For a vector s put F(s) = f(s)/‖s‖⁴. Set b = 1−t.
Substituting y = −b/x gives

    F(u)+F(v)+F(w)
      = 4t x (x²−b) D / [(1+t) (t+x²+1)² (b²+(1+t)x²)²],

    D = (1+t)(x²+b)² − 4t²x² − 2a(1+t)λx(x²+b).

The sum must vanish on a level basis. Thus D = 0. Put
s = (x²+b)/|x| ≥ 2√b. Dividing by |x|(x²+b) gives

    2a(1+t) |λ| ≥ (1+t)s − 4t²/s
                 ≥ 2(1−2t²)/√b.

On the other hand B,C ≥ A and B+C = 1−A. The largest
value of (B−C)²/(BC) is at B = A or C = A. Hence

    λ² = A (B−C)²/(BC) ≤ (1−2t)²/[(1+t)b].

Combining these inequalities gives

    1−2t² ≤ √(t(1+t)) (1−2t).

This is impossible since 1−2t² > 1−2t ≥ 0 and
t(1+t) ≤ 3/4.

## 2. A forced contact with the horizontal

Suppose now that both completely blocked bases occur in
a real uncolourable family with all geometric constraints
and all bases level. If **at most four** residual bases
other than those two remain, all avoid horizontals, and
every dᵢ basis contains either mᵢ or one of Hᵢ⁺,Hᵢ⁻, then

* mᵢ is present,
* in some full triangle of available rays, one slot is
  perpendicular to mᵢ and **a different slot** is
  perpendicular to one of Hᵢ⁺,Hᵢ⁻.

Indeed take dⱼ,dₖ, both Hᵢ slots and mᵢ if present.
The selections are independent by 101p and hit both blocked
bases and all leaf bases. Each remaining pair keeps both
options, again by 101p. Every remaining full triangle has
at least two options by §1 unless the asserted double contact
occurs. But at most four triples with two options each admit
an independent transversal by
[027e §1](../zero-arcs/027e-propagating-margins.md#1-four-contexts-with-two-available-rays-apiece-suffice).
Adding it to the selections would give a colouring.
