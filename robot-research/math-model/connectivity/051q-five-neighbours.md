# Five neighbours when the repeated rays occur together

**Hand theorem.** Consider at most **31 real rays** in dimension
three with all perpendicularities and all geometric bases.
Suppose v cannot be assigned zero. Suppose deleting v and its
neighbours leaves five bases on thirteen distinct rays. If the
two repeated rays occur together in one of those bases, then
**v has at least six neighbours**.

This strengthens [051p](051p-two-repeated-rays.md) when the
repetitions are together. One additional horizontal can remove
two of the three exact angle equations of 051p. We overcome this
loss by using the ray count to bound the number of projections
in a conflicting pair of paths. There is no computation.

## 1. Removing the extra horizontal

By 051p suppose there are exactly five neighbours, called horizontal.
Use the notation of 051p §§1–3. The four primary horizontals give
the two projection groups X and Y, each with five occurrences in
the untouched bases. Write h for the remaining horizontal. It is
unpaired. By 051p §7 and [051l](051l-quadrant-switches.md),
exactly one untouched occurrence z is perpendicular to h, and
at least one basis through h misses z. This uses the following
distinct rays.

* v, the five horizontals and the thirteen untouched rays.
* Two more active rays in the basis through h missing z. Neither
  can be an untouched ray.

That accounts for 21 rays. We always select h, so z will be
unavailable. The two other active rays just counted have no
primary horizontal neighbour. They cannot be used in a binary
pair on a primary line.

The proof of 051p §1 still applies. The group at h contributes
just one occurrence, so it occupies one place in the order,
like the four remaining singleton groups. Ignore any active
rays outside bases. The case here is p = 1, so the bases are

    (X₀, I₀, Y₂)        and        (Xᵢ, Yᵢ₊₁, Oᵢ)  for i = 0,1,2,3.

In the outer gap the residues are ordered O₁,O₂,O₃,O₀. They
are distinct by [051n §4](051n-winding-number.md), since all
seven groups move. Consecutive outer rays must be perpendicular
whenever neither is z. Indeed they are then singleton groups
and the contact must use those rays. A contact at z could use
a different neighbour of h.

Put

    H = S/C,     W = S²,     L = C²,      K−1/K = 1/H,    K > 1,
    A₀ = A,      A₁ = H A,   A₂ = B A,    A₃ = G A,        a = A².

As in 051p, S = sin δ and C = cos δ, and A₁ follows from the
two bases at Y₂. Formula (2) there gives

    tan ηᵢ = H (1+1/Aᵢ²)

where the angle of Oᵢ is (i+2)90°+ηᵢ. Thus

    H > B > G > 1.                                                 (1)

Among H/B, B/G, G, every ratio corresponding to a step missing
z is exactly K by 051p (3). There is at least one such step.
Hence H > K and H > √2, so W > 2/3.

We can reflect the order and interchange the two primary groups.
Explicitly take the new Xᵢ to be the old Y₂₋ᵢ and the new Yⱼ
the old X₂₋ⱼ, with opposite sense of rotation. The new Oᵢ is
the old O₁₋ᵢ. Thus we need only consider

* z = I₀ or O₀. Here H ≥ K² since at least two ratios are K.
* z = O₂. Here G = K.

## 2. A choice using both signs

Give v zero and select the primary horizontals activating the
lines of u = E = (1,0) and w = R³F = (S,−C), as in 051p §3.
Their dot product is S. Use the four roots

    X₀, Y₃, O₁, O₃.                                               (2)

They meet the five bases without using z. The first two have
positive slope lengths 1/A on u and B A/S on w. With

    Jᵢ = H(Aᵢ + 1/Aᵢ),

the last two slopes are (J₁,−A₁) and (−J₃,A₃). The former has
positive components on both lines and the latter negative on
both. Thus any conflict after the projections of 051p §3 has
O₃ as the root of the negative path.

### A shortest conflict uses at most five projections

Take two paths to a conflict with fewest total projection
steps m. Each step uses an actual option in a binary pair on
an active line. Drop projections fixing the current vector.
Lengths then strictly decrease along either path. If the
conflicting endpoints lie on the same active line, any last
step to that line could be removed without changing the dot
product. Thus whenever a projection is used, that situation
cannot occur.

All m binary pairs are distinct. Within either path this
follows by the fixed sign and strict decrease. Across the two
paths a common pair would give an earlier conflict, since the
signs are opposite and the two final endpoints cannot both lie
on that line.

No used pair can contain X₀ or Y₃. Reaching the selected root
itself would shorten the path. Projecting to its opposite
would mean that the preceding slope already conflicts with
that root.

The only other untouched rays on the active lines are X₂ and
Y₁. Each is negative there and conflicts directly with a root
of (2), respectively Y₃ and X₀. If either is reached, it gives
a conflict with a root, so it must be reached last with the
positive path empty. No second such pair can be used in that
case. If neither is reached, a visit to a pair containing one
of them must reach its positive opposite. That must be the
first step of the positive path, since it is the direct
projection of the root blocking the negative member. Thus in
all cases **at most one** used pair can include an untouched ray.

Binary pairs on active lines are disjoint, since one slope fixes
the opposite member. Hence they need at least 2m−1 rays beyond
the 21 in §1. With at most ten rays available this gives m ≤ 5.

## 3. Necessary products for a conflict

A conflict of O₁ against O₃ cannot occur. For the unprojected
slopes their negative dot product is J₁J₃+A₁A₃ ≥ 4H². Through
m ≥ 1 projections, move all projections onto one slope, erasing
consecutive duplicates. Each extreme component has magnitude at
least 2H S, since Jᵢ ≥ 2H. There are at most four factors of S
between the extreme projections. Thus the product magnitude
is at least 4H² W³ > 1, again too large.

For the other two comparisons apply 051p (6) to O₃. Its component
magnitudes on u,w are J₃ and S J₃+C A₃. The negative dot product
after projection is one of the following entries times Wᵐ′,
where 0 ≤ m′ ≤ 2 since m ≤ 5.

| Positive root | Even number of changes | Odd number |
|:---|---:|---:|
| X₀ | HG+H/(Ga) | HG+WH/(Ga) |
| Y₃ | HB/G+HBGa/W | HB/G+HBGa |

Here the parity is that of the number of factors S in 051p
(6), at most the number of projections. Either entry in the
first row is strictly larger than HG, and either entry in the
second strictly larger than HB/G.

If H ≥ K² then H W² ≥ 1. Indeed H ≥ K² and K−1/K = 1/H
give H^(3/2)−H^(1/2) ≥ 1. Thus H ≥ λ² for the root λ > 1 of
λ³−λ = 1. At H = λ² we have W = 1/λ since λ⁵ = 1+λ⁴.
Both H and W increase thereafter. Now (1) shows both rows give
products strictly above one, a contradiction.

This handles z = I₀ or O₀. It remains to consider z = O₂ with
G = K.

## 4. Bounding the scale when z = O₂

Activate instead the even primary lines, in directions E and F.
Their dot product is C. Use the two choices of 051p §4,

    X₀, X₂, Y₀, O₁       and       X₂, Y₀, Y₂, O₀.

Both avoid z. In either choice the pair X₂,Y₀ contributes
at most G/(BH) < 1. Put P = B a and Q = H G a. The possible
conflict products, before multiplication by Lᵏ for k ≥ 0,
are the following. They come from 051p (6) by substituting the
heights of §1, without assuming all three steps are direct.

| Choice | Pair | Even | Odd |
|:---|:---|---:|---:|
| First | X₂, X₀ | 1/P | |
| First | X₂, O₁ | H²/B+1/P | L/P |
| Second | Y₀, Y₂ | Q/W | |
| Second | Y₀, O₀ | HG+Q/W | LQ/W |

Both choices must fail. Since 1 < H²/B < H² and 1 < HG < H²,
the rows with a constant summand require k ≥ 1 and use a
constant smaller than H² = 1/L−1. It follows at once that

    P ≤ 1,         Q ≥ W.                                          (3)

Indeed in those rows 1/P or Q/W must exceed L⁻¹−H² = 1,
and the other entries also give (3).

Return to §3. Every product in the X₀ row is at least

    W² H (G+W/(Ga)) > W² H (1+W) > 20√2/27 > 1

using (3), B > G, H > √2 and W > 2/3. Every product in the
Y₃ row is at least

    W² (HB/G+HBGa) > W² (H+WK).

Here we used Q ≥ W and B > G = K. Finally

    K > 1+1/(2H),
    H+WK > H+2/3+1/(3H) ≥ √2+2/3+1/(3√2) > 9/4.

The middle inequality uses monotonicity for H ≥ √2.
Thus the second row too gives products strictly above one.
No conflict exists, so (2) extends to a colouring, completing
the proof.
