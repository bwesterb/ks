# Two largest islands exclude both other diagonal caps

Consider a finite family of real rays in dimension three with
required bases and all perpendicular pairs. Assume no independent
selection meets all required bases. Fix a required basis F,
the coordinate frame. Write α = asin(1/√3) and

    D₁ = (−1, 1, 1),    D₂ = (1,−1, 1),    D₃ = (1, 1,−1).

These and (1,1,1) represent the four signed diagonals. Use
projective distance. A closed α-cap at Dᵢ selects the unit
rays q with |Dᵢ·q| ≥ √2. It misses F.

**Theorem, by hand.** At most **two** islands missing F can
attain the maximum single-island area of
[038](../islands/038-sharp-island-area.md). If two attain it,
the closed α-cap at **each** of the other two diagonals misses
a further required basis.

In particular this improves the upper bound three in
[100 §3](100-six-bisectors.md). There is no order or criticality
assumption. The extra basis missed can depend on the diagonal.

## 1. Corner inequalities for two islands

By the equality description in 038 and 100 §3, a largest
island is in a unique signed sector and its closure contains
the three permutations of (1,2,2)/3 with those signs.
Two largest islands are in different sectors. By signed
permutation we can take their diagonals to be D₁,D₃, and
any specified third diagonal to be D₂.

Write S₁,S₃ for the two selections. Each misses just F.
Orient each of its selected rays towards its own sector,
with unit length. Its dot product with each of the three
signed permutations of (1,2,2) is at least 3/√2. In particular
Sᵢ lies in the closed α-cap at Dᵢ by 100 §3. Every ray in
that cap has the indicated coordinate signs, allowing zero.
Indeed the maximum dot product when a sign is wrong is √2,
attained only at the bisector with that coordinate zero.

The two caps meet just at

    M₂ = (1,0,−1),

where we suppress normalization. The intersection is a
singleton because the projective distance between D₁ and D₃
is 2α. Both S₁ and S₃ contain M₂. Otherwise the corresponding
selection could add e₂, since M₂ is its only possible
blocker there. The same observations apply to the other
pairs of caps, with the indices permuted.

Consider a member q of S₁ other than M₂. We can discard
rays in no required basis throughout. Write

    q = (−a,b,c),    a,c ≥ 0,    b > 0,    a²+b²+c² = 1.

In a required basis containing q there is also a member
of S₃, distinct from q and perpendicular to it. Testing q
at one corner of its own island gives

    2a + 2b + c ≥ 3/√2.

The member of S₃ has dot product at least 3/√2 with
(2,1,−2). So the absolute dot product of q with this same
vector is at most 3/√2, by Pythagoras. Thus

    2a − b + 2c ≤ 3/√2,      hence c ≤ 3b.

We claim the strict inequality

    c − a < 2b.                                                 (1)

Otherwise x = a/b and y = c/b satisfy x+2 ≤ y ≤ 3, so
0 ≤ x ≤ 1. Squaring the first corner test gives

    0 ≤ 2(2x+2+y)² − 9(x²+1+y²)
      ≤ 2(3x+4)² − 9(x²+1+(x+2)²) = 12x − 13 < 0.

The middle inequality holds since the expression decreases
in y for y ≥ x+2. This proves (1), using just two islands.

## 2. A basis with three different marks

Assume towards a contradiction that the third cap, at D₂,
meets every required basis except F. Let q be as above.
Suppose a basis through q has three distinct marks, meaning
q from S₁, u from the third cap and v from S₃, all different.
Orient u,v so D₂·u,D₃·v ≥ √2. Then

    8 ≤ (D₂·u + D₃·v)² + (D₂·v − D₃·u)²
      = 6 − (D₂·q)² − (D₃·q)² + 2(D₂ × D₃)·(u × v)
      ≤ 4 + 4bc + 4(b+c).

Indeed (q,u,v) is orthonormal, D₂ × D₃ = (0,2,2), and
(D₂·q)² + (D₃·q)² = 2a² + 2(b−c)² = 2 − 4bc. Hence

    b+c ≥ 2(√2−1) > √(2/3),

using bc ≤ (b+c)²/4. Since b²+c² ≥ (b+c)²/2, this forces

    a < b+c.                                                    (2)

Consequently any q in S₁ with **a > b+c** can occur only
in a basis where the other two marks coincide. Indeed q
cannot itself be doubly marked, since the cap intersections
are bisectors. The common mark of the other two caps is

    M₁ = (0,1,−1).

There is only one possible basis through q and M₁. So every
such q is private, and that basis has the following form
in unnormalized representatives,

    M₁,    (−t,1,1),    (2/t,1,1),        t > 2.                (3)

## 3. Exchange and fill

Start with S₁. In every instance of (3) exchange (−t,1,1)
for (2/t,1,1). This preserves coverage away from F, since
each exchanged ray was private. The new rays (w,1,1) have
0 < w < 1 and are mutually nonorthogonal. Their dot products
with all remaining (−a,b,c) are positive because a ≤ b+c.
This includes M₂ oriented as (−1,0,1).

Now drop M₂ and add e₂. No remaining selection is perpendicular
to e₂. We have met F and any basis through M₂ and e₂.
Each other required basis through M₂ has the form

    M₂,    (1,−s,1),    (1,2/s,1),        s > 0.

* If s ≥ 2 choose (1,−s,1). Its dot product with a retained
  (−a,b,c) is c−a−sb < 0 by (1). Its dot product with an
  exchanged (w,1,1) is w+1−s < 0.
* If s < 2 choose (1,2/s,1). Its dot product with a retained
  ray is c−a+2b/s > 0 since a ≤ b+c and b > 0. Its dot
  product with each exchanged ray is positive.

All the new choices have nonzero second coordinate. In the
plane perpendicular to M₂, two perpendicular choices could
only be the two members of a single pair, of which just
one was taken. Thus the result is an independent selection
meeting every required basis. This contradiction proves
the theorem.

## 4. A witness even without the third cap assumption

The exchange argument uses the third cap only to put
every q with a > b+c in (3). Thus two largest islands
already force **some** basis through such a q avoiding M₁.
By §2 this basis is missed by the cap at D₂. Exchanging
the roles of the two islands gives the corresponding
witness on the other side. The two witnesses may be the
same basis.

The proof concerns exact equality in the area bound.
[099a](../local-forcing/099a-a-largest-island.md) attains
one largest island. We leave open both simultaneous attainment
by two islands and a uniform area loss for near-equality.
