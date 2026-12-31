# The repeated mark at five bases

Consider any five distinct listed bases of real rays in
dimension three. Require one ray selected in each and no
perpendicular pair selected together. Suppose three pairwise
nonorthogonal marks cannot all be zero.

**Theorem, hand proof.** There are just three possible
patterns of necessary contacts up to relabelling. They are
the disjoint pattern of [056bt2](056bt2-five-base-volume.md)
and two patterns on fourteen rays below. This gives another
proof of the full five-base dichotomy in
[056bt](056bt-three-zeros.md), including the counts, without
a finite search.

For unit representatives of the marks put A,B,C equal
to the absolute values of their three pairwise inner products.
Let D be the absolute determinant of their three columns.

* In the disjoint case each of A,B,C is at most 0.382
  and D exceeds 0.909 by 056bt2.
* In the fourteen-ray case each of A,B,C is **less than
  0.329** and D exceeds **0.9001**. The two marks occurring
  just once have absolute inner product at most **1/5**.

All sharp constants are determined below. In particular,
**any five listed bases** forbidding three such marks at
zero require D at least 0.9001. The marks cannot even
be close to coplanar.

## 1. Independent choices at five bases

Each base containing a mark gives a binary choice between
its other two slots. Other bases offer all three. Try one
offered slot per base independently, prohibiting only a pair
of perpendicular choices in two disjoint bases. Call this
a contact. Two disjoint bases allow at most one contact.

The independent choices suffice by the splitting argument
of [056bs §2](056bs-three-centres.md), unless there is
an incidence cycle through distinct bases and distinct
offered shared rays. Cycles of length two, three and four
are impossible by uniqueness of the common perpendicular.
For instance three distinct shared rays would put all
three bases on the same triangle.

A cycle of length five has bases (xᵢ₋₁,xᵢ,pᵢ), using
indices modulo five. The five xᵢ have no chord since one
would form a square. Thus pᵢ cannot coincide with any xⱼ.
It also cannot be perpendicular to another xⱼ. For
j = i−2 or i+1 this would identify two x rays on the
same axis pair, and j = i+2 would give a square. The
pᵢ are distinct. Equality for adjacent indices would
identify two bases, while pᵢ = pᵢ₊₂ would make xᵢ and
xᵢ₊₁ a perpendicular pair with that normal,
forcing xᵢ₋₁ = xᵢ₊₁. So some pᵢ is unmarked and we
can select it with xᵢ₊₁ and xᵢ₊₃.

We can therefore assume that even the independent choices
fail. If all five bases are binary this contradicts
[056bs §1](056bs-three-centres.md). With at most three
binary bases, [056bt2 §1](056bt2-five-base-volume.md)
proves the disjoint case. This leaves four binary bases
and one full base F.

## 2. Four binary bases

Two bases P,Q share a mark X. Write R,S for the other
two binary bases. For now we allow further shared rays.
No contact joins P,Q. Any offered slot of R or S has at
most one contact to P,Q combined. It cannot be X, and
all four offered slots at P,Q lie in X⊥.

Choose b at R and c at S. Call (b,c) viable if they have
no mutual contact and at least one choice remains in
each of P,Q. Of the four possible pairs, the mutual contact
rules out at most one. Each of P,Q rules out at most
one other pair, by contacts from b,c to **opposite**
offered slots. Thus at least one pair is viable.

For each viable pair, every slot of F must be blocked by
a **fixed** choice. These are b,c and the choices forced
at P or Q when only one slot remains there. Indeed the
remaining choices are independent, so each unfixed choice
can avoid any given slot of F. Each fixed choice can
block only one slot in F.

### Complementary pairs cannot both be viable

Suppose (b,c) and (b′,c′) are viable, with primes denoting
the other choice. At most two of b,c,b′,c′ have a contact
to F. Thus P,Q are both forced in both pairs, to the same
two choices in each, and must block two slots of F.

Say b,c block the opposite choices in P,Q respectively.
Then c′,b′ must block those same opposite choices in P,Q
respectively, since a pair of bases has at most one
contact. The remaining slot of F must be blocked by
b,c′ or by c,b′. But either pair already has a common
perpendicular at P or Q, distinct from that slot of F.
If b = c′, then b′,c have common perpendicular b and
also the opposite choice at Q, impossible since b′ and
c are distinct and R,Q are disjoint. The case c = b′
is the same.

### Two viable pairs cannot share a choice

Suppose (b,c) and (b′,c) are both viable. At most one
of b,b′ has a contact to F. Say b does not. Thus c
and the two choices a,d forced at P,Q block three slots
of F. Interchanging P,Q if necessary, b blocks a′ at P
and c blocks d′ at Q.

For (b′,c), P is free. So b′ must block the slot f of F
blocked by a. Both pairs using c′ are nonviable by the
previous paragraph. Now (b′,c′) cannot be obstructed by
P or Q since the R,P and S,Q contacts are already used.
Thus b′ and c′ have a contact. For (b,c′) to be obstructed
we must have c′ blocking a. This gives the square

    b′, f, a, c′.

Its vertices are distinct by the required disjointness
between R,P and between F,S. This finishes the claim.

### The unique viable pair

All three ways to obstruct a pair are now needed and
obstruct different pairs. Each of P,Q uses a contact to
each of R,S. These two obstructions use opposite choices
in R and opposite choices in S since each offered slot
has at most one contact to P,Q.

Label the slots as follows, with the three slots in F
left for later.

    P = (0,1,X),   Q = (2,3,X),   R = (4,5,Y),   S = (6,7,Z).

Up to renaming choices and exchanging P,Q or R,S the
contacts among the four binary bases are exactly

    0–4,    1–6,    2–5,    3–7,    4–7.

Here 5,6 is the viable pair. It forces 0,3. There must
be contacts from three of 0,3,5,6 to distinct slots in F.
Up to simultaneously exchanging P with Q and R with S,
the two possibilities are

    I.   0,5,6       II.   0,3,5.

Each pattern by itself prevents a selection, regardless
of any remaining contact. Also, the five required contacts
among the binary bases already prove that these bases
intersect only at X, so X,Y,Z are all distinct marks.

In case I, F misses Q as well. Suppose it shared an
offered slot of Q. This cannot be the slot of F in
contact with 0, since the only neighbour of 0 in X⊥
is 1. Thus the shared slot and 0 in X⊥ would both be
normal to the slot of F in contact with 0. That would
put X in F, impossible. In case II, F misses S. Neither
6 nor 7 can occur there. The first is perpendicular to
1 and the second to 4, while F already has the contacts
to 0 and 5 in those same bases.

This proves the classification, including the fourteen
covered rays and eight required extra perpendicularities.
All seven other bit strings now follow by hand in both
the disjoint and fourteen-ray cases. Give the indicated
marks one and remove the bases through them. These marks
can only exclude one additional slot, in a full base.
Indeed the only pair of disjoint bases without a required
contact is the full-full pair in the disjoint case, or
F,Q or F,S above. Thus each remaining base offers at
least two slots, all private. Apply the four-base lemma
of [041d §1](../matching/041d-five-loose-bases.md).

## 3. Two parameters for the fourteen-ray pattern

Use the first basis P as coordinate axes, in its given
order. Choose signs and scale the vectors to obtain the
following representatives, with d,s positive.

| Slot | Representative | Slot | Representative |
|---:|:---|---:|:---|
| 2 | (1,d,0) | 3 | (−d,1,0) |
| 4 | (0,s,1) | 5 | (−d,1,−s) |
| 6 | (ds,0,1) | 7 | (1,d,−ds) |
| Y | (−1−s²,−d,ds) | Z | (−d,1+d²s²,d²s) |

Indeed 4 is normal to 0, and 5 is normal to 2,4. Then
7 is normal to 3,4, and 6 to 1,7. No denominator used
in choosing the scales can vanish since the rays are
distinct.

Set q = d² and t = s². The three slots hitting F, expressed
in that basis, have a zero diagonal. Thus their squared
determinant is at least four times the product of their
pairwise inner products, by [056bt2 §2](056bt2-five-base-volume.md).
This holds for unnormalised columns too. It gives

    I.   1 ≥ 4q(1+q)t,          II.   t ≥ 4q(1+q).              (1)

Let A,B,C refer to the normalised inner products of X,Y,
of X,Z, and of Y,Z respectively. All are positive in
the orientations above. Direct multiplication gives

    A² = qt / ((1+t)(1+q+t)),
    B² = q²t / ((1+qt)(1+q+qt)),
    C = AB/q,      D² = 1−A²−B²−C²+2ABC.                         (2)

These identities and (1) are also a compatibility test for
any proposed three marks. For example recover q from the
three inner products, then test the at most two positive
roots t of the equation for A².

## 4. Sharp bounds on the inner products

First

    1/A² = (t + (1+q)/t + 2+q)/q ≥ 5+4q+2/q ≥ 5+4√2,

by (1). Similarly

    1/B² = (qt + (1+q)/(qt) + 2+q)/q.

In case I the last expression is at least 9+4q+6/q.
In case II with q ≤ 1/2 we have

    B² ≤ q/(2√(1+q)+2+q)
       = (√(1+q)−1)/(√(1+q)+1) ≤ 5−2√6.

Otherwise qt ≥ 4q²(1+q) > √(1+q). Thus 1/B² is minimised
at the boundary t = 4q(1+q) in (1). Its value there is

    F(q) = 4q(1+q) + 1/(4q³) + 2/q + 1.

This strictly convex function has a unique minimum at
the positive root q₀ of

    32q⁵ + 16q⁴ − 8q² − 3 = 0.

We have 0.6446 < q₀ < 0.6447 by substitution. Even
F(2/3) beats all earlier cases. Hence the sharp upper
bound on max(A,B) is

    1/√F(q₀) = 0.328327… .

### The two single marks

For this and the determinant bound put

    z = qt + (1+q)/t,        H = (z+1+2q)/q.

Multiply out (2) to get

    C² = q / ((z+1+2q)(z+1+q+q²)),
    A²+B² = C² ((1+q)z + 2q(2+q)).

For fixed q the first expression is largest at the
smallest possible z, bounded below by 2√(q(1+q)).
Putting b = √(q/(1+q)) in that bound gives

    C ≤ b(1−b)/(1+b−b²) ≤ 1/5.

Equality requires b = 1/2, q = 1/3 and t = 2.

## 5. Sharp bound on the determinant

The last two identities give

    1−D² = U(q,H) = ((1+q)H−1) / (H(H+q−1)).

For H > 1 this increases in q and decreases in H.
In case I,

    H ≥ 4(1+q)² + 2 + 1/q.

Thus U < (1+q)/(H+q−1) ≤ 1/6 since
4q + 1/(q+q²) ≥ 1, splitting at q = 1/4.

For q ≤ 2/5, we have

    H ≥ 2√((1+q)/q) + 2 + 1/q > 8,

giving U ≤ U(2/5,8) < 0.18. We may therefore take
case II with q > 2/5. Now 16q³(1+q) > 1, so t is
above √((1+q)/q). The smallest H again occurs at the
boundary t = 4q(1+q), giving

    H(q) = 4q(1+q) + 1/(4q²) + 2 + 1/q.

Differentiate U(q,H(q)). Its derivative has the sign of

    H(H−1) − ((1+q)H+q−1) H′,

or on multiplying by 16q⁵,

    2 + 15q + 44q² + 100q³ + 144q⁴ + 64q⁵
      − 320q⁶ − 960q⁷ − 768q⁸ − 256q⁹.

This has a unique positive root q₁ by dividing by q⁵.
Substitution gives 0.6338 < q₁ < 0.6339, and even
U(2/3,H(2/3)) exceeds 0.18. Hence the sharp lower
bound on D is

    √(1−U(q₁,H(q₁))) = 0.900104… .

## 6. Attainment

In case II let r be a negative real root of

    (1+q)r² + sr + q = 0.

Choose the following basis F, in the order of the
contacts to 0,3,5.

    (0,1,r),       (−r,−rd,d),       ((1+r²)d,−r²,r).

These vectors are mutually perpendicular. The quadratic
ensures the last contact. For the bounds on B and D use
q = q₀ and q = q₁ respectively, t = 4q(1+q), and the
double root r = −√(q/(1+q)). For the bound on C use
q = 1/3, t = 2 and r = −1/√2.

All fourteen rays are distinct. For instance the signs
of the three coordinates distinguish the last two slots
of F from all earlier rays with no zero coordinates,
except for the possible coincidence of the last with Z.
But its dot product with 7 is d(1−rs) > 0.

In fact the five bases are all geometric bases in each
example. The only possible further contact is between F
and S. In the order above for F and using 6,7,Z for S, the
signs of the inner products are

    − + +      − + +
    + − +      + + +
    + + −      0 + −

respectively for the double roots and for q = 1/3.
Indeed put u = −r/s. The middle entry has the sign of
u(1+q)−q, and the bottom left that of q(1+u²t)−u.
At a double root u = 1/(2+2q) and here q > 1/2.
The additional contact between the last slot of F
and 6 for q = 1/3 gives no further triangle.

Run `python3 -B repeated_mark.py` here for an
[exact arithmetic check](repeated_mark.py) of the quoted
rounding and the signs in these constructions.
