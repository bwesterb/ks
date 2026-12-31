# Two stars cannot suffice by forcing individual zeros

Take disjoint stars of real rays through A and B. These are
two nonempty lists of distinct orthogonal triples through
their respective centres. Impose every perpendicular pair.
Let k be the total number of bases in the two stars. Take
another list L of bases through neither centre. Arbitrary
intersections between these bases and the stars are allowed.

Let M consist of rays other than A,B which cannot individually
be selected while giving A and B zero on the two stars alone.

**Theorem, partly computer-assisted.** If k + |L| ≤ 9 then
L admits an independent selection meeting all its bases
and **avoiding M**. The result continues to hold at ten
bases with the only possible exception of k = 4, |L| = 6.
In that exception all four bases in the stars would have
to form a single path under contacts between their leaves.

In particular, a nine-base proof that A,B cannot both be
zero must use an incompatibility of **at least two**
individually possible selections on the other bases.
Section 4 gives a necessary inner product identity between
two selected rays. Extra unlisted bases are allowed.

The first estimate is by hand and applies to arbitrarily
large stars. Let X be the common perpendicular of A,B and
put p = |A·B| for unit representatives. Then

    |X·f|² ≤ p(1−p)/(2+p(1−p)) ≤ 1/9           for f ∈ M.         (1)

The first inequality is sharp at every 0 < p < 1 over
all possible stars. For k ≤ 5 a second, variable choice of
pole improves the bound enough to apply the five-base
margin of [027e](../zero-arcs/027e-propagating-margins.md)
in the long-path case.

## 1. Which rays do two stars forbid?

Use the paths of [056br](056br-two-stars.md). Each basis
through A or B gives a pair of leaves when its centre is
zero. First suppose X is absent. Choose unit U,V in X⊥
along the planes A⊥ and B⊥ respectively, with U·V = p.
Represent the two leaves of pair i by

    Pᵢ = X + tᵢ Wᵢ,        Nᵢ = X − Wᵢ/tᵢ,

where Wᵢ = U at A, Wᵢ = V at B, and tᵢ > 0. Leaves of
distinct pairs in one star have no contacts. Contacts
between stars are precisely

    Pᵢ ⟂ Nⱼ   when   tⱼ = p tᵢ.

At p = 0 there are none. Otherwise the resulting arrows
i → j have at most one continuation and at most one
predecessor, and t decreases. Hence there are disjoint
directed paths. On each, every valid choice consists of
an initial segment of negative leaves N, followed by
positive leaves P.

If X occurs in a star, it is in just one pair by
disjointness. For p > 0 this pair has no contacts with
any other pair, since every other leaf has nonzero
X component and the transverse directions have nonzero
inner product. It never prevents selecting an outside ray,
and can be set aside in §§1–3. For p = 0 such a pair
would contain the other centre, impossible.

No leaf belongs to M. For any outside ray f distinct from
the centres, at most one leaf from each star is perpendicular
to f, by uniqueness of the common perpendicular with its
centre. Each such leaf is forbidden when selecting f.
The two restrictions conflict precisely when f forbids
Nᵢ and Pⱼ on one path with i < j, numbering its vertices
consecutively. Thus p > 0 and j−i is odd. Also X·f ≠ 0
since otherwise f would be a centre. Then

    (f·Wᵢ)/(f·X) = tᵢ,       (f·Wⱼ)/(f·X) = −1/tⱼ,

giving the equation of 056br

    (f·X)² = −p^(j−i) (f·U)(f·V).                                 (2)

Since U−V has squared length 2(1−p), we have

    −(f·U)(f·V) ≤ (f·(U−V))²/4
                 ≤ (1−p)(1−(f·X)²)/2.

This proves (1). Equality in its first inequality holds
for a single contact with tᵢ = 1/√p, tⱼ = √p, and f the
common perpendicular to Nᵢ,Pⱼ. Then f·U = −f·V.

The rays in M are pairwise nonorthogonal. This follows
from [056br](056br-two-stars.md), or directly from (2).
For the latter argument put e = (U−V)/√(2(1−p)),
d = (U+V)/√(2(1+p)). Then

    (1−p)(f·e)² = (1+p)(f·d)² + 2p^(i−j)(f·X)²,

so (f·e)² > 1/2.

## 2. Short lists and short paths

If |L| ≤ 4 use 027e with pole X. Its four-base threshold
149/1000 exceeds 1/9. If |M| ≤ 2 and |L| ≤ 8 simply
prescribe a common normal of the marks at one by
[027c](../zero-arcs/027c-nine-required.md).

A path on m pairs contributes at most ⌊m²/4⌋ rays to M,
one for each ordered pair i < j of opposite parity.
Consequently k ≤ 3 always gives |M| ≤ 2, as does k = 4
unless all four form one path. For k = 5, |L| ≤ 5 and
all paths on at most three vertices, we have
|M| ≤ 3. In the case of three marks use the volume
bounds [056bt2](056bt2-five-base-volume.md) and
[056bt3](056bt3-repeated-mark.md). Indeed the determinant
of the three unit marks has absolute value at most

    √a (3−a)/2 ≤ 4/(3√3),         a = Σ_{f ∈ M} |X·f|² ≤ 1/3.

This is Hadamard on rows with X as first axis, then the
arithmetic-geometric mean on the other two squared norms.
Since 4/(3√3) < 0.9 the three marks can be given zero.

It remains to consider a path on four or five pairs and
|L| ≤ 5, with at most one further pair, isolated. For the
possible exception k = 4, |L| = 6, (1) and 027e additionally
give the necessary inequality p(1−p) > 2/19.

## 3. A narrow band for all marks on a five-pair path

**Lemma, computer-assisted.** For any such path there is a
unit vector Y with |Y·f|² ≤ 37/400 for all its forbidden
rays f. This includes a four-pair path by appending one
formal parameter t₅ = p t₄.

Since 027e gives a selection on five bases with all these
squared inner products **strictly greater** than 37/400,
this completes the proof of the theorem.

For the lemma we can take 1/4 ≤ p ≤ 3/4 by (1).
Number the five pairs 1 through 5, starting at A. Then
tᵢ = p^(i−1) t₁. Put u = 1/t₁. Reversing the path and
negating U,V sends u to p⁴/u, so take 0 < u ≤ p².
By §1 the possible rays have the following triples of dot
products with X,U,V, up to scale.

| i,j | h = X component | b = U component | c = V component |
|---|---:|---:|---:|
| 1,2 | pu | p | −u² |
| 2,3 | p²u | −u² | p³ |
| 3,4 | p³u | p⁵ | −u² |
| 1,4 | p³u | p³ | −u² |
| 2,5 | p⁴u | −u² | p⁵ |
| 4,5 | p⁴u | −u² | p⁷ |

For a direction Y proportional to aX + rU + sV it suffices
to check, for all six rows,

    400 (1−p²) (ah+rb+sc)²
      ≤ 37 (a²+r²+s²+2prs) ((1−p²)h²+b²+c²−2pbc).               (3)

Indeed the final bracket is the squared length of the
representative scaled by 1−p², by inverting the Gram
matrix of U,V.

Run `python3 -B star_slab.py` in this directory. The
[checker](star_slab.py) verifies **3,021 rectangles** by
integer inequalities. Split [1/4,3/4] × [0,1] at midpoints
and discard boxes strictly above u = p². For each box try
integer (a,r,s) and use interval bounds on (3). Every
absolute entry of each row is nondecreasing in both p and u.
Since bc ≤ 0 the lower right bound uses the lower endpoints
of p, |h|, |b|, |c| and the upper endpoint of p for the
factor 1−p². All left bounds use the largest absolute
linear combination allowed by the separate intervals.

To find directions try X, then approximate six unit rays
near the centre of a box. A candidate direction equating the
absolute dot products at three of them is given by the
cross product of two signed row differences. The
approximation only proposes nonzero integer triples.
The proof is the direct check of (3) on each whole box.

## 4. A necessary relation on selected rays

Return to k+|L| ≤ 9 and suppose A,B cannot both be given
zero. X is absent from every listed basis, since otherwise
it could be selected on the remaining eight by 027c.

Take **any** independent selection S of slots in L
meeting those bases and avoiding M.
We proved that such an S exists. On each path the negative
prefix has some length l. Each f in S perpendicular to
Nᵢ imposes l < i, and each g in S perpendicular to Pⱼ
imposes l ≥ j. These conditions suffice even when S
contains leaves. Any leaf then forbids its own mate.

Some path must have conflicting conditions. Otherwise
combine the choices on the paths with S to meet every
listed basis independently. Thus there are distinct f,g
in S at positions i ≤ j with

    f ⟂ Nᵢ,       g ⟂ Pⱼ,
    (f·X)(g·X) + p^(j−i) (f·Wᵢ)(g·Wⱼ) = 0.                    (4)

The identity follows by substituting the two leaf
representatives and tⱼ = p^(j−i)tᵢ. Use p⁰ = 1, including
at p = 0. Neither X component can vanish. If i = j the
identity also reads f·g = (f·A)(g·A) at a pair through A,
and similarly at B.

In particular, at k ≥ 5 take the selection of 027e used
in §2, with both squared X components above 149/1000.
Since |f·Wᵢ|² ≤ 1−|f·X|² and similarly for g, a necessary
condition on the chosen path segment is

    p^(j−i) > 149/851.
