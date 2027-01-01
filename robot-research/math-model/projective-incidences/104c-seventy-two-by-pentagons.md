# At most 72 right angles on 29 real rays

**Theorem by hand.** For n ≥ 4 distinct real rays in
dimension three let m count the perpendicular pairs. Then

    328m ≤ 11n² + 513n − 210.

For minimum degree at least three, with dₓ the degrees,

    328m + 9 Σₓ (dₓ−5)(dₓ−6) ≤ 11n² + 513n − 210.              (1)

At n = 29 the right side is 23,918, just below the 23,944
that 73 pairs would require. The new ingredient is the
incidence of **pentagonal faces of the projective arrangement**.
These are different from pentagons of the orthogonality graph.

## 1. Strips of quadrilaterals

Use the hypotheses and notation of
[104b §§1–3](104b-triangles-and-quadrilaterals.md).
Each line contains at least two heavy vertices. Write M₀
and M₃ for the numbers of all-ordinary and all-heavy triangles.
Let S = Σ_nontri h_f. In particular S includes all the corners
of all-heavy nontriangles.

Continue straight through a quadrilateral of Q by leaving
through the edge opposite the entry. Continue for as long
as the next face belongs to Q. From any triangle bordering
a member of Q, this produces a strip whose other end is
a nontriangle outside Q. In fact the two side lines of the
strip are fixed throughout, because the corners are ordinary.
A triangle at the other end would have the same apex as
the first one. Each side line would return to the apex
having passed through only ordinary corners.

This continuation is reversible, with opposite pairs of
edges as the two possible passages through a quadrilateral.
Each passage has at most one neighbour at each end. In
a finite collection of such passages a strip starting at
a boundary has to end and distinct starts at triangles
cannot use the same exit. Thus

    Σ_{f∈Q} t_f ≤ Σ_{f nontri, f∉Q} s_f.                           (2)

Let q count the all-ordinary pentagons with a triangle on
the outside of **every** edge. In particular 2q ≤ P.
Then

    5Δ − 4P + 3q ≥ 5M₀ + 5M₃ + S.                              (3)

Indeed, in 5Δ−4P the nontriangle contribution from 104b (3)
is 16j−58+5h_f−5t_f. On Q it is 6−5t_f ≥ −2t_f.
On every other nontriangle the contribution, after adding
three at each of the q pentagons, is at least 2s_f+h_f.

* For a mixed quadrilateral use t_f+s_f ≤ 3−h_f, h_f ≥ 1.
  An all-heavy one has t_f = s_f = 0.
* For j ≥ 6 use t_f+s_f ≤ j−h_f. The same works for a
  pentagon with h_f ≥ 1.
* For an all-ordinary pentagon the difference before adding
  the three is 12−3t_f, negative just at t_f = 5.

Sum and use (2), proving (3).

## 2. Five triangles around a pentagon

At each of the q pentagons consider its five exterior
triangles, indexed by edges. Call a triangle a centre at v
when its apex v is heavy and the apices at **both** adjacent
edges of the pentagon are heavy. There are at least 5q−9M₀
centres in all. Indeed each all-ordinary triangle at an
edge spoils at most three positions on this pentagon, and
has only three edges.

At a heavy vertex v of multiplicity i let kᵥ be the number
of centres there, Fᵥ the incident nontriangle count, Cᵥ
the incident all-heavy triangle count. We claim

    kᵥ ≤ i²−9i+22 + Fᵥ + Cᵥ.                                   (4)

Count the 2i sectors at v. A centre uses its own sector
and the sectors immediately to its left and right. Its two
base corners are ordinary. At either one, o, the line
continuing the pentagon edge beyond o goes to the heavy
apex w of the neighbouring exterior triangle. Consequently
the sector beside the centre across vo, if triangular,
has corners v,o,w. It cannot itself be a centre at v.
It can be used as a neighbouring sector just once at v,
since only one of its two radial edges has an ordinary
other end. Nontriangles can be used twice. Thus

    3kᵥ ≤ 2i + Fᵥ.                                               (5)

For i other than five this suffices for (4), using
⌊2i/3⌋ ≤ i²−9i+22. At i = 5 it also suffices if Fᵥ ≥ 1
or Cᵥ ≥ 1. Otherwise three centres would use nine distinct
sectors in three blocks of three. Each block begins and
ends with a radial edge to a heavy neighbour. The remaining
sector is therefore an all-heavy triangle, a contradiction.
This proves (4).

## 3. Summing the bound

Put B = Σ_{i≥3} (i²−9i+22)tᵢ. Since Σ Fᵥ = S and
Σ Cᵥ = 3M₃, the centre count and (3) give

    5q ≤ B + S + 3M₃ + 9M₀
       ≤ B + (9/5)(5Δ−4P+3q).

Rearrange to 36P ≤ 5B+45Δ+2q, then use 2q ≤ P. We have

    7P ≤ B + 9Δ,
    11t ≥ 105 + Σ_{i≥3} (−i²+38i−127)tᵢ.

This is an arrangement inequality with no polarity
assumption. Counting line pairs gives

    11n(n−1) − 210 ≥ Σ_{i≥3} (9i²+65i−254)tᵢ.                    (6)

As in 104b §4 use the arrangement of polar lines. With
minimum degree at least three, the arrangement hypothesis
holds and the rays themselves give n heavy vertices. Every
coefficient in (6) is positive. Since

    9i²+65i−254 = 164i−524+9(i−5)(i−6),

we obtain (1). For arbitrary families check orders 4 to 7
by 4m ≤ n(1+√(4n−3)) as in 104b, then delete a vertex
of degree at most two if one exists. The right side in (1)
increases by 22n+502 ≥ 656 at every step from order 7 on,
proving the unweighted claim.

In particular the bounds on m at orders 26 through 31 are
now **62, 66, 69, 72, 76, 80** respectively.
