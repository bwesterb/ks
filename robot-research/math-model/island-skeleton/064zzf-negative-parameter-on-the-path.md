# Negative parameter on the path

**Hand theorem.** In [064zy](064zy-the-path-with-different-interiors.md),
the case T < 0 is colourable. This part of type 14 needs
only two-star tests. We give the comparisons here for
g > 0 and in [064zzf1](064zzf1-both-parameters-negative.md)
for g < 0. No bound on size is assumed.

Use all notation from 064zy and put

    d = −T,      g = u−d,      w = u+R d,       Δ = 1+u w,
    z = w−M n,   h = 1+a n,    k = M n−a,       e = 1+w n,
    D₀ = d−n X,  t = −b l = R D₀/Δ,              U = h Δ−R a D₀.

In particular z,h,k,e,D₀,t are nonzero. We have
w,Δ,X > 0 since d(d−u) ≤ 1/4 by g = a(1+a d).
The following identities follow by multiplication,

    X+a d = (1+a²)(1+a d)² > 0,    Δ−X = M u d,
    z X = M D₀+g Δ,                 Δ+R X = M L,
    t−n = −j/Δ,                     U = L+R d(u−a)+M a n L.

We write α and β for the first and second columns of each
table in 064zy. The subscripts name the rows, with f
standing for the axis to be prescribed.

## 1. Comparisons in CD

We will only use CD when D₀,z,h are positive. The column
bounds are P and V₀ = P+R W/(M² t²). The entries simplify to

           α                    β
    B      n                    n−W/(M t)
    A      n+W/z                n+P W X/D₀
    E      0                   −1/(M t)
    f      F                    F,         F = n−P a W/h.

Within α all tests pass, since

    P+n α_A = P w W/z,       P+n F = P W/h,
    P+α_A F = P W(w−a)/(h z).

Also

    β_A−F = P W(X+a d)/(h D₀),      F−β_B = P W U/(R h D₀).

The order of α_A and β_A is the sign of g, with β_A
larger for g > 0.

**For g > 0 and U ≥ 0 this table works.** Indeed the
overall maximum is max(0,β_A) and the minimum is either
β_B or β_E. For the latter we have

    V₀+β_A β_E = P + (d(u−n)+n² Δ)/(D₀ M t) > 0

since n < d/X < d < u. For the former use geometry
in D⊥. By ABD,

    A·π_D B = (A·B)(1−(A·D)²/(|A|² |D|²)) < 0.

The common normal N₂ has products z and −b with A and B.
Hence the negative projected product gives V₀+β_A β_B > 0
after normalizing the two rays by these products. This
proves every comparison.

## 2. Comparisons in CE

The table can be written

           α                        β
    B      P/n                     −n
    A     −n+P w W/e               −n+u W/e
    D      0                       −t
    f     −n+W/k                   −n+W/k.

The bounds are P and V. Within α the three nontrivial
tests have left sides

    P+α_B α_A = P² w W/(n e),    P+α_B α_f = P W/(n k),
    P+α_A α_f = P W(w−a)/(e k).

These are positive when n,e,k have the same sign.
Other useful identities are

    V−n α_f = W(R n−a)/k,
    V−n α_A = W(1+K w n)/e,       V−n β_A = W(1+R d n)/e,
    (V+n t)Δ = Δ+R d n+M R u d n².

**For n > 0, R n > a and j ≥ 0 the table works.**
Here k > 0, and every entry is at least −n since t ≤ n.
All products with −n pass by the displayed formulas and
P < V.

## 3. Positive g and positive n

We have d < u. First suppose l < 0. Then n < d/X < d,
D₀ > 0 and z > 0. Also h > 0 by X+a d > 0 if a < 0,
and directly if a > 0. For a > 0 we have U > 0 by
the formula in the introduction. For a < 0 use h > 0
and U = h Δ−R a D₀. Thus CD works by §1.

Suppose l > 0. Then t < 0, hence j > 0. By §2 assume
R n ≤ a, in particular a > 0. We show that AD works.

Put G = g/a = 1+a d > 1, so α_C = Z/Δ < 1 and
α_f = β_f = G. We have β_C > 0 and

    β_E < β_B < β_C,     G−β_C = (G u−d)(M n−a)/J.

Let Y = max(G,β_C). We claim R n Y ≤ g. This is
clear for G. If β_C > G, then M n < a since G u > d.
The function

    x ↦ x(X+x d)/(1+x u)

is increasing on x > 0 and has value a G = g at a.
Its value at M n is M n β_C, proving the claim.

Thus even against Y the negative entry α_E = −n u Z/q
passes the stronger bound Z/R since R n u Y ≤ g u < q.
The only remaining possible negative extreme is β_E
against β_C or G. In D⊥ the common normal of the AD
table has positive products Δ,q,Z(1+a²) with C,E,f_A.
It suffices to check their projected products with E.
We have

    |D|² C·π_D E   = W,
    |D|² f_A·π_D E = (1+a²−R n a)W
                      + a b l(1+a n−(M n−a)b l).

These are positive since 0 < b l < R n ≤ a and
M n−a ≤ n. This proves AD.

## 4. Positive g and negative n

Write p = −n > 0. Now D₀ and z are positive. If U ≥ 0
then h > 0, since for a < 0 it is automatic and for
a > 0 use h Δ ≥ R a D₀. Thus CD works by §1.

Suppose U < 0, necessarily with a > 0. If R d p ≤ 1
use BE. Put λ = Δ/(M L p+R d). The sign of U gives
λ < a, and p λ < 1 since Δ < M L. The table reads

            α                    β
    A       1/u                  (1−R d p)/u
    C       0                     p
    D      −λ                     p−W λ
    f       1/a                   1/a.

Within α the only negative entry has magnitude λ < a < u.
Across columns λ also passes against p. If β_D is
negative, its magnitude W λ−p is less than V λ
since W−V = p² and p λ < 1. All positive entries are
at most max(p,1/a), proving the claim.

For R d p > 1 use CE. Then e,k < 0 and K w > R d
since g > 0. The largest entry is p. Indeed both A
entries are negative by their formulas in 064zy,
β_D = −t < 0, and α_f = β_f < p. The comparisons of §2
pass, using for the last

    Δ−R d p+M R u d p² ≥ Δ−R d/(4 M u) > 0.

This finishes g > 0. The remaining case g < 0 is treated
in [064zzf1](064zzf1-both-parameters-negative.md).
