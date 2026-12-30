# Equality in the four-untouched-base bound at a threefold ray

**Theorem.** In any finite uncolourable system of real rays in
dimension three, count all orthogonal pairs and all bases. Suppose v
belongs to exactly three bases, and exactly four bases are untouched
by v, meaning they contain neither v nor a neighbour of v. Then at
least **two of the three bases through v have all three rays shared**.
Here shared means belonging to more than one base.

This strengthens [rule 1](../../notebook/22-colouring-rules.md) at
multiplicity three. It is sharp. In the 31-ray Conway–Kochen set,
(0,0,1) lies in three bases with respectively 0, 2 and 2 shared
mates, and exactly four bases are untouched. The
[checker](equality.py) verifies this from integer coordinates,
including the absence of a colouring.

Consequently a threefold ray leaves **at least five** bases untouched
if fewer than six excess incidences are available, or if it has no
two fully shared bases. The excess is 3T−n when T bases cover n
rays. The theorem needs no bound on T or n. The argument combines
the orbit lemma of [023](../incidences/023-two-stars-impossible.md)
with the projection construction of [006](../forcing/006-one-untouched.md).
Here v is deliberately set to **zero**.

## The orbit of four

Write the three bases through v as v and a horizontal pair each.
A ray is horizontal if perpendicular to v. Each ray w in an untouched
base is perpendicular to a member of one of those three pairs.
Otherwise [rule V](../../notebook/23-sharper-rules.md) would still
leave four untouched bases after removing those containing w.

An untouched base has at most one edge to each base through v, since
two zeros in a 3 by 3 orthogonal matrix force a common ray. Thus it
meets all three pairs. By the orbit lemma all four untouched bases
are the successive images of one base E under the quarter-turn R
about v. We number them 0 to 3 starting at E.

Take unit representatives with v vertical and E consisting of eᵢ
with aᵢ = v·eᵢ > 0. Write

    cᵢ = aᵢ²,     pᵢ = eᵢ − aᵢ v,      Σ cᵢ = 1.

Label the horizontal pairs by i, putting

    hᵢ = line of Rpᵢ,        hᵢ′ = line of pᵢ.

In the even bases the i-th ray is perpendicular to hᵢ, in the odd
ones to hᵢ′. It is perpendicular to no other horizontal ray.
Starting the orbit one step later exchanges the labels h and h′
simultaneously. Useful identities for distinct i,j,k are

    |pᵢ|² = 1−cᵢ,   pᵢ·pⱼ = −aᵢaⱼ,   |pᵢ·Rpⱼ| = aₖ.

The last follows by taking the component of eᵢ × eⱼ along v.

## How to complete a choice

We seek a colouring assuming **at most one** of the horizontal pairs
has both members shared. Select one member of each pair. Also select
every horizontal ray outside them. This is safe because two perpendicular
horizontal rays form a base with v. They would already be a pair on
our list. Give v zero.

Select one ray from each untouched base as specified below. The only
bases still requiring attention are through unselected shared
horizontal rays h. They have two nonhorizontal options each. A
nonhorizontal ray different from v has a unique representation
by (b,1) for a planar vector b. The two options in such a base
have planar vectors q and −q/|q|², on the line perpendicular to h.
Neither conflicts with the selected horizontals.

Form the set of the four selected planar vectors and **all** their
iterated orthogonal projections onto the lines corresponding to
unselected shared horizontals. It suffices that no two vectors in
this enlarged set have dot product −1. Indeed, select every actual
option appearing there. For any pair still unfilled choose its shorter
option, of length at most one. A conflict with an earlier selected
vector would place the opposite option in the enlarged set, since
the projection of b onto the line of q is q exactly when
b·(−q/|q|²)=−1. Two shorter options cannot conflict unless both are
unit and opposite, making them the same pair. This selects a
conflict-free set meeting every base. Give all remaining rays zero.

## When none of the c values is 1/2

Choose i to be the exceptional pair with both mates shared if there
is one, and any index otherwise. Choose j,k so cⱼ ≤ cₖ. In pairs
j,k select the shared mate whenever present. Start the orbit so
that hⱼ is selected. In pair i select hᵢ′. Only hᵢ can now require
completion.

Take the i-th ray in both even bases and the j-th ray in both odd
ones. All four are compatible with the selected horizontals. Every
even choice lies on the planar line A of pᵢ, the only projection
line we need. Its two signed coordinates are ±P, with

    P² = (1−cᵢ)/cᵢ.

The two odd choices project onto A with coordinates ±W, where

    W² = cₖ / ((1−cᵢ)cⱼ).

The original odd pair does not conflict since cⱼ ≠ 1/2. All other
conflicts can be tested on A. We have P ≠ 1, W > 1, and
P²W² = cₖ/(cᵢ cⱼ) > 1. Thus there is no conflict.

This case alone proves the corollary when there are fewer than six
excess incidences. In the next case the half-height index i has
opposite rays in the orbit perpendicular in both parities. They
form a base with hᵢ and one with hᵢ′, respectively. This already
costs two excess incidences at v, one at each of hᵢ and hᵢ′, and
one at each of four distinct orbit rays.

## A value cᵢ = 1/2

By the preceding observation both hᵢ and hᵢ′ are shared. So at most
one mate is shared in each of the remaining pairs j,k. We will
select the horizontals

    hᵢ′, hⱼ′, hₖ

and the following rays from bases 0,1,2,3 in order

    eᵢ,   Reₖ,   R²eⱼ,   R³eₖ.

They are compatible with these horizontals. Orient the orbit labels
so hⱼ′ is the shared member of pair j if one exists. If j,k can be
covered by selecting their shared members in opposite parities,
choose k with cₖ ≤ cⱼ and orient the orbit accordingly. This includes
a pair with neither member shared. Otherwise both j and k have
their unique shared member in the same parity. Label that parity
odd. **Either ordering** of j,k is then available, and we will use
this freedom.

The possible unselected shared horizontals are hᵢ and hₖ′.
Their projection lines are A along pᵢ and C along Rpₖ. Choose the
unit vector of A along pᵢ and the sign on C giving positive dot
product D between the two unit vectors. Put

    b = cⱼ,    d = cₖ,    b+d = 1/2,    r = D² = 2b/(1−d).

Thus 0 < r < 1. The planar vector of eᵢ lies on A with coordinate
+1. The two odd vectors lie on C with coordinates ±Q. The vector
of R²eⱼ projects onto A with coordinate +1 and onto C with coordinate
+J. By the three identities above,

    Q² = (1−d)/d = 1/(1−r),
    J² = (1/2)/(b(1−d)) = (2−r)²/r.

The sign of J is positive because pⱼ and pᵢ have opposite projections
along Rpₖ, and the half-turn reverses pⱼ.

If only A is needed, the projected odd coordinates have squared
magnitude D²Q² = 2b/d ≥ 2 by the ordering. The original odd vectors
are opposite with magnitude Q>1. Each has dot product of magnitude
QJ>1 with the planar vector of R²eⱼ. The other dot products are
checked on A, where +1 and ±DQ cannot conflict. This proves the
claim when the shared mates can be covered in opposite parities.

## Two projection lines

It remains to consider the case allowing either ordering. After the
initial projections all vectors are on A or C. Any conflict with
the initial vector of R²eⱼ would be detected using its projection
onto the other vector's line. We may therefore start with +1 on A
and +J,+Q,−Q on C. Each change of line multiplies a coordinate by D.
A final dot product between different lines contributes one more D.

A negative product must involve a descendant of −Q. When the positive
starting vector is on C, the total exponent of D is even. When it
is +1 on A, the exponent is odd. Thus a conflict would require
one of the following equalities, for some positive integer m.

    I     r^m = 1−r,
    II    r^(2m−1) (2−r)² = 1−r.

Indeed Q²D^(2m)=1 and QD^(2m−1)=1 both give type I, after squaring
the latter. JQD^(2m)=1 gives type II. The zero exponent in the
even cases is impossible since Q,J > 1.

Interchanging j,k sends r to T(r) = 4(1−r)/(4−3r). We show the
two orderings cannot both have such an equality. Start with the one
having r ≤ 2/3, since T is decreasing with fixed point 2/3.
Divide both equations by 1−r. Each left side increases strictly
with r and decreases strictly with m. For II use that
(2−r)²/(1−r) is increasing. Even at r=2/3 neither equation can
hold for m ≥ 3.

For each remaining root, the table gives a bracket in millionths
and, for the swapped parameter T(r), integers p for which the
divided left side is above 1 at p and below 1 at p+1.

| equation | m | lower | upper | p for I | p for II |
|---|---:|---:|---:|---:|---:|
| I | 1 | 499999 | 500001 | 7 | 4 |
| I | 2 | 618033 | 618034 | 3 | 3 |
| II | 1 | 245122 | 245123 | 33 | 18 |
| II | 2 | 590675 | 590676 | 4 | 3 |

All entries follow by rational substitution at the two endpoints,
checked by `python3 -B equality.py`. Thus if the first ordering
allows a conflict, the other cannot. This completes the colouring
and proves the theorem.
