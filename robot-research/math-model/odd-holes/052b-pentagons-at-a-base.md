# Pentagons at a base and a three-ray bound for all odd holes

Count every perpendicular pair and every orthogonal triple of n distinct
real rays in dimension three. Write m for the **total** number of
edges, T for the number of triples, E = m−3T and C₅ for the number of
unoriented pentagons. Each pentagon is automatically induced since a
chord gives a four-cycle. A colouring selects one ray per base and
no perpendicular pair.

* With **eleven bases**, an uncolourable family covered by the bases
  and of minimum degree at least three has **at least 22 pentagons
  on 29 rays, or 15 on 30 rays**. These hypotheses apply in
  particular to ray-critical KS families. The proof combines a count
  of pentagons through a base with earlier bounds on extra pairs.
* For **any** number of bases, a lower bound with no angular input is

      5 C₅ ≥ 14m + (15−n)T − 24n + M + 6L,                        (1)

  where M counts extra ends at shared rays and L counts occurrences
  of rays beyond their second. This uses just coverage and minimum
  degree three, and can be sharpened locally. For example on 29 rays
  the first three terms give 14(m−T)−696. They are positive once
  m ≥ T+50. The estimate alone need not force pentagons at m = 60.
* In the general **listed** setting of [052](052-odd-holes-after-every-plane-cut.md),
  the sum of maximum multiplicities over all odd holes is **at least
  13**. This follows from an integral on just three rays, checked by
  directed integer arithmetic. A separate condition on a transversal
  of the odd holes comes from completing a random independent set.

## 1. Counting around a triangle

The only graph hypothesis in §§1–2 is the absence of a four-cycle,
even one with chords, and we count all triangles. In the ray graph
this follows by uniqueness of the common perpendicular. At x let

    dₓ = degree,      rₓ = number of triangles through x,
    eₓ = dₓ−2rₓ,     sₓ = Σ_{y∼x} (dᵧ−1) − 2rₓ.

Thus e counts extra neighbours and s counts distinct vertices at
distance two. Indeed length-two paths without backtracking have
distinct endpoints and exactly 2rₓ of them end in the neighbourhood.

Fix a triangle B. Partition the other vertices into P, those with a
neighbour in B, and I, the rest. A member of P has just one neighbour
in B. Put D = Σ_{x∈B} dₓ. Then |P| = D−6 and |I| = n+3−D.

For z in I put k(z) = |N(z)∩P|. These neighbours lead to distinct
vertices of B by exclusion of four-cycles, so k ≤ 3. Each pair of them
makes a pentagon using one edge of B. Conversely, for a pentagon
using an edge xy of B, the vertex opposite xy is in I. A link from
that vertex to either x or y gives a chord, and a link to the third
member of B gives a four-cycle. No other edge of the pentagon can
belong to B. The number of pentagons through an edge of B is thus

    C(B) = Σ_{z∈I} binom(k(z),2).

An edge within P can only join two neighbours of the same x in B.
Such edges form a matching. A neighbour u in P of x therefore
contributes dᵤ−1−[xu lies in a triangle] edges to I. Summing gives

    K(B) = Σ_{z∈I} k(z)
         = Σ_{x∈B} (sₓ − Σ_{y∈B−{x}} (dᵧ−2))
         = Σ_{x∈B} sₓ − 2D + 12.

Using binom(k,2) = k−1+[k=0]+[k=3] gives an exact formula

    C(B) = 9−n + Σ_{x∈B} (sₓ−dₓ) + #{k=0} + #{k=3}.               (2)

In particular with just the degrees on B and its neighbours we
can already charge at least max(0,K(B)−|I|,2K(B)−3|I|) pentagons.
These are the three successive linear lower bounds on binom(k,2).

## 2. A lower bound in terms of degrees and multiplicities

Write P₅ = Σ_B C(B). A pentagon contributes the number of its
edges lying in triangles. Put hₓ = dₓ−4, aₓ = rₓ−1 and
Aₓ = Σ_{y∼x} aᵧ. Dropping the last two terms of (2) gives

    P₅ ≥ (9−n)T + Σₓ rₓ (Σ_{y∼x}(dᵧ−2) − 2rₓ)
       = 14m + (15−n)T − 24n
         + Σₓ [hₓ(hₓ−1+2aₓ+Aₓ) − 2aₓ(aₓ−1)].                   (3)

For the expansion use Σ hₓ = 2m−4n, Σ aₓ = 3T−n and
Σₓ rₓ Σ_{y∼x} hᵧ = Σₓ hₓ (dₓ+Aₓ).

Assume from now through §3 that every r ≥ 1 and every d ≥ 3.
A ray is private for r = 1 and shared for r ≥ 2. At a shared ray
write R = r−2 and let z count its shared mates in triangles.
Thus M = Σ_shared e and L = Σ_shared R. At this ray the bracket
in (3) is exactly

    e² + (6R+1)e + 6R² + (2R+e)A.

At a private ray the bracket can be negative only when d = 3, in
which case it is 2−A. Its extra neighbour if shared costs at most
R+1, charged to the corresponding extra end there. If both mates
are shared, the remaining cost is the sum of their R values. A
shared ray pays at most Rz for this. If just one mate is shared,
the remaining cost is at most (R−1)₊ there. A shared ray pays at
most 2r(R−1)₊ for these occurrences. Using A ≥ z at shared rays,

    P₅ ≥ 14m + (15−n)T − 24n
         + Σ_shared [e²+(5R+z)e+6R²+Rz−2r(R−1)₊].               (4)

This gives (1) since 6R²−2(R+2)(R−1)₊ ≥ 6R and P₅ ≤ 5C₅.

When all r ≤ 2 we can keep a little more. Write b for the number
of bases with exactly two shared rays. At a private ray of degree
three, 2−A is negative only when both mates and its extra neighbour
are shared. The loss is at most one per such base. Thus

    P₅ ≥ 14m + (15−n)T − 24n − b + Σ_shared e(e+z+1).           (5)

## 3. Eleven bases

By [027c](../zero-arcs/027c-nine-required.md), uncolourability forces
r ≤ 2. Thus the number of shared rays is 33−n, at most four here.
No pentagon has all five edges in triangles, since it would require
five shared vertices. One with four such edges has a path of three
successive shared vertices x,y,z in the graph joining shared mates.
This path is induced. Moreover x,y,z determine at most one such
pentagon. Its two remaining vertices are mates in the other bases
of x and z respectively. These bases must be disjoint, since if
they share a ray every perpendicular pair between them uses that
ray and creates a chord. Disjoint bases admit at most one
perpendicular pair across them. Two pairs would give either a
common perpendicular already in one of the bases, or a four-cycle.

The shared-mate graph on four vertices has at most two induced
three-vertex paths. With a triangle, the fourth vertex can touch
at most one of its members. Without a triangle, each degree is
at most two by r ≤ 2 and a four-cycle is excluded. On three
vertices the bound is one, and zero if they form a triangle.
Consequently

    P₅ ≤ 3C₅ + 2   on 29 rays,         P₅ ≤ 3C₅ + 1   on 30 rays.   (6)

We now use the extra pair estimates of
[040d](../turn-count/040d-multiple-centre-mates.md) and
[042c](../three-bowties/042c-marked-comparisons.md).

* On 29 rays E ≥ 31. For E ≥ 33 the first three terms of (4)
  already give 74 or more. At E = 31,32 the shared-mate graph is
  a triangle with a leaf, so b = 1 and the z values are 3,2,2,1.
* On 30 rays E ≥ 32. For E ≥ 34 the first three terms of (4)
  give at least 53. At E = 32,33 the graph is a triangle, so
  b = 0 and the z values are 2,2,2.

To treat these four small values use
[045c, inequality (2)](../threshold/045c-counting-shared-rays-once.md).
With W the number of shared-mate edges and p the number of private
rays, it gives

    10⁷ ≤ 311048(E+W) + 79420 J − 129284(2E−M−2p)₊,

where J sums over shared rays the minimum number of private mates
in either of the two bases. Here W,J,p are 4,1,25 or 3,0,27
respectively. The right side at M = 4 on 29 rays is 9931828 or
9984308. At M = 3 on 30 rays it is 9981692 or 10034172. On 30
rays with E = 33, M = 2 gives 9904888. Hence

| n | E | M at least | Σ e(e+z+1) at least | P₅ by (5) |
|---:|---:|---:|---:|---:|
| 29 | 31 | 5 | 21 | 66 |
| 29 | 32 | 5 | 21 | 80 |
| 30 | 32 | 4 | 18 | 43 |
| 30 | 33 | 3 | 12 | 51 |

The column before the last uses the cheapest M increments from
the sequences z+2,z+4,z+6,…, one sequence per shared ray. Use
(6), with no additive term for the triangle on 30 rays. This proves
the stated bounds of 22 and 15 pentagons.

## 4. The smallest projection on an odd cycle

For any orthogonal odd cycle of unit rays in three dimensions and
uniform p on the sphere we have

    𝔼_p min_{x∈C} (p·x)² ≤ 2/25.                                 (7)

This improves the bound (2−√2)/6 in
[052 §3](052-odd-holes-after-every-plane-cut.md).
Its proof here has a small numerical certificate. Choose any edge
X,Y of the cycle. Some ray Z of the cycle has both
|X·Z|,|Y·Z| ≤ 1/√2. Otherwise the two strict caps give a bipartition
since no two rays in the same cap are perpendicular. Orienting and
swapping the axes we have

    X·Y = 0,       0 ≤ b = Y·Z ≤ a = X·Z ≤ 1/√2.

It suffices to bound the mean of f(p) = min_{i=X,Y,Z} (p·i)².

### An exact formula for three rays

Let Δ = 1−a²−b², the determinant of their Gram matrix. For each
unordered pair i,j write k for the remaining ray and put

    r = i·j,      A = i·k,      B = j·k,      w = √(1−r²),
    d(ε,η) = 1+εr+η(A+εB),            ε,η ∈ {−1,1},
    H(ε) = 1 − (1/2) Σ_η d(ε,η) / √(d(ε,η)² + 2Δ/(1−εr)).

Then

    𝔼_p f(p) = 1/3 − (1/(3π)) Σ_{i,j pair} w (H(1)+H(−1)).       (8)

To see this, cut the unit ball by the planes where two squared
projections agree. On each piece f is quadratic with Laplacian
two. Integrate and apply the divergence theorem on the pieces.
Their total volume term is 8π/3. The outer sphere contributes
8π 𝔼 f since the radial derivative is 2f there.

On an interior wall p·i = ε p·j where the two tied projections
are minimal, the outward normal derivatives from the two pieces
sum to the norm of the gradient of (p·i)²−(p·j)². Other parts of
the wall contribute zero. Use coordinates s,t on the wall along
(i+εj)/√(2+2εr) and normal to span(i,j), choosing the sign of
the second axis suitably. The three projections are

    C s,    ε C s,    h s + β t,
    C = √((1+εr)/2),    h = (A+εB)/(2C),    β = √Δ/w.

The gradient norm is 2w|s|. The integral of |s| on the unit disk
is 4/3. Its fraction retained by |h s + β t| ≥ C|s| is H(ε).
Indeed the slope u = t/s under |s|-weighted area has density
1/(2(1+u²)^(3/2)), by substituting t = su and integrating s².
The excluded interval runs from (−C−h)/β to (C−h)/β. Substitution
into the primitive u/(2√(1+u²)) gives the formula above. At
Δ = 0 it holds by continuity. In that case |h| = C would identify
k with i or j as a ray, excluded by our inner product bounds.
Adding the wall contributions (8/3)wH(ε) gives (8).

### Directed check

Run the standard Python [checker](three_rays.py) with assertions
enabled.

    python3 -B three_rays.py
    boxes 105807 minimum dyadic side 8192 / 134217728

It bisects both coordinates on [0,1]², restricting to b ≤ a ≤ 1/√2.
Coordinates use integer units of 1/S, S = 2²⁷. The clipped upper
endpoint rounds 1/√2 upwards. At each pair, bound w downwards.
For the signed ratio d/√(d²+t) take the largest possible d from
the intervals, since the ratio is increasing in d. For positive
d use the smallest t by taking Δ low and 1−εr high. For negative
d take the opposite endpoints. The square of the absolute ratio
is rational at these bounds, so integer square roots and a sign
test round the ratio upwards in units of 1/U, U = 10¹¹. The
zero case allows the upper bound one if the determinant interval
touches zero.

Consequently total/(2US) in the program is a lower bound for
the sum in (8). Each accepted square certifies a value at least
(19/25)(355/113) > (19/25)π. This proves (7).

In an uncolourable family of **listed** bases write r for listed
multiplicity. By [052, inequality (3)](052-odd-holes-after-every-plane-cut.md)
the sum over all odd holes C of min_{x∈C} rₓ(p·x)² is at least one.
Applying (7) gives

    Σ_C max_{x∈C} rₓ ≥ 25/2,       hence at least 13.

In particular the number of odd holes is at least 13, 7, 5 or 4
for maximum multiplicity 1, 2, 3 or 4 respectively.

## 5. Contacts at an odd-hole transversal

In the same listed setting let S meet every odd hole. Use only
rays covered by the list. At a covered ray x let eₓ count its
perpendicular neighbours outside its listed bases, and at a
shared ray let zₓ count its shared mates in listed bases. Then

    Σ_{x∈S} [rₓ eₓ + (rₓ−1)zₓ] ≥ 9,                              (9)

where the second term is zero at private rays. If S consists
entirely of private rays then at least **nine distinct extra
pairs** touch S.

For a fixed direction p set wₓ = (p·x)². As in 052, G−S admits
a random independent set I with inclusion probabilities wₓ. Rank
I first, S next and all other rays last. Within S rank by increasing
independent exponential clocks of rates wₓ, independent of I.
Ignore directions with a zero projection since we will average.
Each base B has winner marginals wₓ. Indeed, a member of I wins
automatically, and the chance I misses B equals Σ_{s∈S∩B} wₛ.
In that case the first clock there is proportional in probability
to its rate.

By [044](../winner-contact/044-simultaneous-winners.md) some two
disjoint bases have perpendicular winners. At least one winning
endpoint lies in S, since I is independent. For a fixed extra
pair x,y the chance of such a conflict is at most the smaller
of the two endpoint bounds cₓwₓ,cᵧwᵧ, where cₓ = rₓ for x in S
and cₓ = 1 otherwise. For an endpoint in S use a union bound over
its bases, and elsewhere use membership in I. For a pair lying
in a listed base, that base cannot be one of the two disjoint
bases, so both endpoints must be shared, and cₓ = rₓ−1 suffices
for an endpoint in S.

Thus each pair costs at most max(cₓ,cᵧ) min(wₓ,wᵧ). Charge it
just once to an endpoint in S with the larger coefficient, possible
since every coefficient outside S is one. For perpendicular rays
the mean of min(wₓ,wᵧ) is (1−2/π)/3 by averaging the polar angle
in their plane and using mean squared planar radius 2/3. Eight
times this number is less than one. This proves (9) and the
distinct-pair assertion.
