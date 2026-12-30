# Two disjoint odd holes from a pentagon

Take n distinct real rays in dimension three covered by bases. Count all orthogonal
pairs and all T bases. Require one selection in each base and never
select perpendicular rays. Suppose the system is uncolourable.
An odd hole is an induced odd cycle of length at least five.

* At T = 11 **every pentagon has a disjoint odd hole**, for any n.
* At T = 12 and n ≥ 29, **if there is a pentagon then there are two
  vertex-disjoint odd holes, one a pentagon**. The second result
  uses a short [integer check](pentagon_transversal.py).
* On 29 and 30 rays in a ray-critical system with T = 11,
  [052b](052b-pentagons-at-a-base.md) gives at least 22 and 15
  pentagons respectively. The companion note [052e](052e-twelve-bases-force-a-pentagon.md) supplies the
  existence step for T = 12.

The new ingredient is a necessary inequality for each pentagon
meeting **every** odd hole. It applies for arbitrary n,T. The
word transversal below means such a pentagon.

## 1. Prescribing two ones

Number the rays of a pentagon C as x₀,…,x₄ in cyclic order,
reading indices modulo five. There is no chord since a chord
would give a four-cycle. If C is a transversal, the graph after
deleting C is perfect as in
[052 §1](052-odd-holes-after-every-plane-cut.md).
Thus, for any unit p, there is a random independent set I outside C
with membership probabilities wᵤ = (p·u)². All representatives are unit.

For any independent set J in C, try selecting J and the members
of I having no neighbour in J. For u in C−J let mᵤ count bases
through u disjoint from J. Let B be the set of vertices **outside**
C adjacent to J and occurring in a base disjoint from J. Then

    1 ≤ Σ_{u∈C−J} mᵤ wᵤ + Σ_{u∈B} wᵤ.                            (1)

Indeed a base disjoint from J is initially missed by I with probability
the sum of its weights on C. The proposed selection fails only if
some such base was missed or some member of B was in I. Use a union
bound. This counts an external blocker just once even if it is in
several bases.

Write rᵢ for the number of bases containing xᵢ. A ray is private if
it occurs once and shared if it occurs at least twice. For J = {xᵢ}
and p = xᵢ, all terms vanish except those for the two opposite rays
xᵢ₋₂,xᵢ₊₂. These are perpendicular, with weights summing to
strictly less than one. Otherwise xᵢ lies in their span and an
adjacent vertex of C is perpendicular to both, giving a chord.
Consequently **a transversal has no two adjacent rays both of
multiplicity at most one**.

Now take J = {xᵢ₋₁,xᵢ₊₁} and allow p to vary in their plane xᵢ⊥.
Set

    tᵢ = (xᵢ₋₁·xᵢ₊₁)²,        0 < tᵢ < 1.

Consider one endpoint x of J. Write y = xᵢ for the common
neighbour, and z for the other neighbour of x on C. For any
ray u perpendicular to x, its weight is

    wᵤ = (1−wₓ) (1−(y·u)²).

Indeed the component of p perpendicular to x is along x × y.
The term at y in (1) vanishes. The term for z uses m_z equal
to its multiplicity less one if xz is in a base, and its full
multiplicity otherwise. The outside blockers of the two endpoints
of J are disjoint by uniqueness of the common perpendicular.
Thus (1) takes the form

    1 ≤ K(x,y)(1−wₓ) + K(x′,y)(1−wₓ′),                           (2)

where x′ is the other endpoint of J and K(x,y) sums the factors
1−(y·u)² at the blockers of x, using multiplicity m_z at z.
All outside neighbours of x occurring in a base away from x
qualify, since none is a neighbour of x′.

Both coefficients in (2) exceed one, by taking p at the opposite
endpoint. In the plane of x,x′ the quadratic form on the right
is a sum of two rank-one forms with these coefficients and the
two unit directions perpendicular to x,x′ within the plane.
After subtracting the identity the determinant must be nonnegative.
Writing λ(K) = 1−1/K this says

    tᵢ ≤ λ(K(xᵢ₋₁,xᵢ)) λ(K(xᵢ₊₁,xᵢ)).                          (3)

An independent geometric identity will be important,

    tᵢ = (1−tᵢ₋₂)(1−tᵢ₊₂).                                         (4)

In a frame with first axes xᵢ₋₂,xᵢ₊₂, the rays xᵢ₋₁,xᵢ₊₁ are
respectively perpendicular to those axes. Their inner product
comes from their third coordinates alone.

## 2. Local counts

Let eᵢ be 1 if xᵢxᵢ₊₁ belongs to a base and 0 otherwise.
Set aᵢ = 1 if the base exists and its third ray is shared, and
aᵢ = 0 otherwise. Outside C a vertex has at most two neighbours
on C, necessarily consecutive if two. Indeed two nonconsecutive
vertices already have a common neighbour. Thus a vertex adjacent
to two vertices of C completes just that edge to a base.

Let Fᵢ consist of outside rays adjacent only to xᵢ among vertices
of C and occurring in a base away from xᵢ. Use

    fᵢ = |Fᵢ|,     sᵢ = aᵢ₋₁+aᵢ,
    bᵢ = (rᵢ₋₁−eᵢ₋₁) + (rᵢ₊₁−eᵢ),     κᵢ = bᵢ+sᵢ+fᵢ.

For K(xᵢ,y), call the edge to y near and the edge to the other
neighbour z far. Write m = r_z−e_far. Then

    K(xᵢ,y) = m(1−tᵢ) + a_near + a_far tᵢ
               + Σ_{u∈Fᵢ} (1−(y·u)²).                             (5)

The two a terms use the perpendicular mate of the near or far
neighbour in the plane xᵢ⊥. In particular K(xᵢ,y) ≤ κᵢ−(r_y−e_near),
so that κᵢ ≥ 2 + r_y−e_near.

Let kᵢ count bases avoiding xᵢ but containing a neighbour of xᵢ.
Each contains only one neighbour by the common perpendicular
property. Hence kᵢ ≥ κᵢ, since the outside neighbours in (5) may
occur in more than one such base. The
[triangle rules](../../notebook/22-colouring-rules.md) give

    κᵢ ≤ kᵢ ≤ T−rᵢ−4−[rᵢ≤2],
    kᵢ+kᵢ₊₁ ≤ T−4                         if eᵢ = 0.             (6)

For the second inequality, bases through either endpoint are
already counted at the other. Any further base touching both
neighbourhoods would produce a triangle or four-cycle through
the edge.

## 3. Eleven bases

There is a useful necessary inequality for the ten directional
values K at any transversal,

    Σ K ≥ 10 (3+√5)/2 > 26.                                      (7)

Multiply (4) around the cycle to obtain Π tᵢ/(1−tᵢ)² = 1.
For the two factors u,v on the right of (3) use
(1−uv)² ≥ (1−u²)(1−v²). By monotonicity,

    1 ≤ Π_K λ(K)/(1−λ(K)²) = Π_K K(K−1)/(2K−1).

The last function of K is increasing and concave on K > 1, as is
seen by writing it as (2K−1)/4 − 1/(4(2K−1)). The arithmetic and
geometric mean inequality followed by concavity gives (7).

At xᵢ put u = √tᵢ. For each ray in Fᵢ the two factors of (5)
sum to at most 1+u, by the eigenvalues of the sum of the two plane
projections. The two a terms together get a factor 1+u² ≤ 1+u.
Thus the two directional coefficients at this vertex sum to at most

    (1+u)(κᵢ−bᵢu).                                                 (8)

At T = 11 all multiplicities are at most two by
[027c](../zero-arcs/027c-nine-required.md). For a shared vertex
κ ≤ 4. With zero, one or two private neighbours on C we have
b ≥ 2,1,0 respectively. Maximising (8) on [0,1] gives upper bounds
4.5, 6, 8 respectively.

Each private vertex on C has two shared neighbours by §1. At
least one intervening edge lies outside the bases. Across that
edge κ at the private end is at least four and at the shared
end at least three, by the strict bound after (5). By (6) they
are exactly four and three. The private end has b ≥ 3 and so
contributes at most 49/12 by (8). Its shared neighbour on the
edge has b ≥ 1 and contributes at most four.

* With no private ray the total is at most 5·4.5.
* With one it is at most 2·4.5+6+4+49/12.
* With two, the shared vertex between them either has an edge
  to a private vertex outside the bases or both its incident
  cycle edges are in bases. In the first case the three shared
  contributions sum to at most 4+6+6. In the second case the two
  other shared vertices must each have an edge outside the bases,
  giving at most 8+4+4. Add at most 2·49/12 for the private rays.

Each total contradicts (7), so every pentagon has a disjoint hole.

## 4. Twelve bases

Here assume that C is a pentagon and **no pentagon has a
disjoint odd hole**. Consequently every pentagon is a transversal. This
extra hypothesis will be used to count the private rays in the Fᵢ.
We have rᵢ ≤ 3 by 027c. Put

    H = 3T−n−Σᵢ(rᵢ−1),      D = T−Σᵢ rᵢ + Σᵢ eᵢ,
    hᵢ = rᵢ−eᵢ₋₁−eᵢ.

There are at most H shared rays outside C, exactly D bases
disjoint from C and hᵢ bases meeting C only in xᵢ.

**Each base disjoint from C contains at most one private ray
from the union of the Fᵢ.** Indeed, if two were adjacent to the
same xᵢ, their base would contain xᵢ. If they were adjacent to
consecutive vertices of C we would have a four-cycle. Otherwise
joining their two neighbours by the length-two path along C
gives a pentagon with adjacent private rays. That pentagon has
a disjoint hole by §1.

Every private member of Fᵢ occurs in a base disjoint from C,
since it occurs away from xᵢ and is adjacent to no other member
of C. Thus

    Σ fᵢ + Σ aᵢ ≤ D + H.                                         (9)

There is another bound on the same count. For each i let lᵢ
be the upper bound in (6) on kᵢ, improved to the minimum also
with T−4−κⱼ for each neighbour xⱼ on a cycle edge outside the
bases. At most 2hᵢ members of Fᵢ lie in a base through xᵢ.
Each remaining shared member counts at least twice in kᵢ and
only once in κᵢ. It follows that

    Σ max(0, fᵢ−2hᵢ−(lᵢ−κᵢ)) ≤ D.                               (10)

The [checker](pentagon_transversal.py) takes n = 29 for the largest
possible H. It loops over the five r values, the five e indicators
and the five a indicators with a ≤ e. For each choice it loops
over integer κ in the ranges from §2. This determines f. Enforce
(6), (9), (10) and the elementary nonnegativity conditions.
It remains to show that (3) and (4) are incompatible.

Start with 0 ≤ tᵢ ≤ 1 and repeat the following steps eight times.

1. For each coefficient in (3) bound the sum over Fᵢ in (5) by
   fᵢ, and evaluate the affine expression at the more expensive
   endpoint of the current tᵢ interval. An upper bound of one or
   less is impossible. Otherwise (3) improves the upper bound on
   the corresponding diagonal.
2. Apply (4) with upper endpoints for a new lower bound, and
   lower endpoints for a new upper bound. Reject empty intervals.

Use units of 1/100000, rounding lower bounds down and upper
bounds up by integer division. Every row is rejected. Run with
standard Python and assertions enabled.

    python3 -B pentagon_transversal.py
    12 29 [(0, 16), (1, 340), (2, 3455), (3, 16680), (4, 22825), (5, 3526)]

Each pair gives the number of edges of C in bases and the number
of rows tested by interval propagation. Thus the existence of a
pentagon implies a disjoint pair of odd holes at T = 12 and n ≥ 29.
The argument in this section allows the first member of the pair
to be the auxiliary pentagon in the proof of (9).
