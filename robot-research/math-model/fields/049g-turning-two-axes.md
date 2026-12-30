# How much of the field is visible in the projected interiors?

Let v,a,b be **any base** of a ray-critical real KS system X.
Write R for the rays off all three coordinate planes of this
base. Project just the members of R onto the plane perpendicular
to v. Let K be the field generated over ℚ by **squared cosines
between these projected directions**. There is no need to measure
their angles with either axis.

As in [049e](049e-one-row.md) write Pᵥ for the corresponding
projection field using every ray other than v and F for the full
three-dimensional field of squared cosines. Use all geometric
edges. Write d for degrees. Then

1. **If R is connected and contains an odd cycle, [F:K] ≤ 2.**
   In fact F = K if any active ray outside R has two neighbours
   in R. Active means distinct from v and nonperpendicular to v.
   The only exception to this last sufficient condition is when
   all active rays outside R occur in pairs of degree three,
   completing bases through a or b.
2. **At minimum cardinality, without assumptions on R,**

       [Pᵥ:K] ≤ 2s,         s = d(a)+d(b)−4.                         (1)

   By 049e this gives [F:K] ≤ 2ᵏ s, where k counts components
   after deleting v and its neighbours. In particular any
   transcendence in F already occurs among the projected
   interiors of **each** pointed base.

The proof of (1) turns a and b together. The original angles
must satisfy a nontrivial polynomial identity arising from an
even closed walk. If all the identities were trivial there
would be a motion ending in a collision. This is a relative
algebraic restriction, with coefficients in the other measured
angles. It does not show that F is a number field.

## 1. Reducing the unknown projection to a single angle

Use v as vertical. Let C be the active rays outside R.
Their horizontal projections are along a or b, so each has
exactly one horizontal neighbour, b or a respectively. Thus
|C| = s. The active edges within C are a matching, since
two rays there with perpendicular projections cannot be
orthogonal and there is only one possible mate in a fixed
vertical plane. Every member of C has degree at least three,
hence at least one neighbour in R. Every horizontal ray other
than a,b has a neighbour in R too. It has at most two other
neighbours, v and its horizontal mate. Thus the directions of
these other horizontals are recovered as perpendiculars to
projections of R.

We give planar coordinates in which known inner products are in
K, following 049e. Choose a projected direction in R as the
first unit axis and its perpendicular as the second. There
are interiors by [047](../interior/047-twelve-interior-rays.md).
If some projected interior has finite nonzero slope τ, use it
as reference. Otherwise take τ = 1. Put D = τ² ∈ K. Work in
coordinates relative to the first axis and **τ times** the second,
so the inner product has matrix diag(1,D). Then each projected
interior has a representative wₓ in K². For finite slope t in
ordinary orthonormal coordinates use (1,t/τ), since the squared
cosines give t² and 2tτ by expansion of (1+tτ)². A vertical
line in this chart has representative (0,1).

The directions of a,b are now represented by

    A(T) = (1,T),       B(T) = (−DT,1)

at a finite real value T = T₀, since neither axis is parallel
or perpendicular to the chosen projected interior. For x in C
let wₓ be the appropriate one of these two vectors. Thus

    K ⊆ Pᵥ ⊆ K(T₀).                                                (2)

Use the active representatives wₓ+hₓv. On an active edge xy,

    hₓ hᵧ = −⟨wₓ,wᵧ⟩ ≠ 0,                                        (3)

with the indicated planar inner product.

## 2. When R contains an odd cycle

Suppose first R is connected and contains an odd cycle, which
may be a triangle. By alternating the products (3) on the cycle
we know one hₓ² in K. Along edges we then recover all hᵧ² and
every pair product hᵧh_z within R. More generally the ratio
hᵧ/h_z is available whenever y,z in R are joined by an even
walk in R.

If x in C has two such neighbours y,z, then

    ⟨wₓ, wᵧ − (hᵧ/h_z) w_z⟩ = 0.

The second vector is nonzero, since otherwise the original
rays y,z would coincide. This linear equation determines T₀
over K. The active graph is connected, since every member of
C touches R. Thus 049e gives F = Pᵥ = K.

Otherwise each x in C has exactly one neighbour in R in addition
to its horizontal neighbour. The degree condition gives one mate
x′ in C, and both x,x′ have degree three. Their planar vectors
coincide, say W(T). Let y,z be their neighbours in R. Eliminating
the two new heights in (3) gives

    ⟨W(T), wᵧ⟩ ⟨W(T), w_z⟩ + ⟨W(T),W(T)⟩ hᵧ h_z = 0.             (4)

This quadratic is nontrivial. Its homogeneous version evaluated
at a direction perpendicular to wᵧ gives a nonzero second term.
Thus [F:K] ≤ 2 by (2) and active connectivity.


## 3. An even-walk equation at minimum cardinality

Now drop both assumptions on R. For each active edge e = xy
put f_e(T) = −⟨wₓ,wᵧ⟩. This has degree at most the number of its
ends in C. By the triangle restoration argument of
[051b](../connectivity/051b-twenty-three-on-one-side.md) every
active component contains a triangle.

In each component take a spanning tree and one extra edge
making an odd cycle. For example start with a triangle, grow
a tree from it, and count the triangle's third edge as the
extra edge. Call this spanning subgraph U. The equations

    lₓ + lᵧ = b_e       for e in U

have a unique real solution for any right-hand sides b. In the
homogeneous kernel successive values alternate sign and the odd
cycle makes them zero. The system is square.

Each active edge outside U gives an even closed walk in U plus
this edge. If the cycle using the tree path is even, take that
cycle. Otherwise the two fundamental odd cycles either share
a nonempty path, or meet in one point, or are disjoint. In the
first case take their symmetric difference, an even cycle. In
the other cases traverse both odd cycles once and the path
between them in both directions, allowing a path of length zero.
In every case the new edge occurs exactly once. Each vertex
occurs at most twice in cyclic order.

By (3), on such a walk the products of the f_e at odd and even
steps agree at T₀. Each product has degree at most 2s. Indeed
each visit to a vertex of C contributes one incidence to each
parity. We show that **some difference of products is a nonzero
polynomial**. This will give (1).

Suppose all are identities. Rotate a,b together about v and
rotate all the projected directions in C with them. Leave the
other horizontal directions and projections fixed. These
identities hold at every angle. To pass through the point at
infinity in the T chart use continuously varying **unit** planar
representatives. Rescaling any vertex multiplies the two products
by the same factor. Continuity covers the omitted angle.

Continue until the first zero of a planar dot product on a
crossing edge from C to R. Such edges exist by §1, and all
other active edge products stay nonzero. Up to that moment
choose the original height signs for these continuous planar
representatives. The signs in (3) still agree. For the magnitudes
solve the equations on U with b_e = log |f_e|, using the unit
representatives, and set |hₓ| = exp(lₓ). This solves every
remaining edge equation too, since its walk uses it exactly once
and the other factors are nonzero. All old horizontal contacts
are preserved by construction.

At the first zero, the product of two heights tends to zero.
Along a subsequence one of them tends to zero. At that edge
the two planar projections have become perpendicular and the
one from C has direction a or b in the rotated frame. Thus
**both limiting projections** are along rotated axes. The
endpoint whose height tends to zero coincides as a ray with
one of those two horizontal labels. All rays have simultaneous
subsequential limits by compactness, even if some heights are
unbounded. Every old perpendicularity survives. A colouring
of the smaller image would pull back to one of X, contradicting
minimum cardinality. This proves (1).

## 4. A graph test on existing inputs

The test in §2 only uses the graph. The optional
[checker](projection.cpp) reads graph6 of order at most 62.
It counts frames for which R is connected and nonbipartite,
then tests whether some x in C has two neighbours in R,
separately for the three poles. These are sufficient conditions.

    c++ -O3 -std=c++20 projection.cpp -o /tmp/project-ks
    gzip -cd ../../data/order28/candidates.g6.gz | /tmp/project-ks
    /tmp/project-ks < ../../experiments/interval-test/real.g6

| Input | Graphs | Frames | Connected R | Connected and odd R | At least one frame passing for all three poles, by graph |
|---|---:|---:|---:|---:|---:|
| [Order 28](../../data/order28/candidates.g6.gz) | 153991 | 2705890 | 2679444 | 2679444 | 153991 |
| [Real controls](../../experiments/interval-test/real.g6) | 50 | 992 | 897 | 896 | 50 |

In both rows, every frame with connected nonbipartite R passes
for at least one pole. The test only asserts field recovery
**if** the specified graph has a placement as in the theorem.
The argument for (1) is independent of these measurements.
