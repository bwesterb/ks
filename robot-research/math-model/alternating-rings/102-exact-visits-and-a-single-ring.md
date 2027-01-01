# Exact visits and one alternating ring

Consider finitely many distinct real rays in dimension three,
covered by T required bases. Impose at most one selection per
perpendicular pair. Write r(x) for the number of required
bases on x. The following results are by hand.

**Theorem.** In an uncolourable family project towards any
generic pole p as in [051n](../connectivity/051n-winding-number.md).
One can cover the rays by directed cycles of perpendicular pairs
with total winding at most T−1, visiting each x **exactly r(x)
times**. The earlier theorem allowed extra visits.

In fact start with the T directed triangles of bases, each
making one positive turn. A **single exchange** saves a whole
turn. There are distinct rays x₁,…,xₖ and distinct rays
v₁,…,vₖ, with possible overlap between the lists, such that

* xᵢ → vᵢ is an arrow of a directed basis triangle,
* xᵢ₊₁ is perpendicular to vᵢ, using cyclic indices,
* replacing all xᵢ → vᵢ by xᵢ₊₁ → vᵢ saves at least 2π.

Here k ≥ 6, and the removed arrows come from **at least five
different bases**. For systems with at most 33 covered rays
there is an open set of poles where **every** such exchange has
k ≥ 7. A further inequality, (1) below, charges each direction
only once regardless of multiplicity.

## 1. Sweeping a circle with arbitrary endpoints

The argument works for a finite graph covered by a list of required
cliques of size at least two, each to be hit once by an
independent set. Put the vertices on a circle, with distinct
angles on adjacent vertices. Write αᵤ for the angle at u and
θ(u,v) in (0,2π) for the positive turn from u to v along an
edge. Go round each required clique in positive order. Call the
successive arrows old. Let P(v) be the set of old predecessors
of v and N(v) its graph neighbourhood.

Assign **any real number** f(u) to each vertex. Define

    A(v) = min over u in N(v) of θ(u,v) − f(u),
    B(v) = max over x in P(v) of θ(x,v) − f(x).

If the system is uncolourable, then for every f,

    Σ_v (B(v) − A(v)) ≥ 2π.                                      (1)

Here is a direct proof. Take at v the image modulo 2π of

    (a(v), b(v)) = (αᵥ − A(v), αᵥ + f(v)).

An interval with reversed endpoints is empty. For a neighbouring
pair u,v take compatible lifts with αᵥ = αᵤ + θ(u,v). Then

    b(u) ≤ a(v),             b(v) ≤ a(u) + 2π.

Consequently the projected intervals are disjoint, even if one
is empty. At any phase the intervals containing it select an
independent set.

For one required clique go round its angles in order, lifting
the last copy of the first vertex by 2π. The sequence of b
values ends 2π above its starting value, even if it went
backwards along some steps. A generic missed phase must be
crossed on an increasing step b(x) to b(v). Since v was not
selected, this phase lies between b(x) and a(v). For every
old arrow into v, all such gaps end at the **same a(v)**.
Together they lie in the image of

    [αᵥ − B(v), αᵥ − A(v)].

The union over v covers every generic phase, giving (1).
One may allow arbitrary signed f. In particular there is no
need to constrain the raw interval lengths to be nonnegative.

## 2. Extracting a single exchange

Make two copies of the vertex set. For every edge put in the
arc

    right(v) → left(y)     of cost  θ(y,v)     for y in N(v).

Also put in the arc

    left(x) → right(v)     of cost −θ(x,v)     for x in P(v).

If there is no negative directed cycle, add a source with
zero-cost arcs to all vertices and take shortest distances.
Writing f for the distances on the left, we have

    f(y) − f(x) ≤ θ(y,v) − θ(x,v)

for every displayed two-step path. This makes B(v) ≤ A(v)
at every vertex, contradicting (1).

A simple negative cycle now gives the two lists in the theorem.
Its cost is an integer multiple of 2π since consecutive angle
differences telescope modulo 2π. Each list separately has no
repetitions because the cycle is simple. Each old arrow on it
can be removed once. After replacement the in-degree and
out-degree of every vertex are unchanged, exactly the number
of required cliques containing it. Decomposing into directed
simple cycles gives the asserted cover.

This also gives a way to **find a colouring**. If the cycle
test fails to find a negative cycle at even one circle order,
use the distances and any phase off the endpoints. All the gaps
have length zero.

The result applies directly to the four-slot construction of
[051n §3](../connectivity/051n-winding-number.md#3-a-pole-in-the-system).
Use one required clique per group and one per untouched basis.
There are no repeated slots inside such a basis, since its rays
are pairwise perpendicular. The slot prescriptions in 051n
show that an independent set hitting these cliques would suffice.
The new cover can take **exactly 1+w(a)** visits at slot a.
The baseline here consists of one turn per group and one per
untouched basis.

## 3. What geometry adds

Orient each unit ray x toward p and take the azimuth of its
projection. Write hₓ = |p·x| and tₓ = hₓ/√(1−hₓ²). Assume no
zero heights. For perpendicular rays the projected cosine is
−tₓtᵥ. A positive turn on a perpendicular pair therefore lies
strictly between π/2 and 3π/2. Every old turn is **less than π**,
since the other two in the basis each exceed π/2. The smaller
turn of any perpendicular pair is π/2 + asin(tₓtᵥ).

Write Dᵢ for the old turn minus its replacement at vᵢ. Then

    Σ Dᵢ ≥ 2π,
    Dᵢ ≤ asin(t_{xᵢ} t_{vᵢ}) − asin(t_{xᵢ₊₁} t_{vᵢ}).

In particular a positive Dᵢ needs t_{xᵢ} > t_{xᵢ₊₁}. There is
at least one nonpositive step, and every positive step saves
strictly less than π/2. Hence k ≥ 6.

Within one required basis the three old turns have total excess
π/2 over three right angles. Every replacement uses strictly
more than a right angle. The total **positive** saving charged
to any one basis is thus less than π/2. This proves the five-base
assertion.

## 4. A quantitative cost for a short exchange

For a positive step let dᵢ = log(t_{xᵢ}/t_{xᵢ₊₁}). Then

    Dᵢ ≤ acos(exp(−dᵢ)).                                         (2)

Indeed asin(u)−asin(u exp(−dᵢ)) increases for 0 ≤ u ≤ 1 and
we may set u = 1. The right hand side of (2) is concave in dᵢ,
since its derivative is 1/√(exp(2dᵢ)−1).

If k = 6 there are five consecutive positive steps. By concavity,
for the largest and smallest t on the x list,

    2π ≤ 5 acos((t_min/t_max)^(1/5)),
    t_max/t_min ≥ sec(2π/5)^5 = (1+√5)^5 > 354.                 (3)

The same applies to the v list by reversing the circle and
interchanging the roles of the lists and reversing the arrows.

For a uniform pole the absolute scalar product with any fixed
ray is uniform on [0,1]. For at most 33 rays there exists an
open set of poles with

    2/99 < hₓ < 98/99      for every x.

Indeed the two excluded regions together have mass 3/99 for
each ray. At 33 rays the union bound is strict because two
equatorial bands intersect in positive area. The resulting
ratio t_max/t_min is at most

    (98/2) √((99²−4)/(99²−98²)) < 346.

This contradicts (3) and proves k ≥ 7 on this set of poles.
