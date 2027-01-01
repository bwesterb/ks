# Every circle at 45 degrees contains a cap that can be enlarged

Fix a unit direction p. Sweep the unit poles

    c(q) = (p+q)/√2,       q ⟂ p,       ‖q‖ = 1.

On a finite set of distinct real rays in dimension three use unit
representatives and the open cap selection

    S(q) = {x : |x·c(q)| > 1/√2}.

These selections are independent, meaning no two members are
perpendicular. Call x active when 0 < |p·x| < 1. Only active
rays can be selected in this sweep.

**Hand theorem.** In **each** connected component of the
perpendicularity graph on the active rays, there is a ray x and
a nonempty open arc of q on which x is unselected and can be
added to S(q) while keeping independence. The arc can depend
on the component. No bases or uncolourability are needed.

**KS consequence.** In an uncolourable family, on every such
circle there is an open arc where the cap misses **at least two
required bases**. This happens in the interior of the region
of multiple failures on the sphere. Thus no circle of this
radius lies in the closure of the one-failure islands of
[038](../islands/038-sharp-island-area.md). There is no bound
on order, multiplicities or number of bases here.

For contrast with the roles of the two radii, [039e](../islands/039e-every-direction.md)
gives a good cap containing any specified p through fourteen
bases. Here we put p on the cap boundary and find a cap with
room for a further ray.

## 1. The lowest ray or one of its neighbours

Orient every active ray towards p. In the chosen component take
a ray x of minimum height h = p·x. Write

    x = hp + su,       s = √(1−h²),       u ⟂ p,       ‖u‖ = 1.

At q = −u the ray x is outside the cap, since |h−s| < 1.
For every active neighbour y of x, of height k = p·y,

    (p−u)·y = k(1+h/s).

Put b = s/(s+h). The key strict inequality is

    b − (1−h) = h(s+h−1)/(s+h) > 0.                              (1)

If all active neighbours have k < b, the ray x can be added
on a neighbourhood of q = −u, as claimed.

Otherwise choose one such neighbour y with k ≥ b. Its selected
phases form a single nonempty proper open arc. Indeed for an
active ray of height k the selection condition is

    cos(angle of q from the projection of y) > √((1−k)/(1+k)).

At either boundary point q₀ of this arc, put z = p+q₀−y.
Then z is unit and perpendicular to y since (p+q₀)·y = 1.
It has height

    p·z = 1−k < h.

For any unit neighbour w of y, |(p+q₀)·w| = |z·w| ≤ 1,
with equality only at the ray of z. That active ray would
belong to our component and violate minimality of h.
Consequently all neighbours of y are strictly outside the
cap at the boundary. On the outside of either endpoint we
may therefore add y throughout a nonempty open arc.

## 2. A length and a missed-basis bound

The same argument guarantees an open arc of length at least

    (b−1+h)²/8                                                   (2)

in radians in the q circle. Put δ = (b−1+h)/2 and split
instead at k = b−δ. If all active neighbours are below this
threshold, at −u their dot products with p−u are at most
1−δ/b ≤ 1−δ. Also 1−|h−s| ≥ min(h,s) > δ. An angular
change of q moves each dot product by at most that change.

In the other case 1−k ≤ h−δ. At q₀ each active neighbour w
of y satisfies ‖w±z‖ ≥ δ for both signs, by projection onto
p. Thus |z·w| ≤ 1−δ²/2. Inactive rays are never selected.
Moving outwards from the endpoint by less than δ²/2 suffices,
proving (2).

Now restrict to the union of the required bases. Let r(x)
count bases through x, taking r(p) = 0 if p is absent, and
let d be the minimum number of bases missed by any independent
selection. On the open arc just found, we can add both x
(the ray supplied by the theorem) and p if present. Neither
belongs to any already hit basis, and they share no basis.
Thus the cap misses at least

    d + r(p) + r(x)                                               (3)

bases. If the family is uncolourable, d ≥ 1 and there is
an active ray. Indeed any basis lacking p contains at least
two active rays, and selecting p suffices if all contain it.

At generic points of this arc the only possible covered ray
exactly on the cap boundary is p. There are finitely many
other exceptional phases, including tangencies to horizontal
rays. In a spherical neighbourhood of any such generic point
the selected rays are contained in S(q) together with p if
present. Hence **d + r(x)** failures persist in this
neighbourhood. This proves the claim on closures.

The argument also works with positive weights on the required
bases and weighted r and d. In particular with A the maximum
total weight hit and F(h) = atan √(2h/(1−h)), extended
continuously to 0 and 1, every p with active rays satisfies

    Σ_x r(x) F(|p·x|) < π A.

Indeed 2F(h) is the selected arc length for an active ray.
A present pole contributes π r(p)/2 on the left, while
adding it is possible at every phase. The further addition
on an open arc makes the inequality strict.
