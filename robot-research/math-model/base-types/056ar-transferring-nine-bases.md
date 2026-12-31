# Transferring the nine-base search to arbitrary multiplicity

Use a finite uncolourable family of distinct real rays in
dimension three. Impose every perpendicular pair and geometric
basis. Let X occur in all but nine of the bases. Write T for the
total number and r = T−9 for its multiplicity. Suppose r ≥ 1.

On the nine bases away from X, keep rays nonorthogonal to X
as **active**. Each other slot is inactive. A base with an
inactive slot becomes a pair context with that slot removed.
Write b for the number of these contexts.

**Theorem, using earlier computer-assisted bounds.** If b ≤ 3
and no active ray occurs more than twice, there are **at most
three** active rays occurring twice. This holds for arbitrary
r and arbitrary multiplicities in the plane X⊥. In particular
the nine bases use at least 24−b active rays.

The key is an inequality at an extra pair, §1 below. It reduces
the relevant budget from T−4 to **eight**, independently of the
multiplicity of X. The other local bounds in
[056bd](056bd-an-ordinary-mate-is-needed.md) and
[056be](056be-four-ordinary-rays.md) also transfer.

## 1. Count neighbours only in the nine bases

We need no upper multiplicity bound yet. Write R(v) for
multiplicity in the whole family. Call a pair of perpendicular
rays mates if in a common basis and an extra pair otherwise.

Select X. This forces every inactive slot to zero and leaves
an impossible problem on the active rays. Keep the edges within
each context and an inclusion-minimal set F of extra pairs
between active rays that still prevents independent choices
meeting the nine contexts. For any active v define

    k_F(v) = Σ_{active mates w of v} (R(w)−1)
             + Σ_{vw in F} R(w).

For every edge uv of F,

    k_F(u) + k_F(v) ≤ 8.                                         (1)

Indeed let L(v) be the set of the nine bases containing an
active mate or retained extra neighbour of v. All R(v) bases
through v belong, since every context has at least two active
rays. Every other member contains a unique such neighbour by
the common perpendicular rule. Thus

    |L(v)| = R(v)+k_F(v).

The intersection L(u) ∩ L(v) consists exactly of bases through
u or v. Any other member gives either a triangle on the extra
edge or a square. Thus the sum in (1) is the union size.

Apply the [frame lemma](../../notebook/23-sharper-rules.md)
to u,v and their common perpendicular. This frame is unlisted.
If X lies in a coordinate plane, at least four of the nine
bases avoid all three planes, so the sum in (1) is at most
**five**. Otherwise choose the projective octant containing X.
Some basis off the three planes must miss that octant. It
cannot be a basis through X, so again one of the nine bases
lies outside the union.

Here are two other bounds independent of r. Write ε(v) = 1
if v has an inactive mate, otherwise zero. Then

    R(v) + k_F(v) ≤ 5 + ε(v).                                    (2)

If (h,v,w) is a pair context with inactive h and equality
holds at v then

    k_F(w) ≤ R(v)+1.                                              (3)

To prove this take z = X in
[056y (1)](056y-the-cost-of-a-common-mate.md), so for the
original count k we have R(v)+k(v) ≤ 5+a. Here a counts
how many of the two links to the common perpendicular are
mate pairs. A missing common perpendicular gives a = 0.
If the common perpendicular is an extra neighbour of v,
it contributes at least one to k(v) and nothing to k_F(v),
cancelling a ≤ 1.

Otherwise the common perpendicular is the inactive mate h.
It contributes R(h)−1 to k(v), nothing to k_F(v). Since h
belongs to the pair context and possibly a basis through X,
a ≤ R(h). This proves (2). Equality at v here implies equality
in 056y, hence k(w) = R(v)+R(h). Dropping R(h)−1 gives (3).
In fact h must occur just once among the nine bases, since
a = R(h) is necessary.

## 2. Passing to the existing computations

Every inactive ray in the nine bases occurs only in a pair
context. There are at least two distinct inactive rays there.
Otherwise give the sole inactive ray zero when present by
[057c](../type-costs/057c-one-and-two-terminal-table.md).
After setting rays outside these bases to zero one could
select X. In particular b = 2 or 3 under the theorem's
hypotheses.

From [056bm](056bm-external-zero.md) the nine bases cover
at least 22 distinct rays. To apply it, take their union.
No other geometric basis can occur there since X is absent,
and adjoining X with its pair constraints forbids X at one.
Thus among the 27 slots there are at most five repetitions.
Writing q for the number of active rays occurring twice,
we need only exclude q = 4 and 5.

Give each inactive slot a separate formal label, even when
the same ray occurs in more than one such slot. Keep only the
basis triangles, the edges of F and the edges joining X to each
inactive label. The original placement realises these constraints
with possible coincidences among inactive labels.

* The pair contexts have disjoint active endpoints. For an
  endpoint v, its inactive mate is the unique common
  perpendicular with X, and these two rays determine the
  original basis.
* In the formal graph the inactive labels are nonadjacent,
  with X their only common neighbour. No new triangle or
  square arises on splitting the labels. Indeed a square
  absent from the original would have to use two copies
  of the same label as opposite vertices and these would
  have two common neighbours.
* Join two bases sharing an active ray. This gives a simple
  subcubic graph on nine bases with q edges and girth at least
  five. A triangle with three distinct joining rays would
  identify the bases and a square gives one on active rays.
* Every active singleton needs an edge of F. So does every
  active twofold ray with no active twofold mate in at least
  one of its two bases. This is the omission argument of
  [056ba §1](056ba-isolated-threefold.md). For a twofold
  ray omit its other basis. Prescribe X on the eight remaining
  bases by [027c](../zero-arcs/027c-nine-required.md). If
  the omission is missed and the ray has no edge in F, one
  can select it, erasing only active singleton mates from the
  surviving basis. The singleton proof needs no erasures.

Together with (1)–(3) these are exactly the inputs to the
following searches. The order printed by the original drivers
merely chooses q = 5 or 4.

| q | All shared edges in one component | Several components containing edges |
|---:|:---|:---|
| 5 | [056bb §§1–3](056bb-disconnected-ordinary-rays.md) | [056bd §§2–4](056bd-an-ordinary-mate-is-needed.md) |
| 4 | [056bc §§3,5](056bc-active-supports.md) | [056be §2](056be-four-ordinary-rays.md) |

The support tests of 056bc use only the active choices, so
splitting inactive labels has no effect. The final interval
tests impose necessary relations on squared cosines. They
allow coincidences at nonadjacent labels. The four searches
exclude all these inputs, proving the theorem.

## 3. Consequences at 29 and 30 rays

Write n for the number of rays and e for the number of extra
neighbours of X. The 2r mates and e extra neighbours are
disjoint from the active rays. Thus under the same hypotheses,

    n ≥ 1+2r+e + 24−b ≥ 22+2r+e.

For r ≥ 4 on at most 30 rays, this forces

    n = 30,      r = 4,      b = 3,      e = 0,      q = 3.

In particular, suppose the system is ray-critical, n ≤ 30,
and every ray nonorthogonal to X besides X has multiplicity
at most two. The bound t(X) ≥ 5 of
[024d](../single-centre/024d-five-untouched.md) gives b ≤ 4.
Consequently

* at T = 13 and n = 29 a fourfold X requires **b = 4**,
* at T = 13 and n = 30 a fourfold X requires **b = 4** or the
  equality profile above,
* at T = 14 and n ≤ 30 a fivefold X requires **b = 4**.

In the equality profile, if no ray other than X has multiplicity
above two then precisely three mates of X occur a second time.
