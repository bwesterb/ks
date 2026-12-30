# Deleting one ray and one edge

Let G be the full perpendicularity graph of a **ray-critical** real
KS set in dimension three. That means it has no colouring but
deleting any ray leaves a colouring. All geometric bases are imposed.

* Through **41 rays**, deleting any vertex v leaves a connected graph.
* Through **31 rays**, the graph after deleting v is **bridgeless**.
  Thus even after deleting one further edge it is connected.
  In particular every perpendicular pair avoiding v is in a cycle
  avoiding v. These cycles need not be odd.
* In a **minimum-cardinality** system the first result also follows
  by a rotation, without any numerical bounds. This was already in
  [round 16](../../notebook/16-minimal-systems.md).
* Deleting v **and all its neighbours** is a separate question.
  There is a surviving induced odd cycle of length at least five
  by [052](../odd-holes/052-odd-holes-after-every-plane-cut.md).
  The possible size of a second component is bounded in
  [051b](051b-twenty-three-on-one-side.md).

Here is the argument using the **types** of the
[original paper](../../../paper/main.tex#L649).
A type on a boundary is the set of bit strings there which extend
to a colouring of the given side. We use four small type bounds,
all computer-assisted.

1. Forcing a zero takes at least 20 rays. See
   [round 32](../../notebook/32-forcing-a-zero.md).
   This also follows from [028](../active-rays/028-fifteen-active-rays.md)
   and the small cases below.
2. Forcing a one takes at least 23 by
   [037b](../prescribed/037b-forced-one.md).
3. Forbidding 00 on a specified pair takes at least 18.
   This is the two-zero argument of 037b. Try selecting the common
   perpendicular, adjoining it if absent and imposing only the
   original bases. On at most 17 rays, at most 15 are active.
   By 028 a contradiction requires all 15, with four distinct
   horizontal completions, leaving too little room.
4. Forbidding 10 on two distinct ordered rays takes at least 10.
   The small verification is below.

For completeness, item 1 can be recovered as follows. In a family
forcing v to zero there must be at least 15 active rays. At 15
one needs four distinct horizontal completions by 028. At 16
one needs five, as checked in 051b §1 using
[030](../active-extension/030-seventeen-nonorthogonal.md).
For the remaining case on at most 19 rays with at least 17 active,
there is at most one horizontal ray. If there are none then
setting v to one creates no conflict. If there is one, assign
that neighbour zero on deleting v, using item 2, and restore v at
one. This proof applies to a colourable family with the value of v
forced, which is all we need here.

## 1. Deleting a vertex

G is connected, since separate components colour independently.
If G−v disconnects, divide its components into two nonempty parts
and restore v to both. Call the two resulting subgraphs A and B.
Each is colourable by criticality. There are no constraints left
over, so their two nonempty 1-types at v must be disjoint.
One side forces v to zero and the other to one. Thus

    n = |A| + |B| − 1 ≥ 20 + 23 − 1 = 42.

For the rotation proof at minimum size, choose a neighbour of v
on either side, which exist by connectedness. Rotate one whole
side around v to identify the two neighbours. All previous
perpendicularities survive, so any colouring of the smaller image
would pull back to one of G. This proves the claim without any
small graph computations.

## 2. Deleting a further edge

Suppose xy is a bridge of G−v, and use the same two sides A,B,
now with the extra edge xy across them, x in A and y in B.
The only possible cross-base is vxy.

If vxy is a base, the two sides cannot both allow v = 1.
That choice would give x = y = 0 and solve the system. Suppose
A forces v = 0. Then |A| ≥ 20, so |B| ≤ 12. B allows y = 1
by item 1, automatically giving v = 0. A can be coloured with
x = 0 as well **unless it forces x = 1**. In the latter case
|A| ≥ 23, and B can be coloured with v = y = 0 by item 3.
Either choice colours the system.

In the other case xy only excludes 11. If both sides allow v = 0,
then each must forbid 00 on its boundary pair, since x = 0 or y = 0
suffices to combine the choices. This needs

    |A| + |B| ≥ 18 + 18 > n + 1.

Otherwise say A forces v = 1. Then |A| ≥ 23, so |B| ≤ 9.
Item 4 permits v = 1 and y = 0 there. Again we can combine the
colourings, a contradiction.

## 3. Checking short implications

Run `python3 -B implications.py` with a C++20 compiler. The
[checker](implications.py) uses the square-free graph generator of
[047](../interior/047-twelve-interior-rays.md). No real graph can
have even a non-induced four-cycle, since two distinct rays have
just one common perpendicular. If an implication on distinct rays
occurs on at most nine vertices, delete vertices of degree zero or
one until minimum degree two. Such vertices occur in no base
and can be restored at zero. If the consequent is deleted, choose
the antecedent one by item 1. If the antecedent is deleted, its
only possible neighbour and the consequent can be assigned zero
by items 2 and 3. These arguments also handle the case of both
terminals of low degree.

For each remaining graph enumerate the independent sets hitting
every triangle. For each vertex intersect those sets which contain
it. A further vertex in their intersection is a forbidden 10.
The counts include disconnected graphs.

| Vertices | Square-free graphs of minimum degree two or more | Ordered implications |
|---:|---:|---:|
| 3 | 1 | 0 |
| 4 | 0 | 0 |
| 5 | 2 | 0 |
| 6 | 4 | 0 |
| 7 | 10 | 0 |
| 8 | 30 | 0 |
| 9 | 116 | 0 |
| 10 | 546 | 1 |

The last row is a control. The proof does not need embeddability
of the ten-vertex graph.

## 4. What this does and does not allow

Connectivity through 31 after deleting one vertex and one edge is
weaker than 3-vertex-connectivity. The latter is reported through
30 in the [research overview](../../writeup/README.md#smaller-results),
using a much larger computation. The proof here also works at 31.
For propagating squared cosines one needs just the first assertion,
as explained in [049e](../fields/049e-one-row.md).
