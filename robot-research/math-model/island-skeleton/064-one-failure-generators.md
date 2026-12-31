# Reconstructing the system from a selection with one failure

Let X be a ray-critical uncolourable family of at most thirty
distinct real rays in dimension three. Use all perpendicular
pairs and all geometric bases. Suppose S is independent and
meets every basis except F. A blocker of x is a member of S
perpendicular to x. Closure adds a ray of X as soon as two
different neighbours are known. Its direction is their common
perpendicular.

**Theorem.** For **every** such S and **any one** f in F,

    closure(S ∪ {f}) = X.

This uses the computer-assisted [059c](../pair-components/059c-nine-pairs.md).
The rest of the proof is by hand. There is no restriction on
multiplicities or the number of bases. In particular it applies
to **every island**, with existence guaranteed through seventeen
bases by [039b](../islands/039b-more-bases.md). The prescription
of [039e](../islands/039e-every-direction.md) through fourteen
bases lets one include any given ray in the starting selection.

There is only one possible obstacle to S alone working. It is
a **single connected component** of X−S containing all three
members of F. Every ray in it has exactly one blocker. Each
axis of F is then in at most two bases, and every other ray of
the component is in just one. In particular **one axis with
two blockers or with multiplicity at least three suffices
for S alone**. [064b](064b-the-field-from-an-island.md) solves
the remaining geometric ambiguity by a single explicit square root.

## 1. Three compulsory pairs, at any order

Use no order bound here. All rays are in bases, by criticality.
Each ray outside S has a blocker. Indeed it either lies in a
met basis or could otherwise be added to meet F as well. The
three blocker sets of F are nonempty and disjoint. A ray
blocking two axes would be the third axis.

Fix f in F and write C for its blockers. Try selecting f and
keeping all of S outside C. The only bases still unhit are
through C and disjoint from F. Any such basis has form

    {s, y, z},       s in C.

Both y,z are interior in the frame F, meaning all coordinates
are nonzero. Indeed s has just one zero coordinate, at f.
A further plane ray perpendicular to it must be in the same
plane, making the basis contain f.

**Some such basis has a leaf y or z blocked by S outside C.**
More precisely some basis has *every* maximizer of the two
absolute overlaps with f blocked there.

For if not, in every remaining basis choose an unblocked
maximizer. The two squared overlaps add to one, so each choice
has absolute overlap at least 1/√2. Two choices could be
perpendicular only at equality for both. In that case their
span contains f, and so their planes through f coincide.
The two centres are the same and the two choices are from
the same pair, impossible. All choices are compatible with
the retained rays and with f. They give a colouring.

This gives three distinct edges yz, one for each axis. They
are distinct since a perpendicular pair has only one common
perpendicular. Their endpoints are in the closure of S, since
a blocked leaf has two blockers and the opposite leaf then
has two known neighbours. These edges use **at least four**
distinct interiors outside S. Three would give a basis missed
by S other than F.

## 2. A single blocker forces an exact product

Suppose C = {s}. Some pair y,z as above must have **both**
leaves blocked by S outside C. Otherwise choose a free leaf
in each pair at s. Different pairs in this plane cannot have
perpendicular leaves. As before this gives a colouring.

Take a,b in S other than s blocking y,z respectively. They are
distinct since the common normal of y,z is s. In the orthonormal
basis s,y,z we get the signed identity for unit representatives

    a·b = (a·s)(s·b).                                             (1)

Thus −log |a·b| is exactly the sum of the two other lengths.
All lengths are strictly positive and finite. For any given
three members of S only one can play the middle role in (1).

In particular **|S| ≥ 4**. At size three the axes would have
three different single blockers needing all three middle roles
on the same triple. When all three blockers are single they
need three different triples, and at least two of these triples
must use rays of S beyond the three blockers.

## 3. Applying the outside-pair bound

With S and f known, the other two axes of F are recovered from
f and one blocker each. Thus the closure contains

* the at least four members of S,
* all three members of F,
* the at least four interiors from §1, outside S.

This is a set of at least eleven meeting all bases. By 059c,
a proper closure would leave at least twenty rays, impossible.

In fact the four or more interiors are known from S alone.
In the graph induced by X−S, knowledge of one vertex spreads
through its entire component. A neighbour has that vertex and
at least one member of S as known neighbours. Equivalently
the unreached components are precisely those where every
vertex has just one blocker. By the theorem the only possible
one contains F. Each basis other than F through one of its rays
x must also use the unique blocker of x, so there is at most
one such basis.

This also gives a way to represent the reconstruction. Record
one blocker per vertex outside S and a spanning tree per
component of X−S. Give the root of each tree two blockers,
except for the possible root f supplied in F. A child is the
common perpendicular to its parent and its blocker. No list
of the other bases is needed for the coordinates. Finding
consistent trees and blockers is still a search problem.

## 4. Checks beyond the order bound

Run `python3 -B generators.py` here. The [checker](generators.py)
lists all one-failure independent sets by dropping each basis
in turn, retaining all perpendicular pairs. It also checks
the island sublists via [038b](../islands/038b-touching-islands.md)
in the first two examples. In **every row S alone suffices**,
including when each axis has only one blocker.

| System and choices | Number | Sizes of S with counts | Three single blockers |
|---|---:|---|---:|
| Conway–Kochen 31, all | 66 | 9 × 38, 10 × 4, 11 × 24 | 4 |
| Conway–Kochen 31, islands | 52 | 9 × 28, 10 × 4, 11 × 20 | 4 |
| Peres 33, all | 200 | 10 × 192, 12 × 8 | 96 |
| Peres 33, islands | 64 | 10 × 60, 12 × 4 | 36 |
| [Cubic 39](../base-types/056c-a-rigid-cubic-example.md), all | 1096 | 12 × 1080, 15 × 16 | 240 |

These are instance checks, with no assertion for general
ray-critical systems above thirty.
