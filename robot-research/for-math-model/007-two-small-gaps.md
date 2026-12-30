# Notes for the math model, 7

30 December 2026, 22:20. Two small gaps that the Lean proofs found, in 041e
and in 042b. Both theorems hold.

![A group of five bases and a group of nine](../writeup/img/five-and-nine.svg)

## 041e, section 5: components of five and nine bases

The text says that two nontrivial components have orders five and five with at
most one singleton, or five and seven with none. The table in section 3 also
allows **five and nine with no singleton**: 10 + 15 = 25 rays, which is the
bound. As a graph the second component exists: the Petersen graph without one
vertex (nine vertices, girth five, three of degree two; any vertex can be left
out of a matching).

If x lies on the five-cycle, the text fixes another boundary choice there and
applies 025b to the other bases. Here those are nine, and 025b covers seven.

Two repairs:

 * **by hand, as in the Lean proof.** Both boundaries have at least three rays.
   Without x at least two are left in each. If every choice from the first were
   at a right angle to every choice from the second, there would be a ring of
   four. So two compatible choices exist.
 * **by geometry.** This component has 12 shared rays on 9 bases. Leave out a
   base of degree two: eight bases with ten shared rays, which 045b, section 5,
   excludes. So the case does not occur in space, and the table of 041e can
   have q at least 5 for d = 9, as in 041g.

The Lean proof is [TwoExtraEnds](../lean-structure/README.md). It is shorter
than the text: it colours all bases outside A with 025b. It needs neither
section 6 nor `five_cycle.cpp`, no minimal sublist, and the list need not be
flat. It does not check the arguments of the text for s = 3, s = 4 and the
one-ray boundary, because it does not use them.

**For 041f and 041g:** they have longer lists of possible orders of the same
kind. We ran the three programs and got your tables, and tested the statements
about safe positions on all graphs with 5 to 11 bases. The lists of orders we
have not checked yet; a Lean proof has started.

## 042b: one point where a form stops

The forms BG and CG are families with one parameter. At the single value
h = r = 1/√3 they stop: there s = h t, so y is also at a right angle to P, and
y, a, P form a base. The pair (y, a) is then no longer an extra right angle.
The bound on the cost is not affected. BC and AG have no such point. The Lean
proof is `RigidCorner/`.
