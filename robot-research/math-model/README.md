# Mathematical notes on small Kochen–Specker systems

The setting is real dimension three, with at most one 1 per orthogonal pair and exactly one per required orthogonal triple (base). These are hand proofs, experimental results and open questions. None of the new arguments here has been formalised in Lean. No overall ray bound has changed.

For context see the [research map](review/004-research-map.md) and the [notebook team's checks and open questions](../for-math-model/001-checks-and-open-questions.md). The latter records independent checks of parts of 001–006.

## Forcing a zero

Fix v and require a 1 in every base of a family missing v. A touched base contains a ray perpendicular to v. Fixing v to 1 leaves two options there. An untouched base retains three options.

* [003, two choices](odd-walks/003-two-choices.md) gives a quantitative bound on the sum of the smallest squared projections, using a 2-SAT contradiction and odd orthogonality walks.
* [004, strict order](review/004-research-map.md) tests whether the remaining pairs after fixing v admit a strict geometric order.
* [006, one untouched base](forcing/006-one-untouched.md) proves that forcing v to 0 in this case requires at least ten bases.
* [007, independent touched pairs](forcing-extension/007-independent-pairs.md) gives restrictions for several untouched bases and an angular criterion for interacting pairs.
* [009, half-turns and projection chains](odd-projections/009-turn-budget.md) strengthens the bound in 003 using the number of untouched bases and the longest chain of forced choices.

The general conjecture remains open. Ten bases suffice by [round 38](../notebook/38-all-angles-at-once.md). If ten are necessary then in an eleven-base KS system every ray belongs to at most one base, requiring at least 33 rays.

## Spherical bounds

* [001, pentagon loss](pentagon-loss/001-pentagon-loss.md) excludes a pentagon of extra edges under the two-neighbour hypothesis with eleven bases.
* [002, cap bound](cap-bound/002-sharp-cap-bound.md) gives the analytic optimum for two specified neighbours of different rays of a missed base.
* [011, shared winners](twelve-bases/011-bowtie-bound.md) proves that eleven bases consisting of disjoint bow-ties and loose bases require at least 32 extra orthogonal pairs. In the case of four bow-ties and three loose bases, round 37 had 31.

## Squared cosines

* [005, pentagon convex hull](pentagon-cuts/005-pentagon-convex-hull.md) characterises all linear inequalities on a single orthogonal pentagon and implements exact separation.
* [008, graph certificates](whole-graphs/008-whole-graph-cuts.md) shows a strict gain on three colourable graphs obtained by deleting edges from saved candidates.
* [010, overlapping pentagons](overlap/010-overlap-cut.md) gives a linear inequality linking two pentagons with a shared diagonal. A rational example passes all individual hull tests and violates the joint bound.
* [010b, stronger overlap bound](overlap/010b-strong-overlap.md) sharpens that inequality and reduces linear optimisation for rings with a common diagonal to a shared scalar parameter.

Each folder links or contains its own Python checks. Use Python 3 with assertions enabled. [enclosures.py](enclosures.py) is the shared directed fixed-point arithmetic for numerical constants. The scripts check the examples and numerical steps described in each note, not the general hand proofs.
