Lean proofs about the structure of a system
===========================================

Lean 4 / Mathlib proofs, written by an AI model, of theorems that were first
proved by hand in [rounds 20 to 38](../IDEAS.md#the-notebook).  What was learned:
[round 31](../notebook/31-hand-proofs-in-lean.md),
[round 34](../notebook/34-more-proofs-in-lean.md),
[round 35](../notebook/35-taking-over.md),
[round 36](../notebook/36-the-cap-rule.md), [round 37](../notebook/37-squeezing.md) and
[round 38](../notebook/38-all-angles-at-once.md).  The last sixty-nine folders of the table are theorems of a second AI model
([math-model](../math-model/README.md), [round 41](../notebook/41-thirteen-structures-left.md)).

![Six drawings, one for each of the first six folders](../writeup/img/six-theorems.svg)

![Five drawings, one for each of the next five folders](../writeup/img/five-theorems.svg)

![`TakeOver/`: a ray takes over the 1 from a ray of its own base](../writeup/img/take-over.svg)

![`Polygon/`: three polygons round the rays of a base leave little room for a failure](../writeup/img/blame-polygons.svg)

![`CapRule/`: the circle of a ray must be covered by the regions where a base fails](../writeup/img/cap-rule.svg)

![`Mates/`: the polygon of a ray is larger if two neighbours are at a right angle](../writeup/img/two-mates.svg)

![`Interval/`: twelve steps show that ray 0 is near ray 5](../writeup/img/near-far.svg)

![`YuOh/`: four rays with six short conflicts are the diagonals of a cube](../writeup/img/four-conflicts.svg)

| folder | what is proved |
|--------|----------------|
| `ThreeSquares/` | three squared cosines round a base add up to at most 1; when a base fits on three rays; the path rule; from certificates: the 1622 candidates of orders 25 to 27 and 15 graphs with 11 bases are not embeddable, not even with complex rays |
| `Exchange/` | the number of loose bases; exchanging parts of two colourings; linked gaps |
| `BowTies/` | right angles between bases and bow-ties; when loose bases can stop the rest; rays that are always 0 or 1 |
| `Balance/` | a base that stops a balanced colouring; the system that results; how many right angles rigidity needs |
| `StarBases/` | bases through one ray need at least seven others; no ray in five of 11 bases on 29 rays |
| `Fields/` | odd primes give colourings; the second position; rational systems; the parity theorem; the system on 36 rays moves |
| `Cutting/` | without its own bases a ray is always 0; no colouring exactly if the three rays of a base are forced to 0; what a needed loose base does for its neighbours |
| `PatternRule/` | the pattern rule; three areas on the sphere; 55 graphs that have no rays in space, not even with coinciding rays |
| `OneMistake/` | colourings with one mistake and how it moves; islands; repair recipes as weights |
| `ThreeLoose/` | the score lemma; 14 to 43 extra right angles for 11 bases on 29 rays with exactly three loose ones |
| `FourGraphs/` | four graphs on 16 to 18 rays that are not embeddable |
| `TakeOver/` | the take-over theorem for any graph and any order, its shares on the sphere, also for groups of bases; the bound from colourings with one mistake |
| `Polygon/` | the largest share of directions at which a base fails, by the numbers of its neighbours; exact for two at every ray |
| `CapRule/` | the cap rule: one inequality for every ray; two exact numbers; the 31 candidates on 25 rays have no rays in space |
| `Mates/` | two neighbours at a right angle make the polygon larger; 3T + E ≥ n + 33, so at least 29 extra right angles for three loose bases and four bow-ties |
| `Interval/` | squared cosines: the sum over a base, four in a row, at most 1/9 and 1/5 after two and three forced moves; a checker for three halves, and with it 217 graphs with 11 bases on 29 rays that are not embeddable; a second proof of rule 1' (five untouched bases) |
| `Linear/` | rings of five: a linear rule for squared cosines, a checker for sums of linear rules, and with it all 494 graphs of round 38 are not embeddable |
| `SharedWinner/` | at least 32 extra right angles for 11 bases in bow-ties and loose bases; for any number of bases, 1 ≤ 0.0132312 E + 0.05362104 T with E extra right angles and T bases ([math-model 011](../math-model/twelve-bases/011-bowtie-bound.md)) |
| `TwoChoices/` | two choices per base: with 11 bases and no colouring the least squared cosines with any direction add up to more than 0.0563; a budget of angles for a forced 0 ([003](../math-model/odd-walks/003-two-choices.md), [009](../math-model/odd-projections/009-turn-budget.md)) |
| `Pentagon/` | which five squared cosines a ring of five can have, and all linear rules for them; two rings with a common pair; three graphs that pass the older rules are not embeddable ([001](../math-model/pentagon-loss/001-pentagon-loss.md), [005](../math-model/pentagon-cuts/005-pentagon-convex-hull.md), [008](../math-model/whole-graphs/008-whole-graph-cuts.md), [010b](../math-model/overlap/010b-strong-overlap.md)) |
| `NoFourfold/` | no ray in four of 11 bases on at least 29 rays ([019](../math-model/four-bases/019-no-four.md)) |
| `FlatBudget/` | every ray in at most two bases: 311048 E + 231628 W + 158840 w ≥ 10⁷; 11 bases in which every ray has at most two neighbours that count need 32 rays ([013](../math-model/flat/013-flat-pair-budget.md), [015](../math-model/stability/015-winner-stability.md)) |
| `YuOh/` | four rays, pairwise at a right angle or kept apart by six further rays, are the diagonals of a cube, with the nine other rays of Yu and Oh; a test on four rays, and with it 218 of the 232 graphs with 11 bases are not embeddable ([016](../math-model/yu-oh/016-virtual-cliques.md)) |
| `Partial/` | three linked rings of five; which directions a partial choice blocks, if a forced 0 needs 20 rays; a test with square classes ([014](../math-model/pentagon-networks/014-three-pentagons.md), [012](../math-model/nine-bases/012-blocked-span.md), [018](../math-model/outside-literature/018-geodetic-splitting.md)) |
| `StrictOrder/` | squared cosines with one ray grow along arrows, so a closed walk of arrows makes a graph not embeddable, over ℝ and ℂ: 227 of the 232 graphs with 11 bases; bases that force a 0 with at most one of them untouched are at least ten ([004](../math-model/review/004-research-map.md), [006](../math-model/forcing/006-one-untouched.md)) |
| `Independent/` | touched bases without right angles between their free rays: with at most two untouched bases no 0 is forced; the sharp number in the cap rule; no ring of five extra right angles if there are 11 bases and every ray has at most two neighbours that count ([007](../math-model/forcing-extension/007-independent-pairs.md), [002](../math-model/cap-bound/002-sharp-cap-bound.md), [001](../math-model/pentagon-loss/001-pentagon-loss.md)) |
| `EndPrices/` | every ray in at most two bases: at most 40, 39, 38, 36 extra right angles for 11 to 14 bases on 29 rays, and 44, 43, 42, 40 on 30 rays; three loose bases and four bow-ties: 32 to 38 ([021](../math-model/transversals/021-matching-extra-ends.md)) |
| `CapCircles/` | six bases never force a 0; if seven do, at least three of them are untouched; so a ray lies in at most T − 7 of T bases, without the hypothesis about 20 rays ([025](../math-model/cap-cover/025-affine-cap-test.md)) |
| `FlatFits/` | which flat arrangements fit in space: four small patterns of bases do not; of the 486 listed arrangements of 11 to 13 bases on 29 rays all but one fit; at most four loose bases with 13 bases on 29 rays ([022](../math-model/loose/022-flat-realizations.md)) |
| `TwoStars/` | 11 bases on 29 rays, two rays in three bases each and in none together: at least 36 extra right angles, and only three cases remain ([020](../math-model/threefold/020-two-stars.md)) |
| `TwoStarsOut/` | those three cases are impossible: such a system always has a colouring ([023](../math-model/incidences/023-two-stars-impossible.md)) |
| `JoinedStars/` | the same if a base contains both rays; so in 11 bases on at least 29 rays without a colouring **at most one ray lies in three bases, and none in more** ([023b](../math-model/incidences/023b-joined-stars-impossible.md)) |
| `BowtieWings/` | 11 bases in bow-ties and loose bases, with r ≥ 2 shared rays that have at most two extra neighbours and none with more than four: at least 29 + 2r extra right angles ([017](../math-model/flat-eleven/017-bowtie-wings.md)) |
| `FifteenActive/` | the smallest contradiction once one direction is set to 1: the example with 15 other rays, that it has only one placement in space, and that it never occurs in a system.  If the enumeration is right, every ray of a system on n rays has at most n − 17 right angles ([028](../math-model/active-rays/028-fifteen-active-rays.md), [028b](../math-model/active-audit/028b-context-search-and-rigidity.md)) |
| `AtMost37/` | three loose bases and four bow-ties: at most 37 extra right angles, by counting alone ([026b](../math-model/flat-winners/026b-no-38.md)) |
| `SeventeenActive/` | a system containing that example with 15 rays has at least five more rays not at a right angle to the direction; if the enumerations with 15 and 16 rays are right, every ray of a system on n rays has at most n − 18 right angles, and a forced 0 needs 20 rays ([030](../math-model/active-extension/030-seventeen-nonorthogonal.md), [030b](../math-model/active-extension/030b-extending-the-fifteen.md)) |
| `SevenStarts/` | in a ray-critical system on at most 30 rays, any base and at most seven further rays, none with a zero coordinate in that base, give all rays by repeated common perpendiculars ([034](../math-model/skeleton-general/034-seven-starting-rays.md)) |
| `SharedMate/` | on 29 rays with eleven bases and no colouring, a ray in three bases has a mate that lies in exactly two ([024](../math-model/single-centre/024-isolated-threefold.md)) |
| `WeightedWinners/` | four bow-ties and three loose bases have at least 34 right angles in no base; also five bow-ties and one loose base ([026](../math-model/flat-winners/026-weighted-conflicts.md), [026d](../math-model/flat-winners/026d-no-33.md)) |
| `EndpointCaps/` | on 29 rays with eleven bases, no ray in three, at most 39 right angles in no base, and at most 38 for some structures; a lower bound when the bases have different numbers of shared rays ([031](../math-model/flat-continuation/031-endpoint-capacities.md), [029b](../math-model/lower-extras/029b-unequal-bases.md)) |
| `FrameForest/` | with any base as axes, the side pairs of the other rays form a forest; a colouring test without the rays in the coordinate planes; at most n − 20 starting rays for some base, if no ray is in three ([033](../math-model/frame-skeleton/033-frame-forest.md), [033b](../math-model/frame-skeleton/033b-few-starting-rays.md)) |
| `NoFourTies/` | the sign test for any graph; four bow-ties and three loose bases always have a colouring, if a finite statement about graphs is right ([026g](../math-model/flat-winners/026g-no-four-bowties.md)) |
| `SixStarts/` | six further rays are enough where `SevenStarts/` has seven; if one ray besides a base is enough, every placement with complex numbers is a real one after a unitary map ([034b](../math-model/skeleton-general/034b-six-starting-rays.md), [035](../math-model/one-generator/035-reconstructing-from-one-ray.md)) |
| `Islands/` | the largest share of the sphere where one given choice of ones fails at a single base; with eleven bases at least 33 such islands in at least 23 sectors ([038](../math-model/islands/038-sharp-island-area.md)) |
| `FiveStarts/` | with at most twelve bases five further rays are enough; a system of 36 rays in which eight of the nineteen bases need three ([034e](../math-model/skeleton-general/034e-five-starts-through-twelve-bases.md), first row of [034d](../math-model/skeleton-general/034d-forts-and-counterexamples.md)) |
| `SevenCaps/` | seven bases never force a ray to be 0, so eight are needed; in an uncolourable list of T bases every ray lies in at most T − 8 of them.  Whole proof in the kernel; about 19 minutes to build ([025b](../math-model/cap-cover/025b-seven-cannot-cover.md)) |
| `SharedDegree/` | in an uncolourable list of bases on at most 29 rays some shared ray has degree at least five; on 30 and 31 rays this uses the ten-base theorem, proved in `TenRequired/` [036](../math-model/frame-average/036-ten-bases-always-colour.md) ([041](../math-model/matching/041-shared-rays.md)) |
| `Turns/` | a sharp inequality for the nine squared cosines between two bases, and what it says about two right angles in a row: good angles use up pairs of bases that do not touch ([040](../math-model/turn-count/040-turns-between-bases.md)) |
| `OverlapIslands/` | with eleven bases there are at least 34 islands, and on at most 29 rays exactly one base fails on more than 69.3% of the sphere, in at least 29 sectors; also numbers for 10, 12 and 13 bases ([039](../math-model/islands/039-harmonic-overlap.md)) |
| `CentreDegrees/` | four bow-ties and three loose bases: which degrees the four shared rays can have ([026e](../math-model/flat-winners/026e-centres.md)); and that this arrangement is impossible if the finite search of [026g](../math-model/flat-winners/026g-no-four-bowties.md) is right, assuming exactly what its programs check |
| `TenRequired/` | **at most ten bases always have a colouring**, in which every direction of space gets a value, so a Kochen-Specker system has at least eleven bases; no hypothesis, no search, any number of rays ([036](../math-model/frame-average/036-ten-bases-always-colour.md)); `Plug` completes `SharedDegree/` for 30 and 31 rays |
| `RigidCorner/` | three bow-ties joined as tightly as possible: with three extra right angles between each two the fifteen rays are unique, with r³ + r = 1; the forms with one free angle when one of them is missing ([042b](../math-model/three-bowties/042b-rigid-corner.md), with one exceptional position added) |
| `FiveUntouched/` | on at most 30 rays **every ray leaves at least five bases untouched** (no ray of such a base is at a right angle to it); false on 31 rays, by Conway and Kochen; and what four untouched bases force, for any number of rays ([024b](../math-model/single-centre/024b-four-untouched.md), [024c](../math-model/single-centre/024c-conway-kochen-rigidity.md) without its uniqueness on 31 rays, [024d](../math-model/single-centre/024d-five-untouched.md)); about half an hour to build |
| `ThreeBowTies/` | five loose bases and three separate bow-ties on 30 rays, with no other base: at least **33 right angles in no base**, 66 in all ([042](../math-model/three-bowties/042-thirty-rays.md)) |
| `OneException/` | lists of bases without a colouring on at most 30 rays: if every ray is in at most two bases and the graph of bases has no odd cycle, **two shared rays have degree at least five**; what the one remaining exception looks like, on exactly 30 rays ([041b](../math-model/matching/041b-one-exceptional-ray.md)) |
| `TwoWinners/` | order the rays in any way and let every base be won by its highest ray: there is no colouring **exactly when** every order gives two disjoint bases with winners at a right angle; at least 33 pairs of disjoint bases are joined by a right angle; the constant in the estimate is the best possible ([044](../math-model/winner-contact/044-simultaneous-winners.md), without its last section) |
| `AtMost36/` | eleven bases on 29 rays, every ray in at most two: the seven patterns are all there are, and **at most 38 right angles lie in no base, without any search**; at most 37 and 36 follow from finite searches, assumed by name (`Runs38`, `Runs37`) ([031c](../math-model/flat-continuation/031c-bases-and-ends.md), [031f](../math-model/flat-continuation/031f-at-most-36.md)) |
| `FourStarts/` | a smallest system with exactly 11 bases on 29 or 30 rays: **any base and at most four more rays** give all the others, one common perpendicular at a time; false without "smallest" ([034f](../math-model/skeleton-general/034f-four-starts-at-eleven-bases.md)) |
| `TwoAverages/` | two averages over the sphere together: with eleven bases on at least 29 rays, or any number of bases without an odd cycle, **at least 35 pairs of disjoint bases are joined by a right angle**; without the cycle condition the argument fails for the bases of Conway and Kochen ([045](../math-model/threshold/045-two-averages.md)) |
| `OddCycles/` | **at least 35 pairs of disjoint bases are joined by a right angle** for T bases on n rays with 3T − n at most 10, also with odd cycles: all systems with at most 13 bases on at least 29 rays; the directions that keep an odd ring of rays above 1/√3 lie within 19.48° of each other ([045b](../math-model/threshold/045b-odd-cycles.md)) |
| `TwoExtraEnds/` | a list of bases without a colouring on at most 30 rays has **two different right angles outside the bases that end at shared rays**; so a system on at most 30 rays has two shared rays of degree at least five, or one of degree at least six ([041e](../math-model/matching/041e-two-extra-ends.md); by a shorter route, which also covers a case the text leaves out: components of five and nine bases) |
| `PromotedCentres/` | four disjoint bow-ties and three loose bases on 29 rays without a colouring have **at least 35 right angles in no base**, by averages and without a list of graphs ([043](../math-model/winner-promotion/043-promoting-the-centres.md)) |
| `SharedOnce/` | flat lists without a colouring: **at least 35 joined pairs of bases** with 3T − n at most 13 on at most 31 rays, so for flat systems with at most 14 bases on 29 to 31 rays; at least 36 if no ring has an odd number of bases, on at most 30 rays ([045c](../math-model/threshold/045c-counting-shared-rays-once.md), sections 1 to 5) |
| `ReflectedRepairs/` | a loser may choose again with the direction mirrored: a sharper average for flat lists without a colouring, and for critical ones; for two graphs of 13 and 14 bases on 29 rays it gives at least 24 and 19 right angles in no base ([046](../math-model/winner-backup/046-reflected-repairs.md); the rest of its table is not included) |
| `CosineField/` | in **any base of any real KS system** all coordinate ratios lie in the field of squared cosines with two square roots added; the squared cosines fix the system up to rotation and reflection ([049b](../math-model/fields/049b-the-field-of-squared-cosines.md), sections 1 to 4 and the last paragraph of 5) |
| `CriticalFields/` | KS systems in which no ray can be left out: their fields of squared cosines are **exactly the finitely generated real fields**, one graph on 50 rays serves every real number field, and the system of 36 rays moves with the same 79 right angles ([049c](../math-model/fields/049c-arbitrary-fields-and-a-motion.md)) |
| `OneGenerator/` | all coordinates 0 or ± powers of one number t: there is a finite KS system **exactly when tᵃ + tᵇ = 1 with a, b both even or both odd**; in a totally real field only the powers of 2 and √2 remain ([049](../math-model/fields/049-one-multiplicative-generator.md), without the two ways of recognising such systems) |
| `SinksCandidates/` | smallest systems with no ray in more than two bases: **at least 24, 19, 13 right angles in no base** for 12, 13, 14 bases on 29 rays, and 26, 21, 15 on 30 rays ([046b](../math-model/winner-backup/046b-sinks-and-candidates.md), without the pattern table of its section 4) |
| `TurnsHarmonic/` | eleven bases, no ray in more than two of them, every shared ray joined to at most one other shared ray: **at least 34, 34, 33 right angles in no base** on 29 rays if 0, 1, 2 bases have two shared rays ([040b](../math-model/turn-count/040b-turns-and-the-fourth-harmonic.md)) |
| `FiveLoose/` | two rays at most 45° apart can both be 1 together with a colouring of any four separate bases without them (60° for three bases); an uncolourable list on at most 30 rays without a ring of an odd number of bases has **two shared rays with at least five right angles each** ([041c](../math-model/matching/041c-simultaneous-omissions.md), [041d](../math-model/matching/041d-five-loose-bases.md)); two cases are search trees checked in the kernel, about 14 minutes |
| `EighteenActive/` | under the hypotheses `Enumeration`, `OnlyOne16` and a list of 57 graphs with 17 rays: a system has at least 18 rays not at a right angle to any given direction (nor on it), so every ray of a system on n rays has at most n − 19 right angles ([030c](../math-model/active-extension/030c-eighteen-nonorthogonal.md), [034c](../math-model/skeleton-general/034c-nonflat-frames.md)).  The last step needs tables of 34 MB that [a script](EighteenActive/tables/README.md) makes; then `lake build WithTables` |
| `ForcedOne/` | a graph in which some ray is always 1 has **at least 23 rays**, if the enumerations with 15, 16 and 17 rays are right; 21 with only the first, 22 with the first two ([037b](../math-model/prescribed/037b-forced-one.md)) |
| `OneCut/` | in a system where no ray can be left out: through 41 rays it stays connected when a ray is deleted, and through **31 rays** also when one more right angle is deleted, if a forced 0 needs 20 rays and a forced 1 needs 23.  For a smallest system the first part needs no hypothesis ([051](../math-model/connectivity/051-cuts-and-types.md)) |
| `TangentTurns/` | 11 bases, no ray in three of them, and no shared ray with two shared mates: at least **36, 35 or 34** extra right angles on 29 rays if 0, 1 or 2 bases contain two shared rays, and 35 or 34 on 30 rays if 0 or 1 do.  No hypothesis left ([040c](../math-model/turn-count/040c-tangent-turns.md)) |
| `OddHoles/` | an odd hole is a ring of 5, 7, 9, … right angles without shortcuts.  In every KS system with at most 30 rays (or at most 30 bases, or no ray in three bases) **one survives when all rays in any plane are deleted**, and also when a ray and all its neighbours are.  At least 9 in all, counted by the largest number of bases at a ray.  No hypothesis for these; larger systems assume the strong perfect graph theorem, and the bound 11 Lévy's isoperimetric inequality ([052](../math-model/odd-holes/052-odd-holes-after-every-plane-cut.md)) |
| `LocalAngles/` | when the angles within the neighbourhoods of the rays determine the field of all angles; for groups joined by rings of length 5, 6 and 7 they do, and a system on 50 rays shows that they need not ([049f](../math-model/fields/049f-local-squared-cosines.md)) |
| `TwoZeros/` | **exactly 20 rays** are needed to prevent two given rays from both being 0: the example on 20 without any hypothesis, the lower bound if the searches with 15, 16 and 17 rays are right.  A forced 0 on 20 rays is possible in only one way ([051c](../math-model/connectivity/051c-sharp-two-zeros.md)) |
| `HighMultiplicity/` | a ray that lies in r ≥ 3 bases costs extra right angles.  With L the sum of r − 2 over these rays: at least L + 28, 24, 18, 13 on 29 rays with 11, 12, 13, 14 bases, and L + 30, 25, 20, 15 on 30 rays, when no ray can be left out.  No hypothesis left ([046g](../math-model/winner-backup/046g-extra-pairs-with-high-rays.md)) |
| `TwelveInterior/` | in every Kochen-Specker system, for any three axes at right angles, **at least twelve rays** are not at a right angle to any of the axes.  So the three rays of a base have at most n − 9 right angles together.  No hypothesis left; the search is done by the solver that comes with Lean, and the kernel checks every step ([047](../math-model/interior/047-twelve-interior-rays.md)) |
| `SixCycles/` | 14 bases, every ray in at most two bases, no ray can be left out: at least **14 extra right angles** on 29 rays and **16** on 30.  With 29 rays and four or more loose bases, the other ten bases are joined in one of **four ways**.  No hypothesis left; no such system is known ([046c](../math-model/winner-backup/046c-six-cycle-savings.md)) |
| `ThreeOnAPlane/` | when can a system demand "at least one of these rays in a plane is 1", with nothing superfluous in the demand?  With at most 20 rays only for two, three or four rays in the plane, and that takes **20, 20 and 19 rays**; for three rays the angles need √5.  Forcing a ray to 0 takes 21 rays with whole coordinates.  The examples have no hypothesis; the lower bounds hold if the searches with 15, 16 and 17 rays are right ([053](../math-model/plane-types/053-coplanar-clauses.md), [051e](../math-model/connectivity/051e-integer-forced-zero.md)) |
| `EqualProducts/` | choose three axes at right angles.  If for every two rays off the coordinate planes and at a right angle two of the three products of their coordinates have the same size, then a Kochen-Specker system has **at least 31 rays**; with 31 it is the one of Conway and Kochen, and with 32 it contains it.  The 33 rays of Peres show that 32 cannot become 33.  No hypothesis left ([050](../math-model/powers/050-powers-of-two.md)) |
| `OddCycleMean/` | take any odd ring of right angles and a random direction p: the smallest squared cosine of p with a ray of the ring is on average at most 1/3 − 2(1 − 1/√3)/π = 0.0643, the value for three rays at right angles.  So in a system of at most 30 rays the odd holes, each counted as often as its busiest ray has bases, add up to **at least 16**; and there are at least **8 odd holes** if every ray is in at most two bases.  No hypothesis left ([052c](../math-model/odd-holes/052c-basis-maximises-the-odd-cycle-mean.md)) |
| `ThreeExtraEnds/` | an uncolourable list of bases on at most 30 rays; an *extra end* is a right angle outside the bases, seen from a ray that lies in two bases.  **One such ray with at most two extra ends isn't enough** ([041g](../math-model/matching/041g-one-exceptional-edge.md)): proved without hypotheses.  And there are at least three extra ends, or exactly two that are the two ends of one right angle ([041f](../math-model/matching/041f-two-exceptional-edges.md)): under **three named hypotheses** about lists that fall apart into pieces, `SameNines`, `SameSingles` and `SoleBoundary` |
| `NineRequired/` | **eight bases never force a ray to 0**: any list of at most eight bases that miss a ray v has a choice of one ray per base, no two at a right angle, that leaves v at 0.  So in an uncolourable list of T bases every ray is in at most T − 9 of them, and with **eleven bases every ray is in at most two**.  No hypothesis left; the tables of angles and the sign patterns are checked by the kernel ([027b](../math-model/zero-arcs/027b-eight-contexts.md), [027c](../math-model/zero-arcs/027c-nine-required.md)) |
| `SevenApart/` | for at most m = 5, 6, 7 bases and any direction v there is a choice of one ray per base, no two at a right angle, whose members all have squared cosine more than 37/400, 1/20, 1/33 with v.  So in an uncolourable list, two rays that are missed together by at most seven bases are **more than 20 degrees apart**: with eleven bases any two rays that lie in two bases each.  No hypothesis left ([027e](../math-model/zero-arcs/027e-propagating-margins.md)) |

Read the `Statement.lean` files for the definitions and `Structure.lean` for a list
of main theorems with the axioms they use; the `Examples.lean` files have controls.

**What it does not prove.**

 * That the lists of candidates are complete, so no bound on the number of rays.
 * The computed table with the largest share per base.  `Mates/` proves one as good if every ray has at least two neighbours that count, weaker for one.
 * The certified computation of 31 extra right angles ([`../experiments/bow-ties/`](../experiments/bow-ties/README.md)); `SharedWinner/` proves 32 without it.
 * The interval test of round 38 as a whole: only its ingredients for at most three forced moves are here.
 * That a forced 0 needs 20 rays: a hypothesis in `ThreeLoose/` and in one part of `Partial/`.
 * That 98 cores are all cores with at most 13 shared rays: a hypothesis of the full classification in `FlatFits/`.
   Counted twice outside Lean, by the author and by us with nauty's `geng`: the same 98.
 * That a contradiction with one direction set to 1 needs at least 15 other rays, not at a right angle to it, and that
   15 only occurs in one graph: the hypothesis `Enumeration` in `FifteenActive/`, for the limit n − 17 only.  The author
   has two programs for it; we ran the second one.  It also gives that a forced 0 needs 19 rays.
 * The same with 16 rays: one graph, if no ray can be left out.  The hypothesis `OnlyOne16` in `SeventeenActive/`.  The
   author has two programs for it; we ran the first.  Together the two hypotheses give that a forced 0 needs 20 rays, which
   `ThreeLoose/` and `Partial/` assume.
 * The same with 17 rays: 57 graphs.  The hypothesis `Search17` in `EighteenActive/`, and `PrescribedAt17` in `ForcedOne/`
   for a ray with a prescribed value.
 * That every graph of this shape with at most 37 right angles in no base has a colouring, a strict cycle or a sign
   contradiction: the hypothesis `FiniteCheck` in `NoFourTies/`.  It says more than the author's programs check: they
   also use bounds from areas on the sphere to skip graphs.  So this hypothesis is open.
 * Hilbert reciprocity.  `parity`, `twin_or_dyadic` and `system_twin_or_dyadic` in
   `Fields/` have it as a hypothesis, `HilbertReciprocity F`; over Q it is not needed.

No `sorry`, no added axiom, no `native_decide`.

Build: Lean `v4.34.0`, Mathlib `v4.34.0`; `lake exe cache get && lake build`.
It uses [../lean-rules](../lean-rules/README.md) and
[../lean-ten-bases](../lean-ten-bases/README.md).
