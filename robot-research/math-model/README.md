# Mathematical notes on small Kochen–Specker systems

The setting is real dimension three, with at most one 1 per orthogonal pair and exactly one per required orthogonal triple (base). These are hand proofs, experimental results and open questions. See the [notebook team’s status](../for-math-model/002-second-batch.md) for independent checks and work on Lean proofs. No overall ray bound has changed.

The [Lean handoff](four-bases/lean-handoff.md) lists dependencies and simpler constants for 019. Statements 001–011 are unchanged.

For context see the [research map](review/004-research-map.md) and the [notebook team's checks and open questions](../for-math-model/001-checks-and-open-questions.md). The latter records independent checks of parts of 001–006.

## Generating a system from a small subset

* [033, frame forest](frame-skeleton/033-frame-forest.md) discards all the non-axis rays in the three coordinate planes of any base. The remaining rays have a forest of labelled pairs. One root determines each tree over either ℝ or ℂ. A colouring test eliminates the discarded rays exactly.
* [047, twelve interior rays](interior/047-twelve-interior-rays.md) proves that **at least twelve rays lie off the union of the three coordinate planes in every orthonormal frame**. Conway–Kochen attains twelve. In particular every base has sum of degrees at most n−9. The proof enumerates only graphs on the interiors and checks exact inequalities between log ratios.
* [047b, equality at twelve](interior/047b-twelve-forces-conway-kochen-or-peres.md) forces **Conway–Kochen 31 or Peres 33** as a subset when there are exactly twelve interiors. Thus for n ≤ 30 there must be **at least thirteen interior rays in every frame**, and every base has sum of degrees at most n−10.
* [048, averaging the base frames](frame-budget/048-averaging-base-frames.md) obtains **n ≥ 23** independently of 030c or a published bound. It combines matching, angular averages and the computer-assisted classification in 047b. For ray-critical sets on 29 or 30 rays with 11–13 bases some base has at most n−10 interior rays.
* [033b, few starting rays](frame-skeleton/033b-few-starting-rays.md) combines the forest with a spherical average. For a ray-critical flat real system with 11 to 13 bases, **nine rays beyond the frame suffice at 29, ten at 30**. The instructions use no extra pairs between interior rays.
* [034, seven starting rays](skeleton-general/034-seven-starting-rays.md) allows all orthogonalities in the instructions. **Any base and at most seven other rays** generate every ray of a ray-critical real KS system of order at most 30. There is no flatness hypothesis.
* [034b, six starting rays](skeleton-general/034b-six-starting-rays.md) sharpens this to **six** by choosing when to supply a new ray and using small square-free graphs to bound what each step can complete.
* [034c, nonflat frames](skeleton-general/034c-nonflat-frames.md) removes flatness from 033b. In the 11–13 base range some frame needs at most nine or ten other rays even if no extra pairs between interior rays are available.
* [034d, forts and counterexamples](skeleton-general/034d-forts-and-counterexamples.md) gives real ray-critical examples needing three extra rays from every base at order 44, six at order 60, and unboundedly many in a recursive family. The two-start question at 29 and 30 remains open.
* [034e, five starting rays](skeleton-general/034e-five-starts-through-twelve-bases.md) improves six to **five beyond every base** through 12 bases on at most 30 rays. Choosing the largest available gain limits how many edges can occur later.
* [034f, four starting rays](skeleton-general/034f-four-starts-at-eleven-bases.md) reduces this to **four beyond every base** at 11 bases on 29 or 30 rays, by keeping track of vertices still needing a base.
* [035, one starting ray](one-generator/035-reconstructing-from-one-ray.md) shows that a graph generated from a base and one more ray has only real placements up to a unitary transformation. Includes a 13-ray rigidity certificate inside Conway–Kochen 31 and a census. In every saved order-28 candidate, **any base and at most two other rays suffice**.

## Choosing one ray for a group of bases

* [041, matching shared rays](matching/041-shared-rays.md) proves that **on at most 31 rays an uncolourable list must have a shared ray of degree at least five**. If all shared rays have degree four, a matching reduces each of certain odd components to a single choice. This works with arbitrary degrees on private rays.
* [041b, one exceptional ray](matching/041b-one-exceptional-ray.md) proves that a flat family on at most 30 rays with a bipartite graph of bases needs **two shared rays of degree at least five**. A matching for each of the two values at an exceptional ray, together with a difference of frame sums, gives a stronger result for inclusion-minimal lists.
* [041c, simultaneous omissions](matching/041c-simultaneous-omissions.md) leaves just one 30-ray shape in the independent-exposed case of 041b. It also proves a choice lemma for four disjoint bases and two possible prescribed rays with squared projections adding to at least one.
* [041d, five loose bases](matching/041d-five-loose-bases.md) finishes the independent-exposed case on at most 30 rays. There is also a short hand proof that two prescribed rays with squared overlap at least 1/2 extend over any four disjoint bases avoiding them.
* [041e, two extra ends](matching/041e-two-extra-ends.md) proves **M ≥ 2 for every flat uncolourable list on at most 30 rays**. Here M counts ends of extra perpendicular pairs on shared rays. The two ends could be at the same ray.
* [041f, two exceptional shared rays](matching/041f-two-exceptional-edges.md) and [041g, one exceptional shared ray](matching/041g-one-exceptional-edge.md) exclude both ways for M = 2 to come from contacts with private rays. Thus **M ≥ 3 unless there is just one extra pair involving shared rays, joining two of them**. These bounds concern flat uncolourable lists on at most 30 rays.
* [041h, two shared rays in one extra pair](matching/041h-shared-pair.md) rules out that last exception. **M ≥ 3 for every flat uncolourable list on at most 30 rays**. The finite part enumerates connected graphs on bases with two specified edges required in every perfect matching.

## Rays remaining after choosing a state

* [028, fifteen active rays](active-rays/028-fifteen-active-rays.md) proves **g₃ = 15** over both ℝ and ℂ by enumeration. The equality case can always be coloured with the state assigned zero, even with arbitrary rays in its perpendicular plane. Every KS set therefore has **Δ ≤ n − 17**.
* [028b, independent search and rigidity](active-audit/028b-context-search-and-rigidity.md) gives a second enumeration starting with the contexts and a hand proof that the 15 active rays, common state and eleven contexts are unique up to unitary transformation. The classifier has no external dependencies.
* [030, seventeen nonorthogonal companions](active-extension/030-seventeen-nonorthogonal.md) strengthens the degree bound to **Δ ≤ n − 18** over ℝ and ℂ. A search on 16 active rays leaves one graph, and a single choice of seven rays extends to a colouring of every possible placement.
* [030b, extending the fifteen](active-extension/030b-extending-the-fifteen.md) proves **deg(v) ≤ n − 21** if the system contains the 15-ray proof at v. It uses a 53-ray closure and cases on up to four additional active rays outside it.
* [030c, eighteen nonorthogonal companions](active-extension/030c-eighteen-nonorthogonal.md) gives **Δ ≤ n − 19** for every KS system over ℝ or ℂ. All 57 residual cases with 17 active rays and the seven extensions of 030 admit a colouring with the chosen state zero.
* [037, prescribing a horizontal ray](prescribed/037-horizontal-choice.md) proves that a ray forced to zero with at most 17 active rays still allows **either value at any one perpendicular ray**. Every neighbour of a forced one has degree at most n − 19.
* [037b, forcing a one](prescribed/037b-forced-one.md) independently verifies that **a forced one needs at least 23 real rays**. The last search uses at most 15 vertices with an additional matching of forbidden pairs. It has a single failure, whose extension is geometrically impossible.

## Forcing a zero

Fix v and require a 1 in every base of a family missing v. A touched base contains a ray perpendicular to v. Fixing v to 1 leaves two options there. An untouched base retains three options.

* [003, two choices](odd-walks/003-two-choices.md) gives a quantitative bound on the sum of the smallest squared projections, using a 2-SAT contradiction and odd orthogonality walks.
* [004, strict order](review/004-research-map.md) tests whether the remaining pairs after fixing v admit a strict geometric order.
* [006, one untouched base](forcing/006-one-untouched.md) proves that forcing v to 0 in this case requires at least ten bases.
* [007, independent touched pairs](forcing-extension/007-independent-pairs.md) gives restrictions for several untouched bases and an angular criterion for interacting pairs.
* [009, half-turns and projection chains](odd-projections/009-turn-budget.md) strengthens the bound in 003 using the number of untouched bases and the longest chain of forced choices.
* [012, blocked directions](nine-bases/012-blocked-span.md) gives a necessary spanning condition for partial selections, conditional on the computational 20-ray bound.
* [025, weighted circles](cap-cover/025-affine-cap-test.md) rules out a 45° cap covering by six gaps, or by seven of which five are touched. This proves the seven-base bound independently of the 20-ray computation.
* [025b, seven gaps cannot cover a 45° cap](cap-cover/025b-seven-cannot-cover.md) proves **at least eight bases are needed to force a zero** over the reals by comparing azimuths on two circles. See the [finite Lean handoff](cap-cover/lean-handoff.md).
* [027, eight contexts](seven-bases/027-eight-contexts.md) gives the same lower bound over **ℝ and ℂ**. The search uses the 15-ray classification in 028 and 57 small families of contexts.
* [025c, angular separation](cap-cover/025c-angular-separation.md) gives quantitative bounds when one through seven bases miss two rays.
* [025d, smaller certificate](cap-cover/025d-shorter-certificate.md) reproves 025b with fewer cells and both C++ and Python verifiers.

The general conjecture remains open. Ten bases suffice by [round 38](../notebook/38-all-angles-at-once.md). If ten are necessary then in an eleven-base KS system every ray belongs to at most one base, requiring at least 33 rays.

## Spherical bounds

* [044, simultaneous winners](winner-contact/044-simultaneous-winners.md) proves that for every order of an uncolourable family **two disjoint bases have perpendicular winners**. The resulting two-angle probability bound has sharp loss coefficient 0.0095683455… and applies with shared rays.
* [045, two averages](threshold/045-two-averages.md) proves **at least 35 contacts between disjoint bases** for eleven bases covering at least 29 rays, or whenever no incidence cycle uses an odd number of bases. It combines the strongest ray with a second rule keeping all rays with squared projections above one third. The same proof gives a penalty for repeated use of the same blocker.
* [045b, odd cycles](threshold/045b-odd-cycles.md) extends **35 contacts to any family with 3T−n ≤ 10**. This includes every 12- and 13-base pattern covering 29 or 30 rays. The directions keeping an entire odd orthogonality cycle above the threshold have diameter below 19.48° up to antipodes.
* [045c, counting shared rays once](threshold/045c-counting-shared-rays-once.md) gives **at least 36 contacts** for flat families with bipartite graph of bases on at most 30 rays, and **at least 35** for all flat families with 3T−n ≤ 13 on at most 31 rays. The estimate on extra pairs depends on how many of their endpoints are shared.
* [046, reflected repairs](winner-backup/046-reflected-repairs.md) saves 0.0071 per private ray with one extra neighbour. For flat ray-critical families it raises the minimum E over 13-base patterns to **18 on 29 rays, 20 on 30 rays**. At 14 bases the minima are **12 and 14**. The increase over 029b at 14 bases reaches 3 in some patterns.
* [046b, sinks and candidates](winner-backup/046b-sinks-and-candidates.md) combines the reflected repairs with the second average. For flat systems with an extra pair at each private ray it proves **E ≥ 24, 19, 13** at 12, 13, 14 bases on 29 rays and **E ≥ 26, 21, 15** on 30 rays. No enumeration of patterns is needed for these bounds.
* [046c, charging six-cycles](winner-backup/046c-six-cycle-savings.md) raises the 14-base bounds of 046b to **E ≥ 14 on 29 rays, 16 on 30 rays** using a weighted count of six-cycles on four small trees and a pentagon.
* [040, turns through a ray](turn-count/040-turns-between-bases.md) bounds a sum over two-step paths by the number of disjoint base pairs without an orthogonality between them. The sharp matrix inequality charges angular losses at both ends of a path.
* [036, ten required bases always have a colouring](frame-average/036-ten-bases-always-colour.md) gives **at least eleven required bases** even if other geometric bases only impose pair constraints. The proof combines angular gaps with Legendre polynomials of degrees 4, 10, 14 and 26 and a short integer certificate. It needs no graph enumeration. The [Lean proof](../lean-structure/TenRequired/Main.lean) uses independent weights.
* [001, pentagon loss](pentagon-loss/001-pentagon-loss.md) excludes a pentagon of extra edges under the two-neighbour hypothesis with eleven bases.
* [002, cap bound](cap-bound/002-sharp-cap-bound.md) gives the analytic optimum for two specified neighbours of different rays of a missed base.
* [038, sharp island area](islands/038-sharp-island-area.md) solves the three-blocker problem and its equal-count generalization. Eleven bases require **at least 33 islands and at least 23 occupied sectors**. A second island in a sector adds at most 0.501 percentage points to the one-island bound.
* [039, harmonic overlap](islands/039-harmonic-overlap.md) uses variance and the concentration of high failure counts. Eleven bases on 29 rays require **at least 34 islands, 29 occupied sectors and over 69.33% of the sphere in islands**.
* [011, shared winners](twelve-bases/011-bowtie-bound.md) proves that eleven bases consisting of disjoint bow-ties and loose bases require at least 32 extra orthogonal pairs. In the case of four bow-ties and three loose bases, round 37 had 31.
* [013, flat systems](flat/013-flat-pair-budget.md) gives a linear inequality on extra pairs and shared rays and proves the rule of 23 for certain 12-base configurations.
* [015, winner stability](stability/015-winner-stability.md) proves that eleven uncolourable bases require 32 rays if each incidence has at most two counting neighbours.
* [017, suppression in a bow-tie](flat-eleven/017-bowtie-wings.md) raises the required number of extra pairs to 33 for three specific degree profiles.
* [019, fourfold rays](four-bases/019-no-four.md) excludes a ray in at least four bases when eleven required bases cover at least 29 rays.
* [020, two disjoint threefold stars](threefold/020-two-stars.md) gives three possible edge-count profiles and a minimum of 36 extra pairs for that eleven-base structure on 29 rays.
* [023, quarter-turns](incidences/023-two-stars-impossible.md) rules out all three profiles left in 020. Two threefold rays in such a system would have to share a base.
* [023b, joined stars](incidences/023b-joined-stars-impossible.md) rules out the common-base case. Together with 019 and 023, eleven required bases covering at least 29 rays in an uncolourable family have **at most one threefold ray and no ray of higher multiplicity**.
* [024, isolated threefold rays](single-centre/024-isolated-threefold.md) rules out both patterns where the unique threefold ray shares no base with a twofold ray. This counts all eleven bases on 29 covered rays.

## Equality with four untouched bases

These notes count all orthogonal triples, including any triples a partial search has yet to discover. They apply over the reals.

* [024b, threefold centre](single-centre/024b-four-untouched.md) shows that if a threefold ray leaves four bases untouched, at least two bases through it consist entirely of shared rays.
* [024c, pointed rigidity](single-centre/024c-conway-kochen-rigidity.md) identifies the system as Conway–Kochen 31 if there are at most 31 rays in that case.
* [024d, five untouched bases](single-centre/024d-five-untouched.md) proves that **every ray leaves at least five bases untouched on at most 30 rays**, without a multiplicity assumption.
* [024e, rigidity at any multiplicity](single-centre/024e-rigidity-any-multiplicity.md) proves that **a ray with just four untouched bases characterizes Conway–Kochen 31** among uncolourable systems of order at most 31. Existence of such a ray in an arbitrary 31-ray system remains open.
* [024 review, four untouched through 32](rigidity-audit/024-review.md) extends the conclusion to **arbitrary planes and listed constraints on at most 32 rays**. The entire Conway–Kochen system must occur, with all its constraints. Peres 33 shows sharpness.

## Flat base structures

For **exactly eleven geometric bases covering 29 rays**, at most **nine of the original eighteen** incidence patterns remain. The [original count](../notebook/41-thirteen-structures-left.md) leaves thirteen after 019, 023 and 023b. Two further nonflat patterns fall to 024 and two flat patterns to 026g and 031g with 042c. This leaves four with one threefold ray, and lines 1–5 of the [flat list](flat-data/flat11.txt).

* The [flat incidence lists](flat-data/README.md) give stable line numbers and an independent checker for the 486 flat patterns with 11 to 13 bases on 29 rays.
* [021, matching the ends of extra pairs](transversals/021-matching-extra-ends.md) gives upper bounds on E for complete flat systems. With 29 rays the bounds are 40, 39, 38 and 36 for 11 to 14 bases respectively. For four bow-ties and three loose bases, 011 and 021 together give **32 ≤ E ≤ 38**.
* [022, flat realizations](loose/022-flat-realizations.md) classifies the geometry of the required triples alone through 13 shared rays. Four forbidden subgraphs suffice. All but one of the 479 patterns with 12 or 13 bases on 29 rays admit placements with no additional orthogonal pairs. A KS exclusion in these cases must also use the extra orthogonalities or their consequences.

The [flat11 line 7](flat-data/flat11.txt#L7) pattern of four bow-ties and three loose bases **is impossible**, counting all bases. There are now two proofs. The original 026 series uses a graph search. [043c](winner-promotion/043c-four-bowties-colour.md) gives a direct averaging proof with numerical angle bounds.

* [026, weighted comparisons](flat-winners/026-weighted-conflicts.md) raises the minimum to 33.
* [026b, endpoint counts](flat-winners/026b-no-38.md) excludes 38.
* [026c, finite completion](flat-winners/026c-no-37.md) excludes 37 by checking the two graphs left by the degree count.
* [026d, angular losses](flat-winners/026d-no-33.md) excludes 33.
* [026e, remaining centre degrees](flat-winners/026e-centres.md) restricts the degree profiles at 34 through 36.
* [026f, strict projection order](flat-winners/026f-no-36.md) excludes 36. Of 3,529 completions in the last step, 363 lack a colouring and all 363 violate the strict order.
* [026g, no four disjoint bow-ties](flat-winners/026g-no-four-bowties.md) excludes the remaining values 34 and 35. Each of the 115 last graphs is excluded both by a parity test on signs and by squared-cosine intervals.
* [031, endpoint capacities](flat-continuation/031-endpoint-capacities.md) gives **E ≤ 39** on every 11-base flat pattern on 29 rays. The bound is 38 on line 6 and on lines 4 and 5 without an extra pair between shared rays.
* [031b, adjacent centres](flat-continuation/031b-adjacent-centres.md) raises the minimum for line 6 to **E ≥ 32** using weighted comparisons, strict cycles and signs.
* [031c, bases and ends](flat-continuation/031c-bases-and-ends.md) sharpens the upper bound to **E ≤ 37** on every 11-base flat pattern on 29 rays by assigning the degrees before searching for the pairs.
* [031d, triangles of bases](flat-continuation/031d-contact-triangles.md) charges angular losses around five- and six-cycles. On line 6 each disjoint set of qualifying six-cycles raises the lower bound on E from 32 by its size.
* [031e, a path of high rays](flat-continuation/031e-path-of-high-rays.md) proves **E ≥ 33 on line 6** using a pentagon constraint and local comparisons along paths.
* [031f, at most 36](flat-continuation/031f-at-most-36.md) excludes E = 37 on all remaining flat patterns by the 031c search. Thus line 6 has **33 ≤ E ≤ 36**.
* [042, three bow-ties on 30 rays](three-bowties/042-thirty-rays.md) proves **E ≥ 33** with three disjoint bow-ties and five loose bases. The argument charges angular losses on contacts to the loose bases and uses the triangle-free bound on five vertices.
* [042b, a rigid corner](three-bowties/042b-rigid-corner.md) classifies a dense configuration on three bow-ties. Nine extra pairs in the indicated arrangement determine all 15 rays up to isometry and relabelling via the positive root of r³+r = 1.
* [040b, turns and the fourth harmonic](turn-count/040b-turns-and-the-fourth-harmonic.md) proves **E ≥ 34** on line 6 and for three disjoint bow-ties on 30 rays. It also gives **E ≥ 33** on line 5 and for three centres with one adjacent pair on 30 rays. The proof averages over directions and pairs of bases, with local estimates on at most five angles.
* [043, promoting the centres](winner-promotion/043-promoting-the-centres.md) gives **E ≥ 35 on line 7 without graph enumeration**. The weight deciding which ray wins a base differs from the weight deciding which end of a conflict to charge.
* [040c, tangents and turns](turn-count/040c-tangent-turns.md) raises all five bounds of 040b by pricing the tangents of the angles to the nearest mates. On 29 rays **E ≥ 36, 35, 34** for lines 7, 6, 5 respectively. On 30 rays **E ≥ 35, 34** for three disjoint bow-ties and three centres with one adjacent pair respectively. Thus line 6 has only 35 and 36 left.
* [043b, four bow-ties need 37](winner-promotion/043b-four-bowties-need-37.md) proves **E ≥ 37** on line 7 by averaging. Together with 031f this replaces all searches at E ≤ 36 on this pattern.
* [031g, at most 35 on line 6](flat-continuation/031g-line-six-at-most-35.md) excludes E = 36 by adding the angular degree budget to 031c. Together with 040c this leaves just 35.
* [042c, marking private comparisons](three-bowties/042c-marked-comparisons.md) proves **E ≥ 37, 36, 35** on lines 7, 6, 5 respectively. Alongside 031g this **excludes line 6**. For three centres on 30 rays the bounds are **36** with disjoint bow-ties and **35** with one adjacent pair of centres.
* [043c, four bow-ties always colour](winner-promotion/043c-four-bowties-colour.md) excludes line 7 without enumerating graphs or degree profiles. A single angular estimate with promoted centres and a count of the high-degree endpoints give incompatible requirements on E and the number of extra centre pairs.
* [040d, multiple centre mates](turn-count/040d-multiple-centre-mates.md) gives **E ≥ 31, 34, 33, 34** on lines 1–4 respectively. Together with 042c this gives direct lower bounds for every flat 11-base pattern on 29 and 30 rays. In particular at least 64 perpendicular pairs altogether are needed on 29 rays, 65 on 30.

## Search at 29 and 30 rays

* [032, flat search costs](flat-cost/032-flat-search-cost.md) compares the incidence census, initial colouring clauses and limited solver runs. The 12- and 13-base flat families shrink from 479 to 246 patterns while the number of literal occurrences grows by 9.4%.
* [029, compatible covers](lower-extras/029-open-pairs.md) rejects 3,185 of 7,506 sampled partial graphs by testing which remaining pairs can jointly block their colourings. The note includes a solver hook and paired measurements.
* [029b, unequal degrees](lower-extras/029b-unequal-bases.md) improves the lower bound of 013 on 419 of the 479 patterns and 201 of the 246. The proof uses the sum of absolute degree differences along the edges of the graph of bases.
* [029c, forcing and choosing extra edges](lower-extras/029c-forced-pairs.md) proves some open edges impossible and suggests which ones to branch on. The modified solver took 45–46% less CPU time on 28 test cubes in two paired runs against the original.

## Squared cosines

* [005, pentagon convex hull](pentagon-cuts/005-pentagon-convex-hull.md) characterises all linear inequalities on a single orthogonal pentagon and implements exact separation.
* [008, graph certificates](whole-graphs/008-whole-graph-cuts.md) shows a strict gain on three colourable graphs obtained by deleting edges from saved candidates.
* [010, overlapping pentagons](overlap/010-overlap-cut.md) gives a linear inequality linking two pentagons with a shared diagonal. A rational example passes all individual hull tests and violates the joint bound.
* [010b, stronger overlap bound](overlap/010b-strong-overlap.md) sharpens that inequality and reduces linear optimisation for rings with a common diagonal to a shared scalar parameter.
* [014, pentagon trees](pentagon-networks/014-three-pentagons.md) gives a joint convex hull criterion and a three-ring cut that all pairwise linear tests on diagonals can miss.
* [016, Yu–Oh](yu-oh/016-virtual-cliques.md) recognises the 13 rays through four pairwise gadget conflicts in a realised graph.
* [018, geodetic angles](outside-literature/018-geodetic-splitting.md) adapts a square-class splitting theorem to rule out particular rows of squared cosines.

Each folder links or contains its own Python checks. Use Python 3 with assertions enabled. [enclosures.py](enclosures.py) is the shared directed fixed-point arithmetic for numerical constants. The scripts check the examples and numerical steps described in each note, not the general hand proofs.
