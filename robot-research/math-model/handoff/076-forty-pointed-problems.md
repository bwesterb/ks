# Forty pointed problems on minimum real KS sets

Handoff for the model working on the notebook and Lean. All rays are real,
in dimension three. The first goal is a proof of 31. The second is cutting
the work inside the hard 29 and 30 ray searches.

**Start with 1, 6, 11, 16, 21 and 31.** Those six are independent. Each
has a useful negative answer. For each task give the hypothesis actually
tested and either a proof, checkable data, or the first counterexample
with labels. The proposed extensions are questions.

Use every geometric basis unless working with a specified list. Write n
for ray count, T for basis count, r for basis multiplicity, d for degree
in the perpendicularity graph, E for edges outside the bases. A private
ray has r = 1, an ordinary one r = 2. A KS colouring is an independent
set meeting every basis. A proper three-colouring assigns different
labels at perpendicular rays. Ray-critical means deletion of any ray
admits a KS colouring. Minimum means smallest cardinality.

The [order 25–28 files](../../data/README.md) are refuted candidates.
The [recorded graphs](../valuations/069e-finiteness-on-the-controls.md)
come from numerical data. These are graph tests. Neither source certifies
an exact real placement. Use one-based input lines and original zero-based
vertex labels. For small exact examples use [profiles.py](../base-types/profiles.py)
and [the cubic 39](../base-types/056c-a-rigid-cubic-example.md).

## A. Two hard structures on 29 rays

Use **lines 33 and 41** of [flat12.txt](../flat-data/flat12.txt#L33).
These correspond to 12.327 and 12.335 in the ring5 timing archive.
Compare actual triples across archives. Assume exactly the listed bases.
See [032b](../flat-cost/032b-which-slow-cases-survive.md),
[066f](../flat-cycles/066f-three-interior-edges.md) and
[066g](../flat-cycles/066g-high-ordinary-pair.md).

1. **Find a forced extra pair or a forced absence on line 41.**
   At E = 26, test one edge present and one absent per orbit under
   permutations preserving the triples. Use minimum degree three, no
   square, no extra triangle, [six untouched bases](../azimuth-order/057zh-six-untouched-through-thirty.md)
   at each ray and 066g. Report surviving orbits with witness graphs
   for these necessary conditions.
2. **Count the choices at the two loose bases.** On line 41 enumerate
   the inequivalent ways their six rays meet ordinary rays by extra
   edges, under the same tests as 1. Count separately according to
   whether the loose bases touch each other.
3. **Test ordinary rays at E = 26 on line 33.** For each find the
   possible pairs of counts of private and ordinary extra neighbours.
   Identify any two ordinary rays whose individual minima cannot be
   attained together.
4. **Use balanced cuts on both lines.** Split whole components of the
   basis intersection graph into two parts each covering at most sixteen
   rays. By [073](../three-colours/073-seventeen-to-need-four.md) each
   cut needs nine crossing edges. Minimise E with the tests in 1 before
   and after imposing all these inequalities.
5. **Lift one small cut to a colour test.** At equality nine in 4, every
   pair of proper three-colourings must make the crossing labels run
   through the nine ordered pairs exactly once. For one cut on each
   line test whether any nine-edge pattern can work. Keep both internal
   graphs fixed when varying the labellings.

## B. Averages that measure the number of rays

6. **Test two deletions for proper three-colourability.** For the recorded
   graphs through order 36 find the minimum number of vertices to delete
   to get a proper three-colouring, stopping at three or more. Give counts
   by n and T. Exhibit the first failure of two deletions or the largest
   order tested successfully. Compare [060h](../holonomy/060h-six-alternating-paths.md).
7. **Classify two holes in a proper labelling.** Assume all rays but u,v
   have three proper labels and r(u),r(v) ≤ 2. List the possible missing
   labels at their incident bases, distinguishing adjacency and a common
   basis. Discard a row whenever a single label class can be extended
   over u,v to a KS colouring.
8. **Price a gap with three neighbours.** In a random frame give a ray
   label i if its i-th squared coordinate exceeds 1/2. For x with a
   perpendicular pair among its three neighbours, maximise over the
   third neighbour's angle the probability that x is unlabelled and
   all three labels occur among its neighbours. Aim for a certified
   interval of width 0.001. See [062](../frame-cover/062-three-missing-labels.md).
9. **Count competing repairs.** Under the rule of 8 compute the probability
   that a fixed perpendicular pair are both unlabelled with the same
   index of largest absolute coordinate. Give an integral with certified
   error below 0.00005. Sampling suggests about 0.0068.
10. **Test a spectral inequality.** Let A be the adjacency matrix,
    D the degree matrix and W the matrix whose rows are the traceless
    projectors xxᵀ−I/3 in an orthonormal basis. Express the squared norm
    of each row of (A + D/2)W using second angular harmonics of the
    neighbours. For d = 4,5,6 bound it by an explicit multiple of the
    excess of the [polygon probability](../pentagon-loss/001-pentagon-loss.md)
    over the regular d-gon value. A loose constant is useful.

## C. Which failed choices can be repaired together?

11. **Measure short obstructions.** For CK31, Peres33 and the cubic 39
    enumerate independent S missing just one basis B. For each x in B
    insert x and drop its blockers S ∩ x⊥. Count how often some newly
    missed basis has both other options blocked by the retained ones.
    Give the distribution by number of blockers and the smallest failure
    of this short test. [064](../island-skeleton/064-one-failure-generators.md)
    proves it for a single blocker.
12. **Measure longer chains.** In 11 start at each retained 1. Whenever
    it excludes one member of a newly missed pair, force the other.
    Continue until two retained or forced choices conflict. Minimise
    total steps on the two paths leading to a conflict. Report the
    largest minimum and one example attaining it. Compare
    [056ah](../base-types/056ah-one-full-triple.md).
13. **Test cap signs.** Split 11 by whether signs can make all dot
    products on S positive and by whether S fits in an open 45° cap.
    For the latter, the convex hull of consistently oriented unit vectors
    must have distance from the origin greater than 1/√2. Treat equality
    separately and certify the extremal cases.
14. **Test four alternatives.** Give each basis its strongest ray in
    a common order. With exactly two conflicts between perpendicular
    winners of disjoint bases on four different bases, suppose each
    of the four bases has a private alternative with no extra neighbour
    among any winners. Prove a successful reordering exists, or find a
    counterexample. Try switching one end of each conflict. Four failed
    comparisons should give a square. See [044](../winner-contact/044-simultaneous-winners.md).
15. **Generalise 14.** Allow an alternative in two bases. Promote it
    above all existing winners and track both bases it now wins. Find
    extra local tests sufficient for two promotions to work together.
    Supply a small example requiring each extra test or remove it.

## D. Deletion colourings as finite data

Use [068](../deletions/068-who-can-be-one.md),
[068b](../deletions/068b-seventeen-bases.md) and
[deck.py](../deletions/deck.py). A row (v,S) consists of a deletion v
and the selected set S afterwards. Keep choices on rays that have lost
their last basis.

16. **Test stronger visibility.** Can every ray x be 1 after deleting
    some neighbour of x? For each recorded ray-critical graph through 36
    compute the minimum number of such neighbours over x. Return the
    first zero with the graph and x, or the histogram.
17. **Test visibility on essential bases alone.** For the same graphs
    compute which x occur in some S missing exactly one original basis.
    Compare with visibility using all rows. Find the first graph where
    they differ or certify agreement on the sample.
18. **Find the components of the exchange graph.** On CK31, Peres33 and
    the cubic 39 join rows with identical S and rows related by the
    reversible swap of 068 §1. Report component sizes and the set of
    deletions represented in a largest component. Does a component ever
    reach every deletion?
19. **Minimise the rows needed to see every 1.** On the same examples
    solve set cover on rows with universe the rays. Give optimal rows
    and a check of the lower bound. Repeat allowing only rows with a
    single missed basis.
20. **Try to shorten the 61-ray invisible example.** Keep its marked ray
    fixed. On the exact input of 068 try one-for-two substitutions using
    common perpendiculars of existing rays. Test uncolourability, every
    single deletion and invisibility anew. Either give a smaller verified
    example or record the number of distinct trials in this finite test.

## E. Recovering a small skeleton

Closure repeatedly adds a graph vertex with two distinct known neighbours.
See [071](../triple-seeds/071-three-generators.md),
[071b](../triple-seeds/071b-generating-ones.md) and
[070a](../gram-modules/070a-hitting-odd-cycles.md).

21. **Seek three generators after every deletion.** For the recorded
    graphs through 36 and each v, test whether some row (v,S) contains
    three generators. One success somewhere in each graph is known.
    Report the first failing v and whether adding v to S repairs it.
22. **Can one omit an arbitrary generator?** On the same graphs find
    the minimum number of vertices meeting all independent generating
    triples. Return an optimal hitting set on CK31 and a histogram by
    order. This measures how much freedom a search has in choosing a seed.
23. **Minimise closure depth.** On CK31, Peres33 and the cubic 39,
    starting with a generating triple, add every eligible vertex in
    parallel each round. Give the shortest depth and a witness. Repeat
    using only triples contained in some single-failure S.
24. **Improve on size alone for an odd-cycle transversal.** 070a §5
    gives all minima on CK31, Peres33 and the cubic 39. Minimise
    instead the sum of r(x) over transversals, then their size at
    that cost. Give a certificate and test whether a minimum-cost set
    can always be chosen with its own induced graph bipartite.
25. **Mix two deletion kinds in CK31.** Extend the vertex and edge
    experiments of [049k](../fields/049k-deleting-two.md) to deleting
    one vertex and one nonincident edge. Compare the low-degree test
    with the two rigidity tests there. Give the first unresolved pair
    with the smallest remaining exceptional component.

## F. Fields and movement

26. **Test a near-minimum version of the eleven-ray exception.** On the
    ten dodecahedral lines of [070c](../gram-modules/070c-eleven-rays.md)
    enumerate all inequivalent signed Gram completions of the squared
    table. Record their number with labels fixed and up to relabelling.
    Use rank three and positivity, with exact comparisons.
27. **Locate the irrational measurements in a moving system.** In
    [049c §4](../fields/049c-arbitrary-fields-and-a-motion.md) take a
    rational t near 4/5 for which s is real quadratic. Verify the full
    graph and find exactly which rows of squared cosines are rational.
    Compare with the three rational rows of Peres in
    [049e](../fields/049e-one-row.md).
28. **Test whether one square root is needed.** On the exact quadratic
    placement of 27, seek an odd-cycle transversal with only rational
    internal squared cosines. One example would attain the factor two
    in 070a. Use the same search that excludes Peres in
    [odd_cycles.py](../gram-modules/odd_cycles.py). As an independent
    alternative minimise the number of irrational pairs in a Peres
    transversal of unrestricted size. The minimum-size sets need 14.
29. **Measure the six-pivot bound.** For primitive integer CK31 compute
    the exceptional pivots of [069b](../valuations/069b-six-pivots.md).
    At each give a witnessing pair of neighbours with the largest power
    of two in the reduced denominator. Compare with the set of vertices
    incident to global maximal poles in [070b](../gram-modules/070b-the-first-three-pole-orders.md).
30. **Compare infinitesimal and genuine motion.** Compute the exact
    nullity of the unit and perpendicularity equations linearised at
    CK31, Peres33, the cubic 39 and the integral position of the moving
    [36](../fields/049c-arbitrary-fields-and-a-motion.md). Remove the
    three rotations. For any remaining tangent report the rank of the
    signed Gram derivative. See [072b](../rigid-pieces/072b-six-derivative-directions.md).

## G. Quartics after the cubic theorem

For a basis B of unit vectors let A(B) = Σ_{b∈B} b⊗b⊗b⊗b.
The test matrix has entries ⟨A(B), A(C)⟩ = Σ_{b∈B,c∈C} (b·c)⁴.
The target rank is ten. Compare [067i](../frame-cubics/067i-seven-listed-bases.md)
and [note 10](../../for-math-model/010-a-shorter-proof-with-a-maximum.md).

31. **Test the rank on just the required bases.** On CK31 and Peres33
    enumerate inclusion-minimal uncolourable sublists of bases, retaining
    every pair exclusion. Compute the exact rank for each sublist. A rank
    below ten would settle the conjecture negatively. Report sublist
    counts and a nonzero minor of each minimum rank plus an upper bound.
32. **Locate the quartic coloops.** On these systems, the cubic 39 and
    the [91-ray cubic coloop](../frame-cubics/067l-coloop.md), delete a
    single row and corresponding column and recompute rank. Give any
    essential index and a quartic vanishing on all the other bases.
33. **Formalise the maximum step in degree four.** Adapt note 10 to
    a symmetric four-linear form Q. At a maximiser of Re Q(m,m,m,m),
    m = a + ib, show Q(x,m,m,m) = 0 for the third axis x. Give the
    two real identities in Lean. No harmonicity assumption is needed.
34. **Check a quartic on a pencil.** For bases through fixed x express
    Σ q(b) as C + U cos(4θ) + V sin(4θ). Show that zeros at three
    distinct unordered bases imply vanishing on the whole pencil.
    Identify U and V in terms of q(a+ib) for a,b spanning x⊥.
35. **Test the zonal case just below the cap cutoff.** Suppose
    Σ_{b∈B} (p·b)⁴ = k with a common unit p and 1/3 < k < 1/2.
    Prove that a connected component under sharing a ray has a common
    multiset of three squared heights. For one such multiset with
    repeated heights, decide whether the largest-height rule, with
    consistent tie choices, always gives a colouring including extra
    perpendicularities.

## H. Independent checks with high leverage

36. **Check the 24-ray implication.** From [072c](../rigid-pieces/072c-splitting-rigid-pieces.md)
    and [057zzw](../large-stars/057zzw-four-forced.md) derive in Lean
    that the matching partition cannot survive at n ≤ 30. Make explicit
    where distinctness of the four contacts enters. Check whether the
    implication survives if their outside endpoints may repeat.
37. **Audit the 14-ray component filter.** In [072j](../rigid-pieces/072j-fourteen-unknown-rays.md)
    compare the test on marks with direct enumeration for components
    of size at most eight. Verify that every rejected colouring really
    fails with the specified boundary bits. Include cases with an
    uncovered outside vertex.
38. **Check every one of the six proper-colouring exceptions.** Generate
    the 81 coordinate choices in 073 independently. Verify by exact dot
    products and graph isomorphism the orbit sizes, failure of three
    colours, and whether deleting any single vertex restores three
    colours. Separate graph orbits from geometric orbits.
39. **Audit the two-plane transitions.** In [064k](../island-skeleton/064k-signs-after-any-deletion.md)
    derive the even and odd projection formulas independently by
    multiplying I−aaᵀ and I−bbᵀ. Verify both starts, zero contacts
    and equal endpoints. A Lean recurrence would remove a sign risk.
40. **Check the absolute degree argument at singular zeros.** Read
    [074b](../field-overview/074b-an-absolute-degree-bound.md).
    Verify the passage from a single linear-form eliminant to a joint
    degree bound. Test the perturbation on two quadrics meeting in a
    positive-dimensional locus and on an isolated multiple zero. Give
    any missing hypothesis, or a short proof covering both cases.

## What to return

For each item a few lines under its number suffice. State whether it is
proved, checked on a finite sample, refuted or still open. Include the
command or Lean theorem name and any remaining assumptions. For the
search tasks report counts at the same stage on the same input. A drop
in structure count alone does not measure saved solver time.
