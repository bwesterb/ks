Ideas: what was tried, and what came of it
==========================================

Every idea by subject, with its outcome as of 26 December 2026.  The
last column says where the measurements are: R1 to R23 are the rounds of
the [notebook](#the-notebook), which keeps the notes as written at the
time.  Where the notebook and this page differ, this page is newer.

What others have published, which of these ideas were known, and published
ideas not tried here: [literature.md](writeup/literature.md).

Rule for experiments: test on orders 22 to 24 (17 seconds, 2 minutes and
20 minutes of CPU with the old program; known answer: no candidates) and
judge by the growth per order, not by a constant speed-up.

![All 83 ideas by subject, in three columns: worked, some gain or partial, no use for the bound](writeup/img/ideas.svg)

Still open
----------

More proposals, ten of them worked out in round 19: [round 18](notebook/18-proposals.md).

| what | why it matters | notes |
|------|----------------|-------|
| Order 29 by compute | bound 30; 26,000 to 60,000 CPU-hours with the program of order 28, which gave bound 29 in about 2,100 | [cost.md](writeup/cost.md), [R24][r24] |
| Every set on at most 30 rays has a colouring that is not balanced | would give 31; the weakest of five such conjectures; no proof in sight; a base can be hung on every balanced colouring | [R22][r22], [R28][r28] |
| Combine the gains on sparse structures: new solver, rays in many bases first, cubes | they decide when an order finishes; never tested together | [R6][r6], [R7][r7] |
| Prove that 12 copies of the region {max x_i <= 1/2} do not cover the sphere | at least 13 bases without any search | [bases.md](writeup/bases.md) |
| Prove that 44 bow-ties (two pieces sharing a cusp) do not cover the sphere | at least 12 bases from a problem about one unit with three parameters; at most 0.9% to spare | [R14][r14] |
| Prove that ten bases and half the gap of an eleventh do not cover the sphere | makes the slow structures with 11 bases about 8 times faster; best arrangement leaves 5.7% | [R25][r25] |
| Prove that a system on at most 30 rays has a ray in at least 3 bases | would follow if the matching rule leaves less than one bad pair on average, which holds on every set found; removes the slowest structures of order 28 | [R15][r15] |
| Systems with a hub base on 29 rays | a cheap place to look for a smaller system (about 60 CPU-hours); gives no bound; program to be reviewed first | [R14][r14] |
| A search that finds Peres by itself, then 28 to 30 rays away from Conway-Kochen | the present one falls back on Conway-Kochen | [R14][r14] |
| Use that nearly all pairs of bases are related in that covering problem | fewer parameters; suggested, not tried | [R6][r6] |
| Symmetric systems on 30 rays, half-turns | no symmetric system below 31; about 400 core-hours | [symmetric.md](writeup/symmetric.md) |
| Put the bound "at least 11 bases" in Lean | now rests on hand proofs and searches | [bases.md](writeup/bases.md) |
| Proof logs and checked certificates for the searches | everything from order 25 to 28 is uncertified; a checker for every step now exists, at twice the time | [R20][r20] |
| "Catalogue theorem minus one edge" as a pruning rule | occurs in 141 of 1610 candidates; untested | [R7][r7] |
| Five sparse graphs on 18 and 19 rays that pass library and sign test but do not embed numerically | a gap in the three embeddability tests | [R7][r7] |
| Search for at most 30 rays that contain the 13 rays of Yu and Oh | none up to 29 rays; 30 takes 400 to 900 CPU-hours, twice that with checks; no bound.  Cabello conjectures that a simplest system contains them | [R19][r19], [R20][r20] |
| Prove the rule of 23: pairs - bases - rays >= 23 | sharp for Conway-Kochen, Peres and Schütte; a proof must use real numbers and dimension 3 | [R17][r17], [R19][r19], [R20][r20] |
| Complex systems: at least 28 rays | 350 to 800 CPU-hours; first an argument against nine bases that share no ray | [R20][r20] |
| Can a smallest system move without gaining a pair? | if not, some smallest system is rigid | [R17][r17] |
| Is b(32) 25 or 26? | rational systems only; 100 to 150 core-hours | [arithmetic.md](writeup/arithmetic.md) |

Making the search faster
------------------------

| idea | outcome | notes |
|------|---------|-------|
| Dedicated solver with 20 patterns matched on partial graphs | **works**: 4 to 6x on ordinary structures, 7 to 18x on three of the slowest; reviewed | [R7][r7], [R11][r11], [cost.md](writeup/cost.md) |
| Constraint E' + S2 >= 39 for ten bases | **works**, in use: 187 s to 7 s at order 24 | [R3][r3], [bases.md](writeup/bases.md) |
| Variable order "rays in many bases first" | 1.3 to 4x on sparse structures, 1.2x on the bulk; not in use | [R6][r6], [R7][r7] |
| Cube-and-conquer on sparse structures | about 1.6x above a minute, a loss below 10 s | [R6][r6] |
| Prune partial structures by the library | sound, 7 to 20% saved | [R1][r1] |
| Sign test as patterns on partial graphs | 1.3 to 1.5x on the bulk | [R5][r5] |
| Clauses for small unembeddable graphs up front | fewer solutions, no time saved | [R1][r1] |
| Enumerate only cores | constant factor at best | [R1][r1] |
| Vertex-critical graphs only | no change | [R1][r1] |
| Richer skeleton with pendant edges | slower | [R1][r1] |
| Lines first, or embeddability first | far slower | [R3][r3] |
| Parity labels in the search | removes only cheap structures | [R3][r3] |
| Greedy inequality as a constraint | on the number of pairs no gain; base by base 2x at 11 bases, none at 12; table has had a second check | [R6][r6], [R25][r25], [R26][r26] |
| Two neighbours outside the base for a ray in one base | 8x on slow structures with 11 bases, but **not proved**; the version for 12 gains nothing | [R25][r25] |
| Search apart for a ray with one neighbour outside its base | too slow by far | [R26][r26] |
| Core first, loose bases last | no gain | [R26][r26] |
| Divide slow structures at the solver's own decisions | about 2x less work than the division used, on four cases; not in use | [R26][r26] |
| Colourings from rings of five rays | true; refute nothing that the ring test lets through | [R25][r25] |
| Build sparse graphs base by base | at least 100 times slower | [R6][r6] |
| More symmetry breaking on sparse structures | nothing left to break | [R6][r6] |
| No base with two rays of degree 3 (up to 26 rays) | true, no time saved | [R7][r7] |
| Case split on the 8-vertex gadget | slower | [R9][r9] |
| Counting argument against sparse structures | kills nothing | [R1][r1] |
| Choose the next pair from the shortest open colouring clause | 1.3 to 1.9x on sparse structures; not in use | [R19][r19] |
| Learn more from each failed graph | hardly any gain | [R19][r19] |
| Triangle rule for two vertices, ring test in the solver | about 2x on order 28; reviewed | [R22][r22] |
| Rules V and B, ring test with colouring requirements | **theorems in Lean**; 3x at 12 and 13 bases, 1.5x at 14 | [R23][r23] |
| Learnt clauses shared between structures | none usable on slow structures | [R23][r23] |
| Refuting structures before the search | removes a fifth, but the quick ones | [R22][r22] |
| Angle rules inside the solver | act too late: never below 11 added pairs | [R27][r27] |

Number of bases
---------------

| idea | outcome | notes |
|------|---------|-------|
| Random direction, threshold rule | **at least 10 bases**, in Lean | [R2][r2], [R3][r3], [bases.md](writeup/bases.md) |
| Sharper rule, greedy rule, no seven pairwise joined bases | **at least 11 bases**, computer-assisted | [R5][r5], [R6][r6], [bases.md](writeup/bases.md) |
| Covering at threshold 1/2 | 13 numerically, which is also the ceiling; proof by brute force infeasible | [R6][r6] |
| Best possible colouring rules | no pure rule excludes 14 or more bases | [R4][r4] |
| Cells and Euler's formula | nothing proved | [R10][r10], [cells.md](writeup/cells.md) |
| Must a small system have a ray in 3 bases? | probably, up to 30 rays: a matching rule colours every flat set found; no proof; without one 55 rays are enough, and a switch costs 21 rays instead of 9 | [R15][r15], [R25][r25], [R26][r26], [R29][r29] |
| How many bases are really needed? | at least 10, probably 13; Peres needs 13 of its 16; no help in a search | [R26][r26] |
| Too few right angles fit between few bases | **false**: more fit than are needed | [R26][r26] |
| Few rays cannot cover (45-degree rule) | **false**: 17 bases on 28 rays cover, certified | [R21][r21], [bases.md](writeup/bases.md) |
| At most 13 bases on at most 29 rays cannot cover | probably true; ten routes to a proof closed; would save 63% of order 28 | [R21][r21], [R22][r22] |
| Which part of a base makes it cover badly | not two pieces sharing a cusp (a bow-tie), as first thought: 48 of them nearly cover; numerical | [R13][r13], [R14][r14], [cells.md](writeup/cells.md) |

Embeddability
-------------

| idea | outcome | notes |
|------|---------|-------|
| Lazy z3, Singular, msolve | **works**: together they decide every candidate of the searches | [R1][r1], [embeddability.md](writeup/embeddability.md) |
| Linear program in squared cosines | **works**: certificates of 1 kB for all candidates of orders 25 and 26; no early pruning | [R2][r2], [embeddability.md](writeup/embeddability.md) |
| Signs of inner products and determinants | **works**: refutes all candidates of orders 25 to 27 but one | [R3][r3], [embeddability.md](writeup/embeddability.md) |
| Products of sines (first published by ZchengH20) | **works**: 1777 of 1781 candidates; with four more by squared cosines all 1622 up to order 27 in Lean | [R19][r19], [R20][r20], [embeddability.md](writeup/embeddability.md) |
| Ring test: the order of the rays round one ray | **works**: 1621 of 1622 candidates in 0.05 ms each, all 1622 with two linked rings | [R22][r22] |
| Angles forced by the colouring, with squared cosines | **works**: excludes all 1622 candidates of orders 25 to 27 from hand-proved ingredients, exact certificates; no known system | [R27][r27], [embeddability.md](writeup/embeddability.md) |
| Three squares round a base: rays perpendicular to a, to b and to c have squared cosines that add up to at most 1 | **works**: with the sums over bases it excludes all 1622 candidates of orders 25 to 27, exact certificates; no known system | [R28][r28], [embeddability.md](writeup/embeddability.md) |
| An interval for every angle, with the exact equation for four in a row | **works** on all 494 graphs tried, with 10 to 18 bases, and on no real system; floating point.  **Not all**: 49 graphs with 17 and 18 bases on 29 and 30 rays pass; open for 11 to 16 bases | [R38][r38] |
| One case distinction, near or far, without bounds from colourings | **works** on all 232 graphs with 11 bases and 236 of 262 others, no real system; why is open | [R38][r38] |
| Rings of five: a linear rule for squared cosines | **works** on all 494 graphs of round 38, the 49 that pass the interval test, and all 155,613 candidates on 25 to 28 rays, with whole-number certificates, and on no real system; rule and checker in Lean; cannot exclude a graph with a three-colouring; **not for all graphs**: one with 11 bases on 29 rays passes, two small additions exclude it | [R39][r39] |
| One group per graph: placements in space, three-colourings and 01-colourings are its maps to rotations, to Klein's four-group and to ±1 | **theorems** by hand; explains why tests with squared cosines cannot exclude three-colourable graphs; the half turns of a system generate a dense group; space and signs are independent; **no bound** follows | [R40][r40] |
| A ring of five, exactly: which five squared cosines can occur, and all linear rules for them | **theorems** by hand ([math-model](math-model/README.md) 001, 005), proved in Lean; one gives 2 − S ≤ x(1 − √x)/(1 + √x); excludes three colourable graphs that pass the older rules (008) | [R41][r41] |
| Two rings of five with a common pair | **theorem** by hand (010, 010b), proved in Lean; stronger than each ring alone, but excludes nothing more in our tests | [R41][r41] |

Restricted theorems
-------------------

| idea | outcome | notes |
|------|---------|-------|
| Symmetric systems | **none on at most 29 rays**; 30 open for half-turns | [R1][r1], [R2][r2], [symmetric.md](writeup/symmetric.md) |
| Parity and residues mod 2^k over Q | **at least 25 rays** by arithmetic alone; does not reach 28 | [R2][r2], [R5][r5], [arithmetic.md](writeup/arithmetic.md) |
| Q(sqrt 2) | all unit rays are colourable; no bound | [R3][r3], [arithmetic.md](writeup/arithmetic.md) |
| Odd primes | theorems, no bound | [R5][r5], [arithmetic.md](writeup/arithmetic.md) |
| Types (from the paper) and connectivity | **3-connected up to 30 rays**; 2-connected and 3-edge-connected for a smallest system of any size, by rotation; no pruning | [R1][r1], [R3][r3], [R5][r5], [R16][r16] |
| Short list of coordinate fields | refuted: many fields occur | [R3][r3] |

Arguments without enumeration
-----------------------------

| idea | outcome | notes |
|------|---------|-------|
| Topology, cohomology, proof complexity | cannot prove more than 17 to 20 | [R5][r5], [limits.md](writeup/limits.md) |
| Finite fields, complex numbers | algebra over every field stops at 20 | [R5][r5], [limits.md](writeup/limits.md) |
| Rigidity by degeneration | a minimum system is saturated; no pruning | [R5][r5], [limits.md](writeup/limits.md) |
| Short proofs of non-colourability | short but not local | [R2][r2] |
| Fractional chromatic number | no separation from candidates | [R2][r2] |
| Extremal edge counts | ranges overlap from order 19 | [R2][r2] |
| Rule of 23: pairs - bases - rays >= 23 for real systems | conjecture; proved: at least 8, and 21 if no two bases share a ray (computer-assisted); false over C | [R17][r17], [R19][r19] |
| Colouring rules: wedge, soft cap, clump, balance | none broken on at most 30 rays, none proved; all fail on a colourable set of 33 | [R22][r22] |
| Triangle rules | **theorems**: at least four triangles miss the neighbours of a vertex, or of two joined vertices; refute 12,289 of 12,339 small candidates; no bound; all from one frame lemma, in Lean | [R22][r22], [R23][r23] |
| At least five, seven or eight triangles left | the forms for graphs with missing pairs are false; else open | [R23][r23] |
| Theorems on real lines (Melchior, Shnurnikov) | refute no candidate | [R17][r17] |
| Replacing parts by smaller ones of the same type | needs the same position of the free rays; no pruning; a ray that is never 1 needs 20 rays | [R21][r21] |
| Graph of rays two apart | the home of the products of sines; no gain in a search | [R21][r21] |
| A theorem of geometry in every system, such as the altitudes | **false**: a system on 39 rays has no altitudes, one on 104 has no pair that follows from the others | [R25][r25] |
| Moving a system until two rays coincide | not always possible: 36 rays | [R25][r25] |
| Four colours while the frame turns | a condition for embeddability on the graph alone, too weak as a test; eleven bases can keep every box filled, so boxes give no more than 11 | [R25][r25], [R26][r26] |
| What a loose base demands of the rest | with one neighbour per ray it needs three rays forced to 1: at least 29 rays, with order 28; when a base fits on three rays is exact; open for 29 and 30 | [R26][r26] |
| A core of at least 25 rays without the loose bases | **false**: a system on 207 rays has only loose bases; two loose bases on at most 30 rays stay open | [R27][r27] |
| Adding up the prices of impossible pairs | **does not work**: two tied pairs at 35.3 degrees fit on 24 rays, one needs at least 17 | [R28][r28] |
| Chains between two colourings, one of them a circle of 45 degrees | **theorem**, in Lean: only gaps linked to a needed right angle count; proves a loss of 21 to 22% with 11 bases where 25% is needed | [R29][r29] |
| No gap is more than half free of the others | **false**: 67.6% in a part of Peres's system; on average it is the old covering question | [R29][r29] |
| No closed ring of bases in a real system | **false**: 39 rays; none in 21,153 known systems, in 94% of the candidates of order 28 | [R29][r29] |
| Every system has a ray with seven right angles | **false** in general: 136 rays with at most four; open for a system with fewest rays; true for all known ones up to 46 rays | [R29][r29] |
| Counting loose bases: at least 2 rays - 5 bases | **lemma**, in Lean, with an exact formula: 11 bases on 29 rays need three loose bases, on 30 rays five | [R29][r29], [R31][r31] |
| A small system is rigid by count | open up to 30 rays; true for all candidates and known systems, false for graphs; **no two large blocks** (computer): a rigid set of at most 16 rays forces nothing; other cases closed if search results hold | [R30][r30] |
| Loose bases must stop the rest for enough directions | **theorem**, in Lean, for bases through one ray and at most six others: 1 of the structures with 11 bases on 29 rays; five more under a condition | [R30][r30], [R31][r31] |
| Eleven bases with three loose ones | **excluded** on 29 rays: four bow-ties and three loose bases always have a colouring, with a search (math-model 026g) and by averages without one (043c, Lean in progress); before that 31, then 32 to 38 extra right angles | [R30][r30], [R32][r32], [R35][r35], [R41][r41], [R42][r42] |
| Cutting a system at a ray | **theorem**: the bases that miss a ray force it to 0, so they cover a cap of 45 degrees; nine bases can; if eight cannot, no ray of 11 bases lies in three | [R32][r32] |
| How many rays a forced 0 needs | **20**, exactly (computer; the four hardest graphs in Lean) | [R32][r32], [R34][r34] |
| Weighing a base that fails by its neighbours in the circle | **theorem** (the pattern rule); three numbers from space exclude all 39 graphs with 11 bases tried, 37 of them in Lean; for all graphs open; some graphs with 16 and 17 bases cannot be excluded this way | [R33][r33], [R34][r34], [R35][r35] |
| Taking over the 1 from a ray of the same base | **theorem** for all graphs, in Lean; at least 29 extra right angles for 11 bases with three loose ones; nearly sharp in real systems; the largest share per base by a formula, exact for two neighbours per ray | [R35][r35] |
| The cap rule: one inequality for every ray | **theorem**, in Lean; excludes all 31 candidates on 25 rays and most on 26 and 27; for all graphs with 11 bases open, the hardest found is 5% below the line; some graphs with 13 and 16 bases pass; those with 12 that pass break rule 2 | [R36][r36], [R38][r38] |
| A formula for the right angles outside the bases | **theorem**, in Lean: 3T + E ≥ n + 33; in the search 11 bases go about 50 times faster, 12 and 13 do not | [R37][r37] |
| Near and far: three halves | **lemma**, in Lean, whole numbers only: excludes all 232 graphs with 11 bases on 29 rays, not some others with 10 and 11; for all graphs open | [R38][r38] |
| Bases untouched by a ray | **lemma**, in Lean (rule 1' of round 22): a ray in at most two bases leaves at least five; if ten bases with five untouched never force a 0, and fewer than ten never do, 12 bases need 36 rays | [R38][r38] |
| Two rays in three bases each: loose bases can only be quarter turns of each other | **theorems** by hand (math-model 019, 023, 023b): with 11 bases on 29 rays at most one ray lies in three bases and none in more; 9 of 18 structures are open | [R41][r41], [R42][r42] |
| Counting extra right angles at both ends | **theorem** by hand (021): with every ray in at most two bases at most 40, 39, 38, 36 for 11 to 14 bases on 29 rays | [R41][r41] |
| Two choices per base: an odd walk of right angles | **theorem** by hand (003, 009), proved in Lean: a sum of 11 least squared cosines is at least 0.0563; what it excludes is being measured | [R41][r41] |
| Which flat structures fit in space | **classified** up to 13 shared rays (022): four bad pieces; all but one of 479 with 12 and 13 bases on 29 rays fit, so this alone excludes nothing | [R41][r41] |
| At least twelve rays off any three planes at right angles | **theorem** with a computation (math-model 047, 047b), for every system; exactly twelve only if it contains Conway-Kochen or Peres; so at most 30 rays need thirteen, and the right angles at a base add up to at most n − 10 | [R42][r42] |
| Pairs of joined bases, by two averages | **theorem** by hand (045, 045b), proved in Lean: at least 35 pairs with at most 13 bases on 29 rays; saves nothing in the search | [R42][r42] |
| A ring of bases that moves all three axes round | **theorem** by hand (math-model 060, in Lean): every smallest system has one; it turns by more than 180 degrees (060b, in Lean); every system has two separate ones (060f, in Lean); Conway-Kochen and Peres have four and no more (060g); no bound from it yet | [R43][r43] |
| A cheaper way to choose the 1s than "nearest to p" | no: rules that look at one direction gain at most about 2 per cent (numerical), and no rule gets below 1/57 per contact, because of 13 bases of Peres | [R43][r43] |
| Covering, seen in the space of bases | the same bound as on the sphere, 9 bases, and the same islands; no set of directions does better, by a preprint of others | [R43][r43] |
| Two swaps in a row | no: guards stop them, and chains run into themselves along rings of 5, 7 and 9 | [R33][r33], [R35][r35] |
| Every ray forced to 0 at once | equivalent to no colouring; the graph alone allows 11 bases | [R33][r33] |
| Regions of the sphere where one base fails | convex, touch in points at most; **no bound**, also not with lower bounds on angles | [R33][r33], [R38][r38] |
| One ray against one base, by short contradictions | **false**: a graph with 11 bases on 29 rays where the least sum is 1.049 | [R38][r38] |
| Greedy table with larger neighbourhoods, local averages | **no gain**, by hand: only rings of five could change it | [R32][r32] |
| Stresses | Conway-Kochen has exactly one position (exact); no bound | [R32][r32] |
| Topological Hall theorem | about eight bases at most | [R29][r29] |
| The field of the coordinates | **theorem**, in Lean over Q: a second position or arithmetic at 2; no bound | [R30][r30], [R31][r31] |
| A loose base with one outside neighbour per ray | open; needs three rays that are always 1, in four cases; it exists in systems from 33 rays on | [R28][r28] |
| Exchanging rays in a smallest system | the graph does not show which exchange works; Peres resists four for three | [R27][r27] |
| Case trees | **at least six leaves** for every system, six for Conway-Kochen; that six leaves need 31 rays is open | [R27][r27] |
| A ring of five bases with six loose ones | no proof: false for graphs, numerically true in space | [R26][r26] |
| Approximate orthogonality | not practical: rays on a cone are uncolourable at small tolerance | [R8][r8], [arithmetic.md](writeup/arithmetic.md) |

Looking for a smaller system
----------------------------

| idea | outcome | notes |
|------|---------|-------|
| Other number fields and master sets | nothing below 31 | [R2][r2], [constructive.md](writeup/constructive.md) |
| Gluing incidence theorems, closure under cross products | nothing up to 30 in 329,645 sets | [R4][r4], [R5][r5], [constructive.md](writeup/constructive.md) |
| Repairing Conway-Kochen or Peres | a system with at most 30 rays has at least 7 rays outside any copy of Conway-Kochen | [R9][r9], [constructive.md](writeup/constructive.md) |
| Lowering the error of near misses | nothing; weak evidence | [R10][r10], [constructive.md](writeup/constructive.md) |
| Surplus of orthogonal pairs as a guide | leads away from the known systems | [R14][r14] |
| Lowering the number of colourings | finds Conway-Kochen by itself, not Peres; nothing on 28 to 30 rays | [R14][r14] |
| Lowering the share of arrows or wedges that work | finds Conway-Kochen by itself in minutes, not Peres; nothing on 28 to 30 rays | [R22][r22] |
| Moving a flexible system until rays coincide | finds Conway-Kochen; nothing below 31; not every motion ends in a coincidence | [R16][r16], [R17][r17] |
| Systems that contain the 13 rays of Yu and Oh | **none up to 29 rays** without a superfluous ray; no bound; no proof that a small system must contain them | [R19][r19], [R20][r20], [R28][r28] |
| Uncolourable by counting alone | exist with 136 rays; far too large | [R19][r19] |
| Turning a system into one with the 13 rays | does not work by moving, dropping pairs or identifying rays | [R20][r20] |
| The 13 rays recognised by four pairwise short conflicts | **theorem** by hand (math-model 016): four such rays are the diagonals of a cube and the other nine follow; no proof that a small system must have them | [R41][r41] |
| Folding: identify two rays and close up | nothing below 31 from 650 real sets; not finished | [R17][r17] |
| Only structures with a hub base | nothing up to 28 rays, in 5 CPU-hours; no bound, unreviewed | [R14][r14] |

The notebook
------------

![The thirty rounds from 18 to 29 December and the bound over time: 25, 26, 27, 28, 29](writeup/img/rounds.svg)

| round | date (December 2026) | subject |
|-------|------|---------|
| [R1][r1] | 18 | first ideas, census of the search, symmetric search, types, embeddability |
| [R2][r2] | 18 to 19 | six threads from left field; list of paths to follow |
| [R3][r3] | 19 | outcomes of those paths; ten bases; signs; end of order 26 |
| [R4][r4] | 19 | Lean proofs; sharper inequality; cost of order 27 |
| [R5][r5] | 19 to 20 | topology, primes, rigidity, finite fields, generators, 2-adic tower |
| [R6][r6] | 20 to 21 | number of bases; sparse structures |
| [R7][r7] | 21 | reassessment: degree rule, audit, new solver |
| [R8][r8] | 22 to 23 | approximate orthogonality |
| [R9][r9] | 22 | neighbourhood of the known systems; gadgets |
| [R10][r10] | 22 | near misses; cells |
| [R11][r11] | 22 to 23 | review of the new solver; end of order 27 |
| [R12][r12] | 23 | order 28: timing the sparse structures |
| [R13][r13] | 22 to 23 | units between a piece and a base |
| [R14][r14] | 25 | hub bases; surplus; sparse structures of order 28 again; better bow-tie covers |
| [R15][r15] | 25 | must a ray lie in three bases? greedy and matching rules on flat sets |
| [R16][r16] | 25 | properties of a smallest system; what was known; proofs by rotation |
| [R17][r17] | 25 | motions; the rule of 23; the 13 rays of Yu and Oh; ten left-field agents |
| [R18][r18] | 25 | a list of 35 proposals; ten started |
| [R19][r19] | 25 | ten of them worked out; systems with the 13 rays up to 28 |
| [R20][r20] | 25 to 26 | last step in Lean, checked searches, other seeds, complex rays |
| [R21][r21] | 26 | the covering conjecture and its counterexample; few bases; types; ten proposals |
| [R22][r22] | 26 | colouring rules after the cover; triangle rules; ring test; faster solver |
| [R23][r23] | 26 | frame lemma, rules V and B; rules in Lean; the solver made faster and reviewed |
| [R24][r24] | 26 to 29 | the run of order 28, bound 29: time, slow structures, candidates, what to follow up |
| [R25][r25] | 28 | minimality with embeddability: two neighbours outside a base, turning the frame, pentagons, altitudes |
| [R26][r26] | 28 | what a base does: forced rays, when a base fits, needed bases, every ray in two bases |
| [R27][r27] | 28 to 29 | loose bases, Conway-Kochen as 13 + 18, case trees, angles forced by the colouring |
| [R28][r28] | 29 | three forced 1s in four cases; three squared cosines round a base; balance and loose bases; a stretched cube |
| [R29][r29] | 29 | chains between colourings, linked gaps, rings of bases, a ray in many bases as a switch |
| [R30][r30] | 29 | is a small system rigid; the field of the coordinates; 11 bases with loose ones |
| [R31][r31] | 29 | hand proofs of rounds 20 to 30 in Lean; an exact count of loose bases |
| [R32][r32] | 29 | cutting at a ray, forced 0s, covering a cap, extra right angles, ideas from other fields |
| [R33][r33] | 29 | one mistake and how it moves, islands, the pattern rule |
| [R34][r34] | 29 | hand proofs of rounds 32 and 33 in Lean |
| [R35][r35] | 29 | taking over the 1: a rule for all graphs; limits of the pattern rule |
| [R36][r36] | 30 | the cap rule: one inequality for every ray |
| [R37][r37] | 30 | squeezing 11 bases: a formula, 31 extra right angles, the search |
| [R38][r38] | 30 | all angles at once: the interval test, three halves, false statements, ten bases on 25 rays |
| [R39][r39] | 30 | rings of five: three linear rules exclude all graphs at hand, but one was built that passes; they see three colours |
| [R40][r40] | 30 | one group for space and colours |
| [R41][r41] | 30 | thirteen structures left: at most one ray in three bases, 32 to 38 extra right angles, quarter turns |
| [R42][r42] | 30 | nine structures left; twelve rays off three planes; joined bases; rings of six |
| [R43][r43] | 31 | the space of all bases: directions as loops, the 45 degree colouring as a tube, rings that move the axes |

New work: add a file for the round and a line in the tables above, and
the same in the lists `IDEAS` and `ROUNDS` of `writeup/figures/indexes.py`,
which draw the two figures on this page.

[r1]: notebook/01-ideas-and-census.md
[r2]: notebook/02-left-field.md
[r3]: notebook/03-paths.md
[r4]: notebook/04-sharper-inequality.md
[r5]: notebook/05-more-left-field.md
[r6]: notebook/06-number-of-bases.md
[r7]: notebook/07-reassessment.md
[r8]: notebook/08-tolerance.md
[r9]: notebook/09-known-systems-and-gadgets.md
[r10]: notebook/10-near-misses.md
[r11]: notebook/11-solver-review.md
[r12]: notebook/12-order-28-timing.md
[r13]: notebook/13-units.md
[r14]: notebook/14-hubs-and-covers.md
[r15]: notebook/15-flat-systems.md
[r16]: notebook/16-minimal-systems.md
[r17]: notebook/17-motions-and-left-field.md
[r18]: notebook/18-proposals.md
[r19]: notebook/19-ten-ideas-worked-out.md
[r20]: notebook/20-checked-searches.md
[r21]: notebook/21-the-covering-conjecture.md
[r22]: notebook/22-colouring-rules.md
[r23]: notebook/23-sharper-rules.md
[r24]: notebook/24-the-run-of-order-28.md
[r25]: notebook/25-minimality-and-the-sphere.md
[r26]: notebook/26-what-a-base-does.md
[r27]: notebook/27-loose-bases-and-angles.md
[r28]: notebook/28-three-forced-ones.md
[r29]: notebook/29-chains-and-switches.md
[r30]: notebook/30-rigidity-and-loose-bases.md
[r31]: notebook/31-hand-proofs-in-lean.md
[r32]: notebook/32-forcing-a-zero.md
[r33]: notebook/33-the-pattern-rule.md
[r34]: notebook/34-more-proofs-in-lean.md
[r35]: notebook/35-taking-over.md
[r36]: notebook/36-the-cap-rule.md
[r37]: notebook/37-squeezing.md
[r38]: notebook/38-all-angles-at-once.md
[r39]: notebook/39-rings-of-five.md
[r40]: notebook/40-one-group.md
[r41]: notebook/41-thirteen-structures-left.md
[r42]: notebook/42-nine-structures-left.md
[r43]: notebook/43-the-space-of-bases.md
