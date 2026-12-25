Tenth round (22 December): following the error to a smaller system
==================================================================

[index](../IDEAS.md) | [previous](09-known-systems-and-gadgets.md) | [next](11-solver-review.md)

Lab notes as written at the time; paths are relative to `robot-research/`.

Main session, about two hours on 3 to 4 cores; numerical, not reviewed.
Sources and logs in ~/ks-results/agents/nearmiss (NOTES.txt).

 * The remaining tolerance runs of the eighth round finished.  Least
   eps(G): 0.0421 among the first 506 order-27 candidates, 0.0633 at
   order 26, 0.0516 and 0.0073 among 665 symmetric candidates on 28 and
   30 vertices, 0.1604 over the 11,321 edge-critical graphs on 12
   vertices.  So b(eps) <= 27 for eps >= 0.0421 and <= 30 for eps >=
   0.0073, below the cone family.
 * The graph with 0.0073 (30 vertices, 66 edges) is a real near miss: 32
   starts give the same value, smallest angle between rays 19 degrees,
   all 66 edges off by the same 0.42 degrees.
 * Local search (`nm.cpp`): state = an edge-critical uncolourable graph
   with its best drawing, energy = root of the sum of squared inner
   products over the edges.  Move: remove up to 5 rays, add cross
   products until uncolourable, make critical, minimise.  Energy 0 would
   be a Kochen-Specker set, also when rays merge (collapse lemma).
     - Calibration: Conway-Kochen is rebuilt after removing 4 or 10 rays
       (1 minute each), not after 14 or 18 (4.5 minutes each).
     - Blind at 31, from unrelated graphs: energy 0.034, and a set with
       26 rays in common with Conway-Kochen, but never 0.
     - At 30: least energy 0.0387, a set with 26 rays of Conway-Kochen;
       many sets at 0.044 to 0.050 with 13 to 17 in common (10 for the
       0.0073 graph, whose energy is 0.049).
     - Moves that first remove rays until the rest is exact (`nm2.cpp`)
       got no further in four rounds of 4 minutes.
   Since the blind run misses the known zero at 31, finding none at 30 is
   weak evidence only.

![Least error reached by the local search: 0 is Conway-Kochen at 31 rays, 0.034 from unrelated graphs, 0.0387 at 30 rays](../writeup/img/descent.svg)

 * One cell per piece and Euler's formula (agent fejes, 22 December;
   ~/ks-results/agents/fejes, NOTES.txt; `writeup/cells.md`,
   `experiments/free-pieces/`).  Gives at most 10 bases; nothing proved.
     - At t = 1/2 a base leaves 8 cusped pieces of 0.19057 sr; T bases
       need an average cell below 82.4, 74.9, 68.7, 63.4% of a piece for
       T = 10, 11, 12, 13.
     - Largest geodesic polygon in a piece (exact, Gauss-Bonnet; Monte
       Carlo agrees): 76.9, 89.9, 94.3, 96.4% for 3, 6, 9, 12 sides.
       With 6 sides on average: 73.4 pieces, T >= 10.
     - Not valid as stated: a cell must follow its piece's concave side
       where the piece covers alone, and with curved sides a cell with 3
       neighbours can be the whole piece (hand argument).
     - Free pieces (numerical, 400,000 grid points): 72, 76, 80, 84, 86,
       88 leave 6.8, 4.2, 2.0, 0.48, 0.23, 0.03% uncovered; 92 cover the
       grid, margin 0.02 degrees, not certified.  Ten whole bases leave
       8%.  So single-piece arguments cannot give 12 bases; 11 has about
       2% to spare, which the optimiser may not resolve.
     - A 4,000-point grid is covered by 80 pieces: artefact, the spikes
       pass between the points.
