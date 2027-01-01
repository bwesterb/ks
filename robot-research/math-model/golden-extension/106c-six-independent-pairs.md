# Six independent choices at the golden poles

Take the thirteen rays \(P\) of
[105b](../local-freedom/105b-first-irrational-angle.md) with any
colouring of \(P\). At unselected poles take \(m\) mixed pairs,
each a pair of outsiders forming a basis with its assigned pole.
Poles can repeat. Assume all endpoints are distinct and there is
no triangle among the endpoints.

**Theorem, computer-assisted.** For \(m\le6\) one can select
exactly one endpoint of each pair, with the selections pairwise
nonperpendicular. For \(m=7\) this can fail, but **every endpoint
of any such failure is defined over \(\mathbb Q(\phi)\)** in the
coordinates of 105b. There are exactly 24 possible sets of
distinct assigned poles at failure with seven pairs.

This statement concerns independent choices on the endpoints.
To combine the result with preselected rays one first needs both
endpoints of each remaining pair to be available, as in
[106b](106b-the-thirteen-golden-planes.md). No assumption is
made here about extra neighbours in \(P\).

## 1. Minimal graphs

Take a failure minimal under deletion of pairs and let \(H\) be
the graph on its endpoints. This is the method of
[049r](../fields/049r-six-independent-pairs.md), with an extra
algebraic filter. We use the following necessary conditions.

* The graph is connected, since different components could be
  solved separately. It has minimum degree two, since a leaf
  could always be selected after solving the other pairs.
* It contains neither triangles nor four-cycles. The first is a
  hypothesis and the second follows from uniqueness of the common
  perpendicular.
* There is no independent set of \(m\) vertices. Such a set would
  meet each edge of the designated perfect matching. Deleting the
  ends of any matched edge must leave an independent set of size
  \(m-1\).
* Adjacent endpoints on different pairs must have distinct and
  nonperpendicular poles by uniqueness of the mate and the
  four-cycle condition. Endpoints with a common neighbour in
  \(H\) also cannot have the same pole.

The checker tries every graph and perfect matching satisfying
these conditions through fourteen vertices. Each time it assigns
a pole to a pair it retains the list of colourings of \(P\)
omitting all poles assigned so far. The list has thirty members
at the start and must stay nonempty.

## 2. A necessary congruence without choosing a root

Use \(K=\mathbb Q(\phi)\), \(\phi^2=\phi+1\), and the metric of
[106](106-a-basis-after-conjugation.md). Choose the first endpoint
in its pole plane as \(sA+tB\) for independent \(A,B\) over
\(\mathbb Z[\phi]\). Continuing across the matching and the other
edges, each new endpoint is determined by one old neighbour and
its own pole. Their common perpendicular has coordinates linear
in \(s,t\) with coefficients still in \(\mathbb Z[\phi]\).
At an actual placement no such cross product vanishes.

Each edge must give a zero dot product. This yields a matrix
\(M\) with three columns and

\[
                 M(s^2,st,t^2)^T=0.
\]

Thus all three-row determinants vanish. Every cross product
\((u,v,w)\) of two rows satisfies \(uw=v^2\), including the
zero cross product. These are polynomial identities in the
entries of the matrix. They can be tested after substituting

\[
      \phi\longmapsto 228804\pmod {1000039}
\]

since the image satisfies the defining quadratic. This reduction
does **not** require reducing the real parameter \([s:t]\).
The checker also verifies that reduction preserves exactly the
23 perpendicularities of \(P\) used in assigning poles.

For each survivor a second calculation over \(K\) chooses a
fresh spanning tree starting at vertex 0. At least one edge
equation is nonzero in every case. Solve that quadratic including
the point at infinity. For a nonsquare discriminant use one of
the two conjugate roots, since all equalities and inequalities
of rays and all perpendicularities are preserved under their
exchange. Check every assigned pole, all edges, nonedges and
distinctness exactly.

## 3. Counts and verification

The column headed assignments counts full pole assignments
before the congruence. All columns after the first two count
labelled tests and may include equivalent placements.

| Pairs | Graphs | Matchings | Assignments | Pass congruence | Geometric |
|---:|---:|---:|---:|---:|---:|
| 1–4 | 0 | 0 | 0 | 0 | 0 |
| 5 | 10 | 31 | 168,042 | 0 | 0 |
| 6 | 239 | 261 | 8,684,050 | 366 | 0 |
| 7 | 14,551 | 4,515 | 580,246,940 | 7,468 | 108 |

The 108 geometric rows represent five graphs on the endpoints.
All their coordinates are over \(K\). The 24 pole sets count
the unions of assigned labels, ignoring repetitions.

Run [pairs.py](pairs.py) and [pair_screen.cpp](pair_screen.cpp)
with assertions enabled and signed-overflow checking. The
generator reuses [047](../interior/generate.cpp), adding the
triangle exclusion and outputting every order through fourteen
at minimum degree two. The linear forms in the modular test
use degree-two arithmetic on residues, stored in signed
64-bit integers.

    work="$HOME/tmp"
    export TMPDIR="$work"
    python3 -B pairs.py --generator > "$work/golden-graphs.cpp"
    g++ -std=c++20 -O3 -march=native "$work/golden-graphs.cpp" -o "$work/golden-graphs"
    g++ -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
        -fno-sanitize-recover=all pair_screen.cpp -o "$work/golden-pairs"
    python3 -B domination.py > "$work/golden-data"
    { head -n 13 "$work/golden-data"; "$work/golden-graphs"; } \
        | "$work/golden-pairs" | python3 -B pairs.py
