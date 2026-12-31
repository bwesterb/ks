# Trying the rank-seven theorem before solving for the angles

**Verdict.** The missing-cubic test is a valid necessary
condition and finds direct obstructions on some finished
graphs. On the available sample of partial searches on 29
rays, the stronger version rejected **four of 2,250** nodes.
This is too little to recommend a scan of all six-frame sets
inside the current solver.

## 1. Two finite tests

Use a partial perpendicularity graph with a specified complete
list of geometric bases, as in the extra-pair search. Each
known extra perpendicular pair determines a frame by completion.
We need only its two incident original rays. Call the original
triples listed frames. The original rays are distinct and no
two frames sharing a ray can coincide, since any resulting new
triangle of original rays would have to be listed.

Mark any set of at most six frames. In dimension three some
nonzero harmonic cubic C pairs to zero with every one of them.
Whenever a ray belongs to two distinct marked frames, declare
the ray special and mark **all** its incident frames, including
the ones known only by a pair. This is sound by the two-plane
argument of [067](067-seven-independent-frames.md). Repeat
until stable.

Two different certificates can now be checked.

1. If all listed frames are marked, [067i](067i-seven-listed-bases.md)
   gives an independent selection hitting all of them. Thus this
   node cannot yield a KS system with the specified basis list.
2. If the special rays cannot be placed in any of the following
   models, the graph has no placement at all, by
   [067d](067d-ten-special-rays.md) and
   [067g](067g-the-three-leaf-star.md).
   * A subset of the Petersen graph.
   * A subset of the seven-vertex graph consisting of three
     paths of length two from one centre to three different
     corners of a triangle, with distinct intermediate vertices.
   * A subset of the pole and its equator for a zonal cubic.
     Off the pole there is only a matching, and the pole if
     present is perpendicular to every other special ray.

A pair not yet present is forbidden if a path of length two
already joins it, because the resulting triangle is absent
from the specified list. A path of length three rules out a
new edge by uniqueness of the common perpendicular. We also
use explicitly forbidden pairs when supplied. For each of the
two finite models, check for an injection preserving known
edges and forbidden pairs. In the zonal case try the matching
alone, then each possible pole. Undecided pairs impose no
condition other than those of the model.

The first test uses uncolourability. The second uses only real
placement. Both are sufficient rejection tests. Passing them
does not imply a compatible choice of cubic for all the local
tests, or even a placement.

## 2. Measurements

The first rows are the [interval-test inputs](../../experiments/interval-test/README.md).
The columns count rejected graphs for the two tests separately.
Every first-test rejection was also a second-test rejection in
these runs.

| Input | Allowed seeds | Graphs | All listed marked | No special-ray model |
|---|---|---:|---:|---:|
| real.g6 | listed | 50 | 0 | 0 |
| angle-passes.g6 | listed | 49 | 0 | 0 |
| eleven.g6 | listed | 232 | 34 | 118 |
| eleven.g6 | including pairs | 232 | 42 | 134 |

The next experiment uses 15 structures on 29 rays, each with
150 saved partial assignments from the extra-pair search. Here
pairs were allowed as seeds. The first test found no rejection.
For the second test, the positive graph includes the implied
nonedges above, while the last column uses the recorded
negative decisions as well.

| Bases | Nodes | Positive graph | With negative decisions |
|---:|---:|---:|---:|
| 12 | 600 | 1 | 1 |
| 13 | 900 | 1 | 3 |
| 14 | 750 | 0 | 0 |

The finished examples with eleven bases are an easy target.
The preliminary nodes are the more relevant measurement for
the current bottleneck. These are sample counts, without any
weighting by the remaining cost below a node.

## 3. Replay

Run `python3 -B six_seeds.py` with assertions enabled and a
C++20 compiler. The [C++ scan](six_seeds.cpp) tries seed sets
in increasing order, skipping frames already marked.
The [Python driver](six_seeds.py) verifies every reported
certificate with ordinary sets and a separate model search.
The results agree with both g++ and clang++.

To add the local solver trails pass `--trails`. This uses
`$KS_RESULTS/agents/ring5/SEARCH` with default root
`~/ks-results`. The inputs are `a/st/T.I` for the base
structures and `b/smp.T.I` for their partial assignments.
These optional inputs are outside the repository.
