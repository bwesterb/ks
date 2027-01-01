# Nineteen nonorthogonal companions at every real ray

**Theorem, computer-assisted.** In any finite uncolourable
system of N distinct real rays in dimension three,

    Δ ≤ N−20.

Here Δ is the maximum degree counting **all** perpendicular
pairs. Equivalently, every ray has at least **nineteen other
rays nonorthogonal to it**. Neither criticality nor a bound
on the number of bases is assumed.

More generally, for **any** direction v, at least nineteen
rays lie outside both v and its perpendicular plane. If v
was absent, adjoin it and all its geometric constraints.
This preserves uncolourability and does not change the
count in question.

| Rays | Maximum degree | Maximum number of bases at one ray |
|---:|---:|---:|
| 28 | 8 | 4 |
| 29 | 9 | 4 |
| 30 | 10 | 5 |
| 31 | 11 | 5 |

On 30 rays, five bases at one ray would leave it no further
perpendicular neighbours. Each basis at a fixed ray uses
two distinct neighbours.

## 1. Which contradictions are still needed

Take all geometric constraints. Fix a member v and call
rays perpendicular to it horizontal. The remaining rays,
other than v, are active. By
[030c](030c-eighteen-nonorthogonal.md) there are at least
eighteen active rays. Suppose there are exactly eighteen.

At v one, all horizontal rays have value zero. Require a
selection on every active orthogonal triple and also on
every active perpendicular pair whose plane contains v,
even when the pair's normal was absent. These are the
contexts. A pairwise nonorthogonal selection meeting them
all would give a colouring. By
[030d](030d-eighteen-active-reduction.md) the contradiction
requires **all eighteen vertices**.

Keep every active triangle, then minimise the list of
required pairs and then the extra active perpendicularities.
The latter are edges outside the retained contexts. The
pairs form a matching since the partner of x in a pair is
the projection of v onto x⊥. As in
[028b](../active-audit/028b-context-search-and-rigidity.md),
the graph contains no four-cycle, and every edge outside
the contexts is outside all triangles in the retained graph.
Every vertex is in a retained context or it could be put
at zero. Removing any vertex with all contexts through it
leaves a problem admitting a selection. The same holds for
removing a retained pair requirement while keeping its edge.

Let k count the retained pairs and T the retained contexts.
If T ≤ 10, [091g](../cubic-zero/091g-ten-contexts-through-eighteen.md)
forces the configuration of [091](../cubic-zero/091-ten-bases-forcing-zero.md).
By §4 there, all eighteen active rays, v and **arbitrarily
many** horizontal rays still admit a colouring with v zero.
This also covers missing normals by restriction. So we may
assume T ≥ 11. The check of 091g uses the active enumeration
only through seventeen and its own bounded-context searches.

## 2. The remaining eighteen-vertex enumeration

Use [028b](../active-audit/028b-context-search-and-rigidity.md)
and [030c](030c-eighteen-nonorthogonal.md), at size eighteen.
Start with k disjoint pairs, then insert triples only on
vertices pairwise at graph distance at least four. A bare
graph has all vertices covered. Continue inserting triples
after coverage as well. If a bare graph has T ≤ 10 we
need no search for extra edges on it. This skips just
that search, keeping every possible larger list of triples.

At a bare graph with T ≥ 11 apply the full classifier of 028b.
In particular, every selection meeting the bare contexts
must be blocked by some extra edge. Enumerate minimal sets
of such edges, apply the deletion and projection tests, and
attach a formal horizontal normal to each pair for the first
geometry test. The next table counts all bare graphs before
the T restriction and first survivors with T ≥ 11.

| k | Bare graphs | First survivors | After grouping and depth 34 |
|---:|---:|---:|---:|
| 0–4 | 1,442,629 | 867 | 60 |
| 5 | 1,443,992 | 11,275 | 198 |
| 6 | 1,162,954 | 18,406 | 242 |
| 7 | 452,130 | 3,940 | 65 |
| 8 | 64,050 | 0 | 0 |
| 9 | 1,590 | 0 | 0 |

As in 030c, group the 34,488 first survivors by entire
adjacency matrices after relabelling within the classes
of active vertices, formal normals and the pole. This
gives 13,191 representatives. The depth-34 interval
test on squared cosines leaves 565, including 1, 4 and
55 at k = 2, 3 and 4 respectively.

## 3. Giving v zero

Apply the extension test of 030d. For each independent
selection S hitting all the active triangles, try all
possible additional pair requirements on unmatched vertices.
A horizontal normal to a pair disjoint from S must receive
one. The horizontal normal perpendicular to a member of S
must receive zero. Include these normals whether or not
already present. The complete obstruction list consists of

* perpendicular members of S,
* perpendicular forced zeros among the horizontal rays,
* a forced one perpendicular to a member of S,
* perpendicular forced ones among the horizontal rays.

Without any of these, extend over the horizontal plane by
choosing one member per perpendicular pair consistent with
the prescriptions. The pairs are disjoint, and the third
test precludes contradictory prescriptions on one ray.
Then every basis is met. These tests cover additional
perpendicularities and coincidences of formal labels.

For each S test its possible conflicts by adding the edges
that would witness each one, applying the interval test
with all those edges imposed. If no conflict is possible
we have a uniform selection. Otherwise branch on combinations
of conflicts hitting every S, as in 030d. The latter test
allows different selections to work in different placements.

The counts are 395 at depth one, 154 at depth eight
and 16 closed by simultaneous conflicts. No representative
is unresolved. This contradicts uncolourability.

## 4. Replay

Use Python with assertions and a C++20 compiler. From this
directory run

    mkdir -p "$HOME/tmp"
    export TMPDIR="$HOME/tmp"
    python3 -B companions.py

[companions.py](companions.py) builds the classifier directly
from [classify.cpp](../active-audit/classify.cpp), counts T
from the bare edges and calls the existing interval and
extension checks. To save and reuse separate logs for
[051t](../connectivity/051t-four-and-five-horizontal.md),
choose a scratch directory and run

    mkdir -p "$HOME/tmp"
    export TMPDIR="$HOME/tmp"
    w=$(mktemp -d "$TMPDIR/ks-companions.XXXXXXXX")
    python3 -B companions.py --generate "$w"
    python3 -B companions.py --logs "$w"/part{0,1,2,3,4,5}

To split generation use `--part i` with each of 0 through
5 on the first command. These indices follow the table in
§2. All six logs are required for verification.

### Complete rerun

On 1 January 2027 the compact generation and verification
above finished for all six parts. The run counted 4,567,345
bare graphs and reproduced every entry of §2. For k = 6 the
five classifier counts were

    1,162,954   1,057,301,997   311,853,055   25,081,461   18,406.

All 18,406 survivor records at k = 6 and all 3,940 at k = 7
also matched the original T ≥ 11 records byte for byte.
Both the all-compact run and a verification combining the new
k = 6,7 logs with the original complete logs at the remaining
k gave 13,191 groups and the same final outcomes on 565 graphs,
with 395, 154 and 16 resolved as in §3. No incomplete stream
is needed for the result.

### Audit of the original inputs

The initial enumeration ran also on bare graphs with T ≤ 10.
Its k = 6 stream stopped during the last bare graph when
scratch storage filled up. We checked the following before
using it.

* Repeating bare generation alone, the disjoint union of
  six isolated pair edges and two isolated triangles occurs
  at position 1,162,954, the last graph. This graph has T = 8.
* Its first 616 output records in a separate run matched
  the original stream starting at line 528,903. From that
  line until the cut there were 481,076 complete records,
  all with T = 8. The earlier complete prefix supplies all
  18,406 records with T ≥ 11.
* We reran the grouping, interval and extension checks on
  precisely the T ≥ 11 records. The 565 graphs are also
  exactly the records with T ≥ 11 in the earlier list after
  the depth-34 filter.

The reproduction code above skips the low-context graphs
in the cover search and requires complete logs, with stream
errors and counts checked. It does not use a partial log.
