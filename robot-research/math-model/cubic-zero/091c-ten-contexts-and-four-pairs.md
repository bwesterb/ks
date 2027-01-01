# A unique ten-context obstruction on eighteen active rays

Fix a real ray X in dimension three. Let A consist of distinct
rays different from X and nonorthogonal to X. Call these rays
active. Impose every perpendicular pair in A, and ask for an
independent set hitting the following contexts.

* Take every orthogonal triple in A.
* Specify k perpendicular pairs in A whose planes contain X.
  Each must be hit too.

**Theorem, computer-assisted.** Suppose there are at most ten
contexts in total and k ≤ 4. Through eighteen active rays the
only obstruction, up to relabelling and an orthogonal
transformation, is **exactly the eighteen active rays and pole
of [091](091-ten-bases-forcing-zero.md)**. It has six active
triples and four specified pairs. With k ≤ 2 there is no
obstruction even on nineteen active rays.

This is a statement about one prescribed choice. The obstruction
cannot itself yield a KS family just by adding the pole and rays
perpendicular to it. This gives a degree bound in §3.

## 1. Minimal requirements

Suppose no independent set hits all contexts. Pass to a smallest
subset of active vertices with this property, keeping every
surviving context. Keep all its triples, drop pair requirements
until each is necessary, then minimise the other perpendicular
edges while always keeping the edges of required contexts.
Removing a vertex and its contexts now permits a selection, as
does omitting any one pair requirement. Every vertex is covered
since an uncovered vertex could be left at zero.

At least nine contexts remain by
[027c](../zero-arcs/027c-nine-required.md). Indeed complete each
specified pair with its normal, which lies in X⊥, and prescribe
X at one. Use only these completions and the active triples as
required bases. Repeated normals are allowed. A colouring
restricts to an independent transversal on the active rays.

Up to fifteen vertices [028b](../active-audit/028b-context-search-and-rigidity.md)
requires seven triples and four pairs. At sixteen the search of
[030](../active-extension/030-seventeen-nonorthogonal.md) leaves
seven triples and five pairs. Both exceed ten.

## 2. The remaining searches

Use [classify.cpp](../active-audit/classify.cpp) as in 028b.
The k pairs are disjoint since the mate of either endpoint is
determined by projecting X into its perpendicular plane. No
active triangle contains a pair, as its third ray would be
perpendicular to X. Grow the active triangles starting from
these pairs. The search for other edges need only start at a
covered pattern of nine or ten contexts, and triangle growth
can stop at ten. The checks of 028b, including the directed
order on pair endpoints, are otherwise unchanged.

As in [030c](../active-extension/030c-eighteen-nonorthogonal.md)
give each pair its own formal normal and join the normals to
the pole. Group the first survivors by full adjacency matrices
in a refinement order, distinguishing the three kinds of
vertices. Test squared-cosine intervals at depth 34. Neither
interval stage requires distinctness of the formal normals.

| Active rays | Range of k | First survivors by (k, contexts) | Grouped | Remaining |
|---:|:---|:---|---:|---:|
| 17 | 0–4 | (4,9) 177, (4,10) 70 | 69 | 0 |
| 18 | 0–4 | (3,9) 7, (3,10) 2, (4,9) 2391, (4,10) 880 | 857 | 1 |
| 19 | 0–2 | none | 0 | 0 |

For nineteen the counts are 35,910 covered patterns,
42,974,646 search nodes, 1,830,273 minimal covers and
1,148,173 initial geometry tests.

The last matrix on eighteen is the one in 091 with only
(16,21) omitted. In particular X belongs to each of the four
specified planes. The calculation of
[091b §§1–2](091b-fields-of-the-marked-system.md) uses only
these four containments and the active graph. It fixes all
active rays and X, and thus also forces all four normals to
be distinct. Pair (16,21) follows automatically. The ten
contexts and eighteen vertices already use the full allowance,
so there is no choice of additional active vertices or
required contexts in the equality case. Conversely 091 §2
establishes the obstruction.

## 3. Application to a KS family

Suppose a real KS family has N ≤ 30 rays and T geometric bases,
and X occurs in exactly T−10 of them. This is the extremal
multiplicity allowed by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
Let d be the perpendicular degree of X, and k the number of
the ten bases away from X meeting X⊥. Then

    d ≤ N−20,         and if k ≤ 2 then d ≤ N−21.

Indeed at least six bases miss X⊥ by
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md),
so k ≤ 4. Each basis away from X contains at most one neighbour
of X, since a perpendicular pair in X⊥ would complete with X.
Thus requiring X at one gives precisely the ten contexts above
on N−1−d active rays. An independent transversal would give a
colouring. At eighteen or fewer the unique obstruction has all
four normals present. By [091 §4](091-ten-bases-forcing-zero.md)
it admits a colouring with X zero even after adding arbitrary
further rays in X⊥. The bound for k ≤ 2 follows directly.

In particular **equality r(X) = T−10 requires T ≤ 15**, since
2r(X) ≤ d. At T = 15 equality needs N = 30, degree ten, and
k = 3 or 4. The ten neighbours are the five pairs of mates.
In a ray-critical family each has at least three neighbours,
and none can occur three times. Otherwise the degrees in a
basis through X sum to at least 10+6+3, exceeding 18 by
[047f](../interior/047f-fourteen-interiors.md). Thus exactly
three or four different mates occur twice in this case.

## 4. Reproduction

Run [small_contexts.py](small_contexts.py) in this directory
with assertions enabled and a C++20 compiler.

    python3 -B small_contexts.py

For the first two rows one can also supply the complete
classifier logs from the larger searches through k = 4,
as in 030c and [056bi](../base-types/056bi-two-zero-cost.md),
using `--logs17` and `--logs18`. Filtering by the number of
contexts after the first geometry test gives the same inputs.
The other perpendicular edges are outside all triangles, so
the context count is recoverable from each recorded graph.
