# Two holes force two orders on each class

Work with distinct real rays in dimension three. Impose at most one
selection on every perpendicular pair and exactly one on every
geometric basis. A system is flat here if every ray belongs to one or
two bases. A hole in a proper three-labelling is an unlabelled ray.

**Reduction.** A flat uncolourable system on 29 rays has a proper
three-labelling off two holes, at least one of them shared, with the
following additional properties.

* The signs of the determinants of all two-edge paths obey the linear
  conditions in §2 for a common orientation of the rays.
* In each label class the rays have **two total orders**. For a pair of
  rays in the class, the signs of certain dot products restrict whether
  the two orders agree or disagree and in which direction. Both lists
  of forced comparisons in §3 must be acyclic.

Both tests use only the graph and signs. They also work on 30 covered
rays with at most 68 perpendicular pairs. In a control set where 19 flat
graphs on 30 rays pass both sign tests of [057zzaj](../path-signs/057zzaj-signs-and-rank.md),
the two orders and the new determinant conditions leave 14. This is
a way to exclude proposed hole positions and labellings. I do not have
a proof that the two holes can always be repaired.

## 1. Which two holes?

Use a generic orthonormal reference frame. Tentatively label each ray
by the index of its largest absolute coordinate. Within each label
erase any ray having a perpendicular neighbour of smaller score, where
the score is the sum of the two smaller absolute coordinates divided
by the largest. This leaves a proper labelling.

By [062e](../frame-cover/062e-prescribing-a-hole.md) and
[104c](../projective-incidences/104c-seventy-two-by-pentagons.md), on
29 covered rays there are at most 72 pairs and the mean number erased
is at most 2.977022. On 30 covered rays with at most 68 pairs the mean
is below three too. Thus there is a positive-measure set of frames
with at most two erasures. We may exclude any finite collection of
nongeneric equalities of measure zero.

At each basis the number of missing labels equals the number of
erasures there. In an uncolourable system each label must be missing
at least once. Flatness now forces exactly two holes and at least one
shared hole. The patterns of missing labels are those of
[049zzp](../fields/049zzp-two-omitted-rays.md). In particular filling
the holes without changing any existing label never works in a KS
system. A hole with a free label could be filled, leaving at most
two failures over all bases.

The path shape of [094c](../loose-thirteen/094c-three-paths-and-a-cycle.md)
uses **thirteen bases**. The two-order argument leaves the number of
bases free.

## 2. Signs at the middle of a path

Use unit vectors, orienting each labelled ray toward its labelled
axis. Use a right-handed reference frame and cyclic indices a,b,c.
For any middle ray x, suppose y,z are neighbours labelled b,c
respectively. Then

    sign det(y,x,z) = −sign(xₐ).

Indeed the a-component of y × z is strictly positive by the two
dominance conditions. And x is parallel to y × z. Thus all these
determinants have the same sign even if **x is a hole**. When x has
label a the sign is negative.

For the calculation start with the signs of the wedges
W(i,j) = det(i,x,j) from 057zzaj. There is at most one middle ray for
each pair of endpoints. On a three-edge path i,x,y,j,

    D(i,j) = i·j = W(i,y) W(x,j).

This follows by projecting i,j onto the common third axis of x,y.
Require agreement between all such paths, including the prescribed
positive sign on returning to i. This is the path parity test of
057zzaj. It recovers the signs of the dot products having a path
witness. Other signs may remain unknown.

For each sign solution modulo vertex reversals, introduce one reversal
bit per vertex. A wedge changes sign by the sum of the three bits
modulo two. Hence the new requirement at each x is affine. Orientations
of holes can stay fixed because the bit at a hole cancels when comparing
two wedges there. We can also fix one reversal bit in each of two
different labels. Reversing the signs of two reference axes preserves
handedness and permits both choices independently.

## 3. Comparing two rays with the same label

Write the coordinates in order a,b,c. Divide a ray of label a by its
positive a-coordinate, giving

    x = (1,p,q),        |p|, |q| < 1.

The two orders sort these rays by p+q and p−q respectively. For
another ray x′ of the same label write P = p′−p, Q = q′−q. Ties
|P| = |Q| can be excluded. They put the fixed nonzero cross product
of x and x′ perpendicular to a sum or difference of two random axes.

**If |P| > |Q|** then the following statements hold.

1. The two orders agree on x,x′.
2. There is no common neighbour labelled b.
3. For every b-neighbour y of x, the sign of D(x′,y) is sign P.
   For every b-neighbour y′ of x′, the sign of D(x,y′) is −sign P.

Indeed y can be rescaled to (s,1,t) with |t| < 1. Subtracting the zero
dot product at x gives P + t Q, which has sign P. Reversing the pair
gives the second sign. This also excludes a common b-neighbour.

**If |Q| > |P|** then the orders disagree. Statements 2 and 3 hold
with c replacing b and Q replacing P. The p+q order uses sign Q and
the p−q order uses its negative.

Consequently any common c-neighbour forces agreement, any common
b-neighbour forces disagreement. Even with neither common neighbour,
two known opposite signs among the proposed comparisons in one
coordinate exclude that coordinate. If neither coordinate can
dominate then the labelling fails. If options remain, keep any
comparison in either order that is the same in all options.
A directed cycle of such comparisons is another obstruction.

Thus a useful version of the test ignores all the unknown dot
products. No choice of their values can undo one of these
contradictions. The program uses only this necessary test, without
searching for simultaneous completions of the two orders.

## 4. Controls

Counts are input rows. Take the covered flat uncolourable graphs
from [the candidate lists](../../data/README.md) at orders 25 to 28
and the intermediate symmetric file 'big30.g6'. Add 'angle-passes',
'built' and 'eleven' from the [interval tests](../../experiments/interval-test/README.md)
and the [29-ray counterexample](../../experiments/ring-of-five/README.md).
The program checks uncolourability by branching on an unhit basis
and trying each available ray. No isomorphism reduction between files
is assumed.

Discard minimum degree below three, as a degree-two ray on a basis
can always be restored according to its mates. At order 30 restrict
to at most 68 edges, so that §1 applies. 'Abstract' counts those
with any proper labelling after two omissions. 'Parity' counts those
passing the old path parity equations. The last three columns require
both earlier tests and successively the new wedge conditions, the
pairwise comparisons and acyclicity.

| Order | Flat KS graphs | Degree ≥3 | In range | Abstract | Parity | Wedges | Pairs | Orders |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 26 | 935 | 935 | 935 | 935 | 10 | 6 | 0 | 0 |
| 27 | 49 | 49 | 49 | 49 | 0 | 0 | 0 | 0 |
| 28 | 12,347 | 12,347 | 12,347 | 12,347 | 11 | 4 | 0 | 0 |
| 29 | 283 | 239 | 239 | 235 | 0 | 0 | 0 | 0 |
| 30 | 2,275 | 2,275 | 2,191 | 2,122 | 48 | 29 | 15 | 14 |

Here 'flat KS graphs' denotes the abstract uncolourable inputs. The
samples at orders 29 and 30 are incomplete. In particular every
order-29 input in range already fails path parity. The gain over
both earlier sign tests is on order 30. On these controls all 14
survivors pass the separate test of an edge against a basis from
057zzaj §3. The latter test alone after parity leaves 19.
Nothing here certifies an embedding for any survivor.

**Conway–Kochen.** Its 31 rays have **71 pairs**, within the pair
budget at 29. One hole is attainable even by dominance in an actual
frame. Take the [integer coordinates](../../experiments/local-minimality/ck31.txt)
and these three axes, each divided by 25.

    (−15, 0, 20)    (16, −15, 12)    (12, 20, 9)

The only equal-label edges in zero-based indexing are 15–2 and
15–6. Removing ray 15 gives the labelling. The same order tests
allow all 16 abstract one-hole labellings up to label permutations,
in agreement with the count in [060h](../holonomy/060h-six-alternating-paths.md).
Thus just the budget of 72 and the existence of the two orders do
not force repair. Flatness enters the two-hole conclusion in §1.

## 5. Replay

From this directory use standard Python with assertions and a C++20
compiler.

    python3 -B replay.py

The [driver](replay.py) reuses the definitions before main in
[sign_rank.cpp](../path-signs/sign_rank.cpp) and builds
[orders.cpp](orders.cpp) in a fresh directory under ~/tmp.
A labelling search always branches on the vertex with the largest
number of forbidden labels first, breaking ties by degrees. Unused
labels are interchangeable. The two tests on comparisons first
check each pair separately and then remove sinks to test acyclicity.

Standard output contains the 14 surviving graph6 rows. Standard error
includes an extra column after 'Parity' giving the intersection with
'Abstract', equal to 'Parity' in each row, and a final column counting
the old edge-against-basis survivors. The additional order-31 row
uses the one-hole test.
