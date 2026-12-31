# Classifying an essential basis with six disjoint bases

**Theorem, computer-assisted.** On a set X of distinct real rays
in dimension three impose all perpendicular pairs and a list of T
positive requirements, each prescribing a 1 in an orthogonal triple.
Assume X is uncolourable. A listed basis B is essential if dropping
just its positive requirement allows a colouring.

If exactly six listed bases are disjoint from an essential B, then
X contains one of the following systems with B as coordinate frame,
up to permutations and reflection of axes.

* [Peres 33](../../experiments/local-minimality/peres33.txt), with
  at least the thirteen indispensable positive requirements.
* The [rigid cubic 39](056c-a-rigid-cubic-example.md), with all
  sixteen of its positive requirements.

Both examples attain equality. In the ray-critical case X must
itself be one of the two systems. In particular **an essential basis
leaves at least seven listed bases through order 32, or whenever
T ≤ 12**. The first bound applies to each basis with a private ray
in a ray-critical system by [056b](056b-deleted-basis-types.md).
In an inclusion-minimal uncolourable list every basis is essential.

A second conclusion is **at most one listed basis with six
disjoint listed bases**, at any order, even allowing redundant
requirements. The general bound of six in
[056](056-six-after-deleting-a-basis.md) is sharp.

## 1. Three contacts that cannot be omitted

Fix B as frame and use the notation of 056. The remaining triples
are interior triples and side bases. A side base of label i has
one ray on the plane Hᵢ perpendicular to axis i.

Every label occurs. This follows by the argument in
[049b §1](../fields/049b-the-field-of-squared-cosines.md).
Colour X with just the positive requirement on B dropped. All
three axes are zero. Switch one axis i to one and erase all its
neighbours. Some base must have lost its selection. It cannot
contain i, nor can it contain another axis j. In the latter case
its lost ray would have been perpendicular to both i and j, hence
the third axis, which was zero. Therefore a disjoint base uses a
neighbour of i.

In fact the classification holds with this contact condition
replacing essentiality. The frame can even be absent initially.
Adjoin its axes and their triple for the search, retaining the
existing list of triples avoiding the axes. We will see that
uncolourability already requires the frame to be listed.

Write g for the number of interior triples among the six. Now
g ≤ 3. By the sign test of 056 §3 only g = 0 or g = 3 is possible.
Drop every interior outside the six listed triples, since it is in
no listed basis and can be restored at zero.

If g = 0 there are at most twelve interiors. Apply
[047](../interior/047-twelve-interior-rays.md) and
[047b](../interior/047b-twelve-forces-conway-kochen-or-peres.md).
There are exactly twelve, and their completion in the coordinate
planes is Conway–Kochen 31 or Peres 33 with this frame. Any plane
rays outside the completion have no interior neighbour and can
be restored pair by pair. Their mates are also outside.

All seventeen positive requirements of Conway–Kochen 31 are
indispensable, as checked by [profiles.py](profiles.py). Eight
of them are disjoint from the axes, ruling this out. Peres 33
has thirteen indispensable requirements including the frame, and
all thirteen together suffice. Thus the original list must include
them. This already includes every ray of the Peres copy.

## 2. Three interior triples

There is one side edge of each label i. Its two endpoint octants
cover one of the two sign classes for i. At each octant present
in all three interior triples, the sign test requires all three
side edges to miss it. Two different octants cannot both be
missed this way since they have different signs for some i.
There is at least one such octant since the three triples
each omit just one.

Name this common octant 0. The words of the three interior
triples, followed by the words of the three side edges, are forced.

    012,   013,   023,        23,   13,   12.

As in 056, partition occurrences of each octant into rays,
reject multiple shared vertices, squares and extra triangles
of the initial graph, then remove isomorphic incidences under
octant and context permutations. This leaves 746 initial graphs.

Use exactly the blocking rows and geometric tests of 056 §4 with
the [signed comparisons](../interior/047d-orders-of-signed-log-ratios.md).
In particular, allow extra perpendicularities that create geometric
triples with no positive requirement. The normals in this search
can be taken in the plane completion, whether or not X originally
contained them.

## 3. Identifying the records

Run in this directory with Python 3 and a C++20 compiler supporting
__uint128_t.

    python3 -B essential.py

[The checker](essential.py) calls [six.py](six.py). The following
counts are before any additional test at the leaves.

| Interiors | Graphs | Search starts | Nodes | Records |
|---:|---:|---:|---:|---:|
| 9 | 26 | 0 | 0 | 0 |
| 10 | 258 | 1 | 4 | 0 |
| 11 | 286 | 204 | 646 | 0 |
| 12 | 135 | 135 | 3,130 | 0 |
| 13 | 35 | 35 | 36,066 | 0 |
| 14 | 5 | 5 | 551,979 | 0 |
| 15 | 1 | 1 | 33,607,169 | 2 |

For each record use the [plane graph](../interior/verify12.py)
of 047b. Start with the interiors and the three axes. For each
nontrivial equality class add its plane normal for each occurring
sign. The two signs give perpendicular normals.

Both records give exactly the graph of 056c, by explicit
relabelling. Try the six permutations of the three nonzero
octants and their corresponding axes. Each interior is determined
by its octant and the word of its unique residual triple or
edge. Each added normal is determined by its neighbours among the
axes and interiors. The checker verifies a bijection of vertices
and equality of all adjacency masks.

Distinct classes could initially have the same normal in a
realization. This does not affect the rigidity proof of 056c §3.
It uses only the actual frame, interior rays off the planes and
non-axis plane rays with the required contacts. No step divides
by a difference of two unknown normal ratios. The proof forces
all the indicated normals to be distinct. Thus the fifteen
interiors have precisely the coordinates in 056c.

## 4. The extra plane rays are harmless

We must still recover the requirements actually present in X.
For the cubic interiors, use the labels and ratios of 056c.
Every interior except Bᵢ already has all three plane contacts
in the 39-ray graph. The only possible additional plane ray
with any interior neighbour in Hᵢ is therefore hᵢ(Bᵢ), whose
associated ratio is 1/t with t = ∛2. Its mate has ratio −t
and no interior neighbour. Neither ratio occurs among the
seven ratios of 056c §1. The mate of the unpaired sᵢ has
ratio 1 and also has no interior neighbour.

Any colouring of the 39 rays respecting the original requirements
on them can now be extended to all further plane rays. If the
axis is selected put the extra rays in that plane at zero.
Otherwise, when the mate of sᵢ is present give it the complementary
value. In every further pair there is a ray without any interior
neighbour, which can be selected. Extra singletons receive zero.
This handles all additional listed triples since none of them
are disjoint from the axes. Previously dropped interiors receive
zero at the end.

Since all sixteen positive requirements on the 39 rays are
indispensable by [cubic.py](cubic.py), every one of them must
already be present in X. This also ensures all 39 rays really
occur and the frame itself is essential.

## 5. At most one listed basis can attain six

For any two distinct listed bases B,C meeting at v, put m = T−r(v).
Let u(v) be the number of listed bases avoiding v and all its
neighbours. Write t(B) for the number of listed bases disjoint
from B. Then

    t(B) + t(C) ≥ m + u(v) ≥ 13.                              (1)

Indeed a base avoiding v contains at most one neighbour of v.
It therefore misses B or C, and misses both if untouched. The
last inequality uses m ≥ 9 from
[027c](../zero-arcs/027c-nine-required.md) and the elementary
sector bound u(v) ≥ 4. For the latter, take the four
quadrant choices of [051l](../connectivity/051l-quadrant-switches.md).
Each hits every listed base through v or one of its neighbours,
and a listed untouched base is missed in only one choice.

Suppose two listed bases with t = 6 are disjoint. Both must be
essential. Otherwise dropping a redundant requirement leaves
only five listed bases disjoint from the other, contradicting
056. Apply the classification at the first. Its six disjoint
bases already occur in the copy of Peres 33 or cubic 39. In
either case they are pairwise disjoint, and each can intersect
at most one other listed basis, since only a plane ray can be
shared with an axis triple. Hence each has at least T−2 ≥ 11
disjoint bases. This is a contradiction.

When all geometric triples are listed, through order 30 the
right side of (1) is at least 14 by
[024d](../single-centre/024d-five-untouched.md). If a basis
with t = 6 occurs there, it must be redundant, every disjoint
basis is essential, and every basis meeting it in one ray has
at least eight disjoint bases.
