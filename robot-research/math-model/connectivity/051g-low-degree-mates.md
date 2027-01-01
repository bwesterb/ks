# Low-degree mates of a forced one

**Update.** [051t](051t-four-and-five-horizontal.md) completes
the order-18 input below. The conclusions now hold without
the pending computation assumption.

**Verified result.** Suppose a colourable set of at most 24 real
rays forces u to one. Some mate of u in a base has degree at
least four. On at most 23 rays all neighbours of u have degree
at most four by
[037](../prescribed/037-horizontal-choice.md).
In particular a 23-ray example needs a mate of degree exactly
four.

**Further claim under test.** Every specified ray can receive zero
on at most 23 real rays. That would raise the forced-one lower
bound from 23 to 24. The extra step needs the complete order-18
context enumeration to pass the four-horizontal test below.
The two-terminal test of [051f](051f-two-zero-equality.md)
is now proved separately. A preliminary list of 478
order-18 representatives passes. The exact matching search and
the smaller active cases are independent of this pending check.

## 1. Mates of degree at most three

Use all geometric perpendicularities and bases. Suppose u is
forced to one and has r bases with mates aᵢ,bᵢ. Assume all
mates have degree at most three. We can suppose r ≥ 1 since
otherwise assigning zero to u in a colouring would work. More
generally the argument only needs that u = 0 is impossible.
The case with no base through u on 23 rays is covered by
[037b](../prescribed/037b-forced-one.md) on deleting u.

Delete u and its 2r mates to leave R, as in 037b. Each mate
has at most one extra neighbour and that neighbour lies in R.
Different mates have disjoint sets of extra neighbours since
their common perpendicular is u. No mate is in a second base.
A colouring of R extends with u = 0 if for each i the two
mates do not both have a selected extra neighbour. Thus at
most r extra forbidden pairs forming a matching suffice.

If r = 1, then |R| ≤ 20. Assign one endpoint of the extra pair
zero by 037b. If r = 2, then |R| ≤ 18. Assign one endpoint
per pair zero by [051c](051c-sharp-two-zeros.md). With fewer
actual pairs there are fewer prescriptions. On 24 rays the two
size bounds become 21 and 19, so the same proofs work.

For r ≥ 3 we have |R| ≤ 16 on 23 rays and |R| ≤ 17 on 24. Give zero to all rays of R outside
its bases. The m remaining rays are covered by triangles and we
need to respect at most floor((n−1−m)/2) disjoint forbidden
pairs, where n is the original order, imposing no extra positive
requirements. If m = 0 the
extension is immediate. Otherwise use the finite test below.

### Generating only triangle-covered graphs

The [checker](low_degree_mates.cpp) starts with m isolated vertices
and adds triangles whose three pairwise old distances are at least
four, allowing infinite distances. As soon as every vertex is
covered it starts a second recursion adding edges outside triangles,
again requiring old distance at least four. The first recursion
also continues adding triangles even after every vertex is covered.

Every square-free graph covered by triangles can be produced.
Insert its triangles first, in any order. They do not share
edges and no old path of length two or three joins two corners
of the next triangle, since that would produce a square.
Similarly every extra edge outside triangles has old distance
at least four. Duplicate keys are removed by the exact graph
relabelling of [028b](../active-audit/028b-context-search-and-rigidity.md).
The union of the triangle edges can always be recovered from
the final graph, so the second recursion may keep its own list
of keys for each such union.

On each resulting graph find a colouring respecting the current
matching. If successful, any matching that kills it pairs two
free selected vertices. Branch on every such pair while budget
remains. If no colouring exists, add u and two fresh mates per
chosen pair, one perpendicular to each endpoint. Each augmented
graph must be ruled out by the squared-cosine interval filter,
at depth eight. This is the matching test of 037b.

The 23-ray run gives the following counts.

| m | Triangle unions | Covered graphs | Matching nodes | Geometric exclusions |
|---:|---:|---:|---:|---:|
| 12 | 10 | 263 | 21,811 | 2 |
| 13 | 25 | 1,279 | 104,795 | 0 |
| 14 | 31 | 7,176 | 1,701,678 | 15 |
| 15 | 78 | 54,227 | 9,568,231 | 1 |
| 16 | 119 | 488,458 | 119,558,801 | 62 |

All smaller orders need no geometric exclusions. The covered
graph counts through 15 agree with the independent geng counts
in 037b. For 24 rays the matching budget grows by one at odd m.
All geometric tests still give exclusions. The changed rows for
m ≥ 12 and the additional order are

| m | Triangle unions | Covered graphs | Matching nodes | Geometric exclusions |
|---:|---:|---:|---:|---:|
| 13 | 25 | 1,279 | 155,246 | 112 |
| 15 | 78 | 54,227 | 28,541,741 | 673 |
| 17 | 310 | 5,231,704 | 2,306,652,536 | 5,868 |

This proves the verified result above.

## 2. A mate of degree four

Take a 23-ray system forcing u to one. Each ray other than
u belongs to a base. Otherwise we could delete that ray, assign
u zero by 037b and restore the deleted ray at zero. Let v be
a degree-four mate of u, which must exist by §1. Then v is forced
zero and H = N(v) consists of four horizontal rays with one or
two perpendicular pairs. In particular u belongs to H. The
remaining 18 rays are active.

Try v = 1. Choose a smallest contradictory active subset using
just those horizontal completions present. All 15- and
16-ray possibilities need at least four pairwise nonorthogonal
horizontal labels by [051b §1](051b-twenty-three-on-one-side.md).
This is impossible in H. At size 17 or 18 apply the context
enumerations of 030c or its order-18 extension, keeping all
active triangles on the subset.

At least three distinct horizontal labels must occur on the
retained pairs. Otherwise with just one label it is forced
one on at most 19 rays. With two labels those labels forbid
00 on the chosen active subset together with themselves.
At size 17 this is impossible by 051c. At size 18 the theorem
of 051f makes v, their common perpendicular, perpendicular
to a third ray in the active subset, a contradiction.

### Four-horizontal test

Assign each retained pair to one of the four horizontal
labels, ordered up to symmetry of the horizontal matching.
For different pairs at one label the unions of the active
neighbour sets of their endpoints must be disjoint, as in
051f. For perpendicular labels there is no edge between their
endpoint sets. The horizontal projections would be perpendicular
while the components along v are both nonzero. Add the horizontal
contacts, the indicated matching and v. Apply the interval
filter at depth 34.

For a 17-ray subset there is one further active vertex z. It
lies in a base by the preceding argument. This base has two
other rays among the old active rays and H, at most one in H.
Try all possibilities, adding the old edge if needed. Reject
squares, edges creating an omitted active triangle among the
old 17 and bases whose old edge already has another completion.
Apply the interval filter at depth 34.

In each case we now have 18 active vertices and four horizontal
labels. For every possible additional edge between active
vertices or from an active vertex to H, omit edges that would
create a square or a missing active triangle on the original
minimum subset. Test the rest individually at depth one. Add
all surviving edges together, even if they might be mutually
incompatible. Impose every triangle of this larger graph.
Enumerate its horizontal selections choosing one endpoint of
each horizontal pair. For each, set v zero and branch on
independent active choices hitting the remaining bases.

The required verification is that for **each** horizontal ray
there is an extending selection giving it zero. Such a colouring
also works in the actual graph. In particular u could receive
zero, contradicting the hypothesis.

| Original active subset | Horizontal pairs | Assignments | After depth 34 | Extra-edge tests | Edges added |
|---:|---:|---:|---:|---:|---:|
| 17 | 1 | 246 | 6 | 647 | 27 |
| 17 | 2 | 25 | 0 | 0 | 0 |
| 18, preliminary | 1 | 2,522 | 28 | 657 | 29 |
| 18, preliminary | 2 | 72 | 0 | 0 | 0 |

For 17 and one horizontal pair the six graphs give 130 choices
for the new base, of which 30 reach the extra-edge tests.
All final graphs in this table allow each horizontal zero.

## Reproduction

For §1 compile with C++20 and assertions enabled, from this
folder. A compiler may warn about the unused entry point of
the included classifier after renaming its main function.

    g++ -O3 -std=c++20 low_degree_mates.cpp -o /tmp/ks-low-mates
    /tmp/ks-low-mates 23
    /tmp/ks-low-mates 24

For the additional test, [four_horizontal.py](four_horizontal.py)
uses the order-17 enumeration logs of 030c and the order-18
representatives interface being prepared in active-extension.
Once those logs are complete, the intended invocation with the
six order-18 logs in pair-count order is

    python3 -B four_horizontal.py --seventeen /tmp/ks-ctx17 \
        --eighteen /tmp/ks-ctx18-{04,5,6,7,8,9}

For an interim test the function `verify(exe,order17,order18)`
accepts the interval executable and the two lists of graph masks
after the initial depth-34 tests. An interim success does not
certify any still missing graph.
