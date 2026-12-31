# With four forced ones every colouring on 25 rays selects at least six

**Theorem, computer-assisted.** On a colourable set of at
most 25 real rays in dimension three, suppose four distinct
rays must be selected. Every colouring selects **at least six
rays**. Also there are **at least eleven geometric bases**.
Use all geometric bases and perpendicularities.

By [057zzw](057zzw-four-forced.md) we need consider only
order 25. For the exceptional matching partition of
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md)
in order 31, the 25-ray part would need a further two
selections in every colouring besides its four attachments.

## 1. Counting at a single colouring

Write F for four specified forced ones. Other rays could
also be forced. As in [057zzn](057zzn-four-ones.md) §1,
any colouring selects at least five rays. Suppose its five
selected rays form P. By 057zzw every ray of the system
belongs to a basis. Otherwise delete it and restore it zero,
still forcing F on 24 rays.

Every basis contains one member of P. For an omitted ray y
write B(y) for the subset of P sharing a basis with y, and
D(y) for the subset perpendicular to y. Then

    1 ≤ |B(y)| ≤ 3,       B(y) ⊆ D(y).

Indeed if |B(y)| ≥ 2 then y has a neighbour in F, and
its degree is at most six by
[037](../prescribed/037-horizontal-choice.md).
The sets D(y) use disjoint pairs, by uniqueness of the common
perpendicular. With T the number of bases this gives

    2T−20 = Σ_y (|B(y)|−1) ≤ Σ_y binomial(|D(y)|,2) ≤ 10.

Thus 10 ≤ T ≤ 15.

For each p in F, some basis (p,y,z) has both
|D(y)| ≥ 2 and |D(z)| ≥ 2. Otherwise switch off p and
choose one unblocked mate per basis through it. The
new selections in the plane normal to p are mutually
compatible. This argument also applies after thinning
the extra edges, provided F remains forced.

**The case T = 10.** Even before assuming a colouring
with just five selections, T ≥ 10 by
[057c](../type-costs/057c-one-and-two-terminal-table.md).
If T = 10 every forced p occurs twice. Indeed the upper
bound is [056bp5](../base-types/056bp5-two-wings-at-most.md).
Every neighbour of p is private, since selecting a shared
neighbour would leave at most eight bases outside those
through it, solvable by
[027c](../zero-arcs/027c-nine-required.md).
If p were private we could drop its basis, losing three
rays, select one of its mates while meeting the remaining
nine on 22 rays by
[056bz](../base-types/056bz-nine-on-twenty-two.md), and
restore that mate. This would give p zero.

Thus our four specified p use eight bases with sixteen
private mates. The other two bases must cover the remaining
five rays and are disjoint from the twenty used so far.
Their common member is shared, so nonorthogonal to all four
p. Selecting it and the four p is a colouring. Moreover
every colouring of size five must be this one. See [057zzaa](057zzaa-five-bowties.md)
for a separate hand proof in this pattern. Thus for
T = 10 it suffices to exclude a colouring P of size five
with all five selections occurring twice.

## 2. Listing the patterns on five selected vertices

The [generator](five_selected.py) first lists the sets
B(y) of size at least two, called blocks, up to permutations
of the five vertices. At most two triple blocks can occur.
Two would meet in one point, and the unused pairs between
the other four points form a bipartite graph. Use
2T−20 minus twice the number of triple blocks for the
number of pair blocks, respecting disjointness of pairs.

At each vertex p of P pair up any disjoint pairs of its
incident blocks to form bases with p. Every unpaired
incident block gets a new singleton mate. Complete the
list by distributing the missing bases among the centres,
each with two new singleton mates.

Suppose a basis (p,y,z) uses two blocks. For every other
i in B(y) and j in B(z),

    i · j = (i · p)(p · j),

for unit representatives. Thus the absolute overlap at
the pair i,j is strictly smaller than both overlaps on
the right. Discard a cycle of these strict comparisons.
Also discard any square in the graph.

For each p in P compute the minimum number of singleton
mates in a basis at p. The sum of these minima over the
four forced centres cannot exceed

    10 − Σ_y binomial(|B(y)|,2).

Indeed, in the special basis from §1, each singleton
mate y must use at least one further pair in D(y).
These charges are all different since each singleton
has only one centre. Before choosing which four rays
are forced we can use this test with the four smallest
minima.

Keep only one pattern under permutations preserving
the block list, comparing at each centre the pairs of
blocks used together and the count of bases with two
singleton mates. Unpaired blocks are determined by
the pairs. Finally mark the fifth vertex, outside F,
up to the remaining symmetries. At T = 10 require
every centre to occur twice.

## 3. Additional edges

The [checker](five_selected.cpp) uses the branching of
[057zzn](057zzn-four-ones.md) §4. In this application
force only F and discard no possibility by assuming
the fifth vertex is omitted in some colouring.
The starting selection P is always a colouring since
no further edge can join its vertices.

Every omitted ray y must have degree at least three
even in a minimum list of extra edges forcing F.
Otherwise deleting y still forces F on 24 rays, since
we could restore y from its two mates. This would
contradict 057zzw. Use the same nonbacktracking count
as in 057zzn, allowing degree two for rays in P.
Limit every neighbour of F to degree six.

Use the following further incidence tests, each time
branching on a shortest available list.

* At each member p of F check which bases could still
  have both mates adjacent to P outside p as in §1.
  At least one must remain. When just one remains
  require the missing contacts in that basis.
* In an all-private basis a cubic ray cannot point to
  a private mate of F by [057zzo](057zzo-loose-cubic.md).
* Fix p in F. A private slot y outside P with another
  private slot in its basis needs an extra neighbour
  even ignoring a possible extra edge to p. This is
  the two-vertex deletion argument of
  [057zzp](057zzp-four-ones-on-twenty-five.md) §3.
  If T = 11 the same applies to **every** private slot
  outside P. Otherwise removing the slot would still
  force p in at most ten geometric bases, since under
  p zero the removed slot is restored from its mates.
  This contradicts [056bq](../base-types/056bq-ten-forcing-one.md)
  or 057c. In either case use
  witnesses among surviving bad selections omitting p,
  by taking a minimal set of remaining edges still
  blocking just those selections.

As in 057zzn require distance at least four for every
new edge, ban earlier choices in the same list and break
symmetry under swapping initial twins among the omitted
rays. Use the strict comparisons of
[051k](../connectivity/051k-degree-four.md) initially
and at completion. For final graphs passing them apply
the squared-cosine tests at depths 1, 8 and 34.

## 4. Verification

From this directory use C++20 with assertions enabled.
The renamed old entry point may generate a warning.

    g++ -std=c++20 -O3 -march=native five_selected.cpp -o /tmp/five-selected
    python3 -B five_selected.py > /tmp/five-selected-input
    /tmp/five-selected < /tmp/five-selected-input

The table gives separate counts for each T. The block
column counts systems of blocks before matching them at
the centres. Patterns count the marked inputs to the edge
search. Terminal counts come before its final strict
comparison test.

| T | Blocks | Patterns | Nodes | Terminal | Intervals | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 1 | 1 | 10765557 | 0 | 0 | 0 |
| 11 | 3 | 867 | 3862859 | 3356 | 0 | 0 |
| 12 | 11 | 18569 | 41301408 | 1980599 | 1027 | 0 |
| 13 | 14 | 80664 | 257556427 | 28652994 | 15164 | 0 |
| 14 | 5 | 46586 | 180883513 | 29147312 | 14928 | 0 |
| 15 | 1 | 652 | 2010626 | 489732 | 365 | 0 |

No graph remains. Generation took about three seconds
and the search about 523 seconds of CPU time on one core.
