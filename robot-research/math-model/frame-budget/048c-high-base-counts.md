# Thirteen degrees with any number of bases

**Theorem, computer-assisted.** Every real ray-critical KS system on
at most 30 rays has a base with degree sum at least thirteen. Hence in
some base frame at most **n−10** rays have all coordinates nonzero.
This removes the limit of fourteen bases in
[048b](048b-thirteen-degrees.md). No classification of interior sets
is used here.

## 1. Reduction to matchings

Suppose the degree sum is at most twelve in every base. Use all
geometric pairs and bases. Recall the proof of 048b §1.

* Every ray has degree at least three. Every ray belongs to one or
  two bases. On the graph of bases an edge is a shared ray. The
  graph is simple, subcubic, of girth at least five, with T vertices
  and w = 3T−n edges.
* The edges with positive extra degree m form a matching of
  exceptional edges. Each has two ends of degree at most two and
  m = 1, except that an isolated edge may have m = 2. Every edge
  between vertices of degree at most two with at least one leaf end
  must be exceptional.
* Let M sum m over shared rays, ε be M modulo two and s count
  vertices of degree one or two. Then M ≥ 3, the private count
  p = 2n−3T satisfies p ≥ 2M+ε, and

      10⁷ ≤ 155524(6T−2s) − 218110M − 226524ε.

The bound M ≥ 3 is the joint conclusion in
[041h](../matching/041h-shared-pair.md). For completeness, here
is how to avoid the use of 037b in 041f §2 at higher T. An odd
exposed component with one boundary ray would have at least
thirteen bases by 041g §1. Every internal edge has a cubic end, so
is ordinary. Select its sole boundary ray and use an internal perfect
matching after deleting the covered vertex, by factor-criticality.
Since T ≤ 2n/3 ≤ 20, at most seven other bases remain. These have
a colouring selecting the boundary ray by
[025b](../cap-cover/025b-seven-cannot-cover.md). The selections
combine since none of the chosen internal edges has extra neighbours.

By 048b we need only T ≥ 15, and p ≥ 7 gives T ≤ 17. Generate the base
graphs in this range, including disconnected graphs, and mark the
possible matchings of exceptional edges with their values of m.
The preceding conditions suffice as filters.

An exact selection before imposing extra pairs is a matching of
shared rays covering all cubic vertices, together with a private
choice in every uncovered base. Call the exceptional rays and the
private rays active. Record only the active members of each such
selection. To rule out colourability every recorded set must contain
an extra pair. Such a pair has distance at least four in the graph of
currently required perpendicularities on rays. Distance two would
complete a further basis, whereas all geometric bases are already
listed. Distance three would give two common perpendiculars to two
distinct rays. A recorded set with no possible pair proves
colourability immediately.

## 2. A weighted inequality on the selections

This test is also applicable to other counts and to partial
specifications of extra pairs. Drop duplicate recorded sets and
strict supersets. Give each remaining set Q a nonnegative integer
weight w(Q). Let P(x,y) be the total weight of sets containing both
x and y, or zero for an impossible pair. Then

    Σ_Q w(Q) ≤ Σ_actual extra pairs xy P(x,y).                  (1)

Group private rays by their bases, and use one group of size one for
each exceptional ray. Between two groups there is at most one extra
pair by the unique contact between disjoint bases. In a group of q
private rays the sum of their extra degrees is at most b = 2q−m,
where m is the exceptional degree in their base, zero if absent.
Each extra degree is positive. For a singleton exceptional group
put b equal to its extra degree.

For each group take the smaller of the following two bounds on the
incident price. Zero entries can always be used to fill the lists.

1. For each other group take the largest price between these groups.
   Sum the largest b numbers.
2. For each ray in the group take its largest price to each other
   group and sort its list in decreasing order. Charge the first
   price in each list. Then take the largest b minus group size
   entries among the remaining lists, counting repetitions.

Both bounds follow directly from the group capacities. In the second
bound it suffices to retain b minus group size plus one positions in
each list. The total of the bounds must reach twice the left hand
side of (1). In the check we take w(Q) = ⌊100000/(2k)⌋ where k counts
possible pairs in Q. This gives greater weight to selections with
few ways to block them.

## 3. Checking the residual cases

For an unblocked selection try each possible extra pair, excluding
earlier pairs in later branches. Give priority to selections with
few possibilities. Disallow pairs at distance less than four, using
also the extra pairs already chosen. Disallow any pair exceeding an
individual degree bound or forcing a base degree sum over twelve,
counting each ray as having at least degree three. A branch ends as
soon as some unblocked selection has no possible new pair. Every
branch ends this way or by an exceeded degree sum. No squared-angle
test is needed here.

Use [matchings.cpp](matchings.cpp) in this directory with nauty
`geng` producing ordinary short graph6 records. The enumeration relies
on the coverage of the indicated graph classes by `geng`.

```sh
set -eo pipefail
g++ -std=c++17 -O3 matchings.cpp -o /tmp/ks-matchings
for t in 15 16 17
do
    geng -qtfd0D3 "$t" "$((3*t-30)):$(((3*t-7)/2))" | /tmp/ks-matchings 12 0
done
```

Columns are T, input graphs, surviving markings, immediate solutions,
additional exclusions by prices, nodes of the residual check and
squared-angle tests. The last two stages can depend on labelling.

```
15 111904  62421  14361 29895 388117 0
16 298845 216121 113736 90719  91105 0
17 639313  80137  60910 19112   1168 0
```
