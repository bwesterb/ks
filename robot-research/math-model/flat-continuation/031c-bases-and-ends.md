# At most 37 extra pairs with eleven flat bases

**Computer-assisted theorem.** Under the hypotheses of
[031](031-endpoint-capacities.md), **E ≤ 37**. In particular, the
sixth incidence type now has **32 ≤ E ≤ 37** by
[031b](031b-adjacent-centres.md).

The new step is to fix private degrees before choosing neighbours.
A short recurrence rules out most degree assignments. It tracks two
matching conditions on ends of prospective extra pairs and a count
on the loose bases. Two frame rules give additional restrictions
directly on the degree assignments. No angular integration is needed
for this upper bound.

## Two consequences of the frame rules

Use the notation of 031. A private ray belongs to one base and a
centre to two. At x, z counts the centre mates in its bases, m the
extra neighbours, q the centres among these, and k = z+m+q. Thus
k ≤ 5 at a private ray and k ≤ 4 at a centre. On each extra pair xy,

    k(x)+k(y) ≤ 7.

Write G(x) for all neighbours of x and B(x) for the subset of base
mates. The following consequences of
[Rules V and B](../../notebook/23-sharper-rules.md) use the full list
of orthogonalities.

**Rule V at equality.** Suppose x attains its k bound. For every
centre c distinct from x, at least one of the following holds.

* x is adjacent to c.
* G(x) meets B(c).
* B(x) meets G(c).

Indeed exactly five bases avoid G(x) by 031. If the first two
alternatives fail, both bases through c are among the five, so
deleting c leaves only three. Rule V then gives the last alternative.
When the contacts at all centres have been fixed, one can already
test this at every centre. For a private x one can record the centres
still requiring a neighbour of x among their mates.

**Rule B as a degree inequality.** Let a base A have d centres.
At each of its rays x set

    s(x,A) = m(x)+z(x)−d+[x is a centre].

This is the number of side rays at x in Rule B. The number of
untouched bases for A is

    u(A) = 10+d−Σ_{x in A} k(x).

To see this, there are 10−d bases disjoint from A since each centre
has one other base. A disjoint base has at most one perpendicular
pair to A. Each extra neighbour of x is a side ray and belongs
only to disjoint bases. Indeed if it shared a base with a mate of x
the extra pair would lie in a triangle. Of the z(x) centre mates,
d−[x is a centre] lie in A. The others have another base disjoint
from A, giving all remaining side rays. A private mate of x cannot
contribute. This proves the formula for s. The number of disjoint
bases touched at x is s(x,A)+q(x), accounting for both bases of each
extra centre neighbour. Subtracting these numbers from 10−d gives
u(A).

Thus u(A) ≥ 0, with the following improvements by Rule B.

| Condition in A | Required u(A) |
|---|---:|
| One s equals zero | at least 4 |
| One s is at most one | at least 2 |
| Two s are at most one | at least 3 |

Apply all applicable rows. These tests are available as soon as the
three degrees in A are known.

## End counts after fixing the centres

Write PP for an extra pair between two private rays. Choose the centre
degrees and every orthogonal pair incident to a centre. Thus the q
values are all fixed. The private degrees have prescribed sum T, and
the number R of PP pairs is fixed too,

    T = 2E−Σ_centres m,         R = (T−Σ_private q)/2.

For a proposed private degree t let a = t−q and v = t+q+z. There are a
PP ends at this slot, all of value k = v. The degree lies between q and
the cap from the k bound, the k sum inequalities at centre contacts,
and the number of distinct target groups among the possible PP pairs.
As in 031b a group consists of the private slots in one base.
The cap also excludes v = 5 if an outstanding Rule V requirement
cannot be met by any possible pair.

Three necessary conditions follow immediately.

1. At most R ends have value at least four. Each needs a partner of
   value at most three.
2. There must be at least as many ends of value at most two as ends
   of value five.
3. Write L and W for loose and non-loose private slots respectively.
   The number of ends in L equals R + LL − WW, where LL and WW
   count PP pairs internal to those two classes. Each count is
   bounded above by the number of different pairs of groups with
   an available edge in that class. This bounds the sum of the
   degrees in L from both sides since q is known.

As a preliminary test also sum the local maxima of

    5t − a(2v−7).

This must reach 5T by the nonpositive total endpoint price in 031.

## The recurrence

Put all the L groups last. Index the private slots 4 to 28.
For a suffix starting at slot i, let D(i,w,b) be the maximum surplus
of ends of value at most two over ends of value five. Require a
degree sum w and allow at most b ends of value at least four. This
is a relaxation, ignoring which pairs will ultimately be chosen.
The empty suffix has D(29,0,b) = 0 for b ≥ 0. Unattainable entries
have value minus infinity. For each permissible t at i take the
maximum of

    D(i+1, w−t, b−a[v≥4]) + a([v≤2]−[v=5]).

At the start of the L suffix also impose condition 3 on w. While
enumerating degree assignments, look up the residual entry and
reject if even its surplus plus the surplus so far is negative.
Initially w = T and b = R.

The checker bounds w by 78 and b by 39. There are at most 78 ends
in any entry computed, so signed bytes suffice, with −100 for
impossibility. The checker only reads entries in the computed degree
range. It also checks the Rule B inequalities at the end of each
group, and Rule V on the available options after the k values are
known.

## Fitting pairs and checking geometry

[upper.cpp](upper.cpp) reads the incidence line directly. The initial
centre search and triangle and square tests are as in 031b. For
symmetry the checker uses all permutations of the four centres
preserving the multiset of centre subsets of the bases. Every such
permutation lifts to a permutation of the private slots. Keep a
lexicographically least tuple of centre degrees. For equal groups and
slots use 031b's ordering by contacts. Break remaining ties within
each group by decreasing proposed degree, and among groups with
identical contact matrices by decreasing lexicographic degree list.

An open PP pair must pass the triangle, square and k sum tests.
The remaining demands at each slot, and at each group as a whole,
must fit the numbers of distinct groups available to them. Initially
also require that the slots adjacent to any particular centre have
at least as many distinct available neighbours in total as their
total demand. Sharing a new neighbour would produce a square.

Two more restrictions remain useful while fitting pairs.

* The number of remaining pairs with **both** ends of value at most
  three is fixed. It is the remaining pair count minus the number
  of remaining ends of value at least four. At zero remove all
  such options.
* At zero surplus in condition 2, every remaining end of value at
  most two must go to a five. Remove all other options at these ends.

Branch at a slot of positive remaining demand, trying all possible
partners for one of its remaining pairs. Update the demands and
remove triangle and square options using 031b. As in that note, after
trying a pair remove its orbit under permutations of slots that are
in the same group, have the same centre contacts, have equal proposed
degrees and have no chosen PP pair yet. These permutations preserve
the graph and all earlier orbit deletions.

Use the [strict cycle test](../flat-winners/026f-no-36.md) at the
start and at multiples of four chosen PP pairs. At a complete graph
first try to colour, then test strict cycles and the
[sign equations](../flat-winners/026g-no-four-bowties.md). The last
test was unnecessary in the runs below. As in 031b, the checker stops
with a nonzero exit status and the adjacency masks on any unresolved
graph.

## Results

[031](031-endpoint-capacities.md) already gives E ≤ 39 on lines
1–5 and E ≤ 38 on line 6. Line 7 was excluded in
[026g](../flat-winners/026g-no-four-bowties.md). Run the remaining
checks from this directory, with assertions enabled.

```sh
g++ -std=c++17 -O3 -march=native upper.cpp -o /tmp/ks-upper
for i in 1 2 3 4 5; do /tmp/ks-upper "$i" 39 < ../flat-data/flat11.txt || exit 1; done
for i in 1 2 3 4 5 6; do /tmp/ks-upper "$i" 38 < ../flat-data/flat11.txt || exit 1; done
```

Prefixes count centre placements reaching the recurrence. Profiles
count complete private degree assignments reaching the fitting tests.
Nodes count calls to the PP search. Cycles count strict rejections,
including those at the prefix test. Counts can include repetitions.

| E | Line | Prefixes | Profiles | Nodes | Cycles |
|---:|---:|---:|---:|---:|---:|
| 39 | 1 | 110 | 2,854 | 1,191 | 0 |
| 39 | 2 | 701 | 9,203 | 7,909 | 0 |
| 39 | 3 | 383 | 26 | 26 | 0 |
| 39 | 4 | 254 | 227 | 305 | 4 |
| 39 | 5 | 490 | 167 | 167 | 0 |
| 38 | 1 | 115 | 789,095 | 208,992 | 1,168 |
| 38 | 2 | 1,085 | 2,599,877 | 14,022,574 | 306,527 |
| 38 | 3 | 597 | 467,668 | 46,642 | 82 |
| 38 | 4 | 6,400 | 486,893 | 2,078,027 | 16,410 |
| 38 | 5 | 4,962 | 650,970 | 2,968,329 | 12,110 |
| 38 | 6 | 4,167 | 149,408 | 616,751 | 3,109 |

All runs gave zero coloured leaves, zero sign rejections and zero
unresolved leaves. The eleven runs took about eleven CPU seconds
in total. This proves the stated upper bound.
