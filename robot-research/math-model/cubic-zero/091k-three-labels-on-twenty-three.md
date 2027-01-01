# Three horizontal neighbours on 23 rays

**Theorem, partly computer-assisted.** Let X be a ray among
at most 23 distinct real rays in dimension three, with exactly
three perpendicular neighbours. Impose every perpendicular
pair and geometric basis. Suppose at most ten bases miss X,
and at least **five** of those contain one of its neighbours.
If all three neighbours occur among the bases away from X,
then X can be selected.

In particular on at most 22 rays with at most ten geometric
bases, take three distinct coplanar rays each occurring in
a basis. If the sum of their basis multiplicities is at least
five, they can be given zero simultaneously.

Indeed, adjoin the common normal X if absent. When the three
rays are the only ones in their plane, if X was absent then
all the hypotheses hold. If X was present then at most 22
rays suffice, already settled in
[091f](091f-three-horizontal-neighbours.md). With four or
more rays in the plane, failure to select X leaves precisely
[091](091-ten-bases-forcing-zero.md) by
[091g](091g-ten-contexts-through-eighteen.md), and there
every proper subset of the four marks can be given zero.

At total multiplicity at most three use
[091i](091i-three-pairs-on-nineteen.md). Thus among three marks
each in a basis only **2+1+1** remains to check.

## 1. Reduction

Suppose X cannot be selected. Call its neighbours horizontal
and the other rays besides X active. With X selected every
basis through it is already met. A basis missing X gives
an active triple or an active pair completed by one of the
three horizontal rays, called its label.

There are exactly nineteen active rays. Indeed [091g](091g-ten-contexts-through-eighteen.md)
permits selection at smaller active counts unless four
different labels are needed. By the same theorem every
active ray is necessary. Deletion of any one, along with
its incident contexts, restores a selection.

Exactly ten bases miss X. Indeed if at most
eight occur use [027c](../zero-arcs/027c-nine-required.md).
If exactly nine occur, they cover at most 22 rays supporting
exactly those geometric bases. Use
[056bz](../base-types/056bz-nine-on-twenty-two.md) on that union
and restore uncovered rays apart from X at zero. At least
two of the ten contexts must be active triples by
[056ai](../base-types/056ai-ten-binary-pairs.md), so the
number k of pair contexts is 5,6,7 or 8.

## 2. Search

Apply [091f §§2–3](091f-three-horizontal-neighbours.md) on
nineteen active vertices. Retain all ten contexts throughout
and thin only the extra edges among active rays to a minimal
obstruction. Thus every active vertex is still necessary,
and each occurs in some context. No necessity of a particular
pair context is assumed.

Start with the k active pairs, a matching by uniqueness of
projection, and add triangles to give all active triples.
Generate all partitions of the k pairs into three nonempty
groups, up to renaming the groups, for the assignments of
the labels. The active neighbourhoods of the endpoints in
each group must be disjoint by uniqueness of the common
perpendicular. Maintain all surviving assignments together
while branching on extra edges as in 091f.

Use the two K bounds and frame matching test of
[091g §2](091g-ten-contexts-through-eighteen.md). The K bounds
count only the retained active edges and apply regardless of
which labels coincide. A context having a slot occurring only
once is necessary, by deleting that slot. For each member
of such a context require a repeated mate outside the context
or an incident extra edge, as in 091g §3. Only original
transversal rows witness necessity of chosen extra edges.
The row helper has room for 36 extra edges. Indeed with e
edges on nineteen vertices square-freeness gives

    (2e)²/19 − 2e ≤ 19·18,

so e ≤ 45, and 30−2k ≥ 14 edges already belong to contexts.

At each cover test all vertex deletions and the frame matching
condition. For each surviving assignment attach the three
distinct labels to their endpoints and X to all the labels.
Apply the path signs of 091f, orienting each active ray towards
X as in 091g. Finally apply the support bounds of 091g §4
and the squared-cosine test to depth eight, then if needed
the squared-cosine test alone at depth 34.

## 3. Reproduction

Run [three_nineteen.py](three_nineteen.py) from this directory
with a C++20 compiler and assertions enabled. Optional
arguments are the desired values of k.

    python3 -B three_nineteen.py

The covers column counts minimal transversal covers reaching
the deletion tests. Assignments count surviving partitions
after the deletion and frame matching checks. The final
columns count passes of the path signs and depth-eight
support test.

| k | Bare | Nodes | Covers | Deletions | Assignments | Signs | Depth 8 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 861 | 2,466,410,242 | 70,927,433 | 69,345,672 | 113,780,949 | 9,837,150 | 0 |
| 6 | 168 | 903,243,984 | 16,771,175 | 16,390,583 | 30,186,180 | 2,844,906 | 0 |
| 7 | 33 | 107,725,141 | 1,215,263 | 1,213,525 | 2,888,834 | 352,862 | 0 |
| 8 | 6 | 4,147,901 | 33,892 | 33,892 | 118,371 | 17,337 | 0 |
