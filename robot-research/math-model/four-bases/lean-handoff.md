# Formalisation guide for the winner bounds

The statements of notes 001–011 are unchanged. The new proofs do not
require the conjectural ray bound. In particular, 019 can be proved
before tackling the six tangents in the last section of 011.

## Suggested first target

Let T be a finite family of 11 distinct orthogonal triples of real
lines in dimension three. Let V be their union, with |V| ≥ 29. Require
exactly one selected line in each triple of T and prohibit selecting
orthogonal pairs in V. If some line belongs to at least four members
of T, there exists a selection.

This is the contrapositive of [019](019-no-four.md). Use rays as lines
or require pairwise nonparallel representatives. Use the actual union,
since a larger ambient vertex count does not suffice.

## Dependencies of 019

1. From [011](../twelve-bases/011-bowtie-bound.md), use the ordinary
   private polygon bound with K blockers and the elementary shared
   bound F(k,m) for k bases and m blockers. The latter follows just by
   integrating min(2k(1−u),mu) against −G''(u)/2. A blocker can itself
   be a mate in one of the k bases. These estimates require only
   orthogonality of blockers to the winner. Do not assume that all
   shared winners can be selected together. Two in the same triple
   already give a loss event.
2. Bound the total private loss on n private vertices with total
   extra degree at most d by the minimum of two affine expressions.
   In units of 1/100000 these are 1556 d and 264 d + 2584 n.
   This follows by adding the two separate majorants across vertices.
   It avoids degree partitions.
3. For each k use these upper bounds on F(k,m), in units of 1/1000
   and starting with m = 0. They deliberately have some slack.

       k = 2       0  32  47  57  63  67  70  72  73  74
       k = 4       0  37  63  81  94 105 113 120
       k = 5       0  39  67  88 105 118 129

4. The four counts of 019 give total bounds in units of 1/100000
   of 99492, 87192, 99212 and 99248 respectively.
   [coarse.py](coarse.py) independently recomputes these totals
   with the rounded inputs and checks that every rounding is safe.
   No hypothesis on untouched bases or on forced zeros is needed.

## Other dependencies

* [013](../flat/013-flat-pair-budget.md) and
  [015](../stability/015-winner-stability.md) use the ordinary
  shared bound and the improvement for one blocker in 013.
  Neither needs the three-blocker estimate of 011.
* [017](../flat-eleven/017-bowtie-wings.md) concerns only shared
  degrees two and four. In its private-wing calculation there is a
  shortcut for the inequality y > |cos s − t sin s|. The convex
  function (cos s − t sin s)² + t² on [0,h] has endpoint values
  cos²s and 2h², both below one since 0 < s ≤ 37° and h < 2/3.
  Use y ≥ √(1−t²). This removes two case splits on t.
* [012](../nine-bases/012-blocked-span.md) uses the computational
  20-ray theorem. Keep it as an explicit hypothesis. Do not replace
  an arbitrary list of required triples by the star-only case.
* [014](../pentagon-networks/014-three-pentagons.md) uses elementary
  identities from 005 for the three-ring cut. Its constructive gluing
  theorem about the entire convex hull is separate. The cut for real
  placements does not depend on compactness or on gluing.
