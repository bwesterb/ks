# A parity-forced pair through 30 KS rays requires a 25-ray core

**Theorem, computer-assisted.** Suppose a real three-dimensional
KS set on at most 30 rays admits a binary sum of basis incidence
rows of weight two. It contains one of the eight 25-ray sets
in [057zzbd](057zzbd-first-eight-pairs.md).

This step allows every additional perpendicularity and every
unlisted basis. To finish the two-column rank question it
suffices to check extensions of the eight explicit configurations
by at most five rays.

## 1. Generating the larger supports

Choose a shortest witness, minimising over all pairs. Let n
count the rays it covers. By 057zzbd we only need n ≥ 28.
As there, t is the number of bases, p the number of private
rays, 2−p the number of threefold rays and k the number of
fourfold rays. The hypotheses of 057zzbd §1 still hold by
[057zzbc](057zzbc-thirty-one-columns.md). In particular
there is no singleton sum, and the two terminal rays 0,1
are **not perpendicular**, even if their common normal is
absent from the set.

The [same generator](pair_support.cpp) gives these counts.

| n | t | p | k | Lists |
|---:|---:|---:|---:|---:|
| 28 | 18 | 2 | 0 | 16,318 |
| 28 | 20 | 0 | 1 | 12,976 |
| 28 | 20 | 1 | 2 | 14,107 |
| 28 | 20 | 2 | 3 | 1,452 |
| 29 | 20 | 0 | 0 | 161,357 |
| 29 | 20 | 1 | 1 | 403,124 |
| 29 | 20 | 2 | 2 | 86,196 |
| 29 | 22 | 0 | 3 | 5 |
| 30 | 20 | 1 | 0 | 605,277 |
| 30 | 20 | 2 | 1 | 465,521 |
| 30 | 22 | 0 | 2 | 149,300 |
| 30 | 22 | 1 | 3 | 140,677 |
| 30 | 22 | 2 | 4 | 2,634 |

At n = 29 the [sign and log tests](singleton_signs.cpp) of
[057zzba](057zzba-single-bit.md) exclude every list directly.

## 2. Reusing the obstruction search

For n = 28,30 use the [affine sign search](singleton_extensions.cpp)
of [057zzbb](057zzbb-deleting-one-column.md). For each surviving
assignment this gives the set U of unlisted pairs still allowed
to be perpendicular. For constructions using both signs and
zeros, request the complete table of known and unknown signs.

The [obstruction search](pair_obstacles.py) uses the routines
of [057zzbc](singleton_obstructions.py), excluding the pair
0,1 from U. Call a branch closed if it has no more rays
to add. Every selected pair and every all-zero triangle
obstructs a KS colouring. Enumerate colourings of the listed
bases, branching on each way to obstruct a surviving colouring
by adding pairs in U. Reject four-cycles. Emit a partial
orthogonality graph once all colourings are obstructed.
Thus if a KS realisation exists some emitted graph is
realisable. Apply the sign and log tests to these partial
graphs as in §1.

For n = 30 start closed. This leaves 35,562 sign assignments
before obstruction branching. The search visits 37,111 states
and emits 182 graphs.

For n = 28 there are 44,853 lists, of which 14,999 pass the
path equations. The affine search tests 12,092 assignments
and keeps 9,490. Call the 28 rays old.

* **At most one added ray.** Set its bit to zero. As in
  057zzbb, enumerate its bases as a matching from U, including
  the empty matching. Require every matched pair to be met.
  Obstruct all remaining colourings by old pairs and old
  triangles. This visits 220,793 states and emits 30,740
  graphs. The sign and log tests exclude every one. Thus
  the bit of this added ray can always be set to zero.
* **Two added rays with a common basis.** Use the
  [joint search](singleton_joint.cpp) of 057zzbc §3 with
  the old order set to 28 and pair 0,1 omitted from U.
  It branches over the old ray in the common basis, extending
  all colourings over that basis. A branch with one added
  ray having only the two neighbours on the basis cannot
  obstruct all colourings. By the preceding case set the
  other added ray to zero and choose the first to meet the
  common basis. The search visits 2,732,462 states, eliminates
  5,734 terminal states this way and emits 515,810 graphs.
* **Two added rays without a common basis.** First set both
  to zero and enumerate their matchings as in 057zzbc §2.
  If one matching is empty the first case applies. Otherwise
  this visits 1,483,312 states and emits 416,665 graphs that
  obstruct the simultaneous zeros. A genuine KS set must
  obstruct those zeros. It must also obstruct every other
  assignment of the two bits. Thus apply the affine search
  afresh to these 30-ray partial graphs and then the closed
  obstruction search, allowing either new bit to be one.
  The affine search keeps 126,649 assignments. This second
  obstruction search visits 133,104 states and emits 2,279
  graphs.

In the last case the second pass allows even a new basis
through both added rays, which only enlarges the search.
A genuine KS realisation would obstruct every colouring
of its partial graph by some further actual edges, so at
least one graph emitted by this closed pass would be realisable. The neighbours of any degree-two
ray always have degree at least three, checked again by the
sign code.

## 3. Final checks

These are counts by first exclusion in the final sign tests.

| Case | Path signs | Basis signs | Order | Logs | Open |
|---|---:|---:|---:|---:|---:|
| 29 directly | 635,155 | 14,864 | 1 | 662 | 0 |
| 30 closed | 158 | 5 | 1 | 18 | 0 |
| 28 with at most one addition | 27,764 | 650 | 1 | 2,325 | 0 |
| 28 with common basis | 515,176 | 320 | 0 | 314 | 0 |
| 28 with two matchings | 691 | 51 | 19 | 1,518 | 0 |

This proves the theorem. To reproduce, run in this directory
with assertions enabled and a compiler supporting unsigned
128-bit integers. Standard output of the final tests is empty.

```sh
set -o pipefail
for f in pair_support singleton_extensions singleton_signs
do
  g++ -std=c++20 -O3 "$f.cpp" -o "/tmp/$f"
done
g++ -std=c++20 -O3 -DPAIR_SUPPORT singleton_joint.cpp -o /tmp/pair_joint

/tmp/pair_support 29 29 | /tmp/singleton_signs
/tmp/pair_support 30 30 | /tmp/singleton_extensions | \
  python3 -B pair_obstacles.py closed | /tmp/singleton_signs

/tmp/pair_support 28 28 > /tmp/old-pairs.g6
/tmp/singleton_extensions < /tmp/old-pairs.g6 > /tmp/old-pairs.txt
python3 -B pair_obstacles.py one < /tmp/old-pairs.txt | /tmp/singleton_signs
/tmp/singleton_extensions signed < /tmp/old-pairs.g6 | \
  /tmp/pair_joint | /tmp/singleton_signs
python3 -B pair_obstacles.py dual < /tmp/old-pairs.txt | \
  /tmp/singleton_extensions | python3 -B pair_obstacles.py closed | \
  /tmp/singleton_signs
```
