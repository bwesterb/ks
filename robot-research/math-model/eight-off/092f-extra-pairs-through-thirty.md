# At least nine bases miss every extra pair through order 30

**Theorem, computer-assisted.** Let X be any uncolourable family
of at most 30 distinct real rays in dimension three. Impose all
perpendicularities and geometric bases. If x,y are perpendicular
and their common normal is absent, then

    r(x) + r(y) ≤ T−9,

where r counts occurrences in the T bases. Equivalently, **at
least nine bases avoid any orthogonal frame with at least one
absent axis**, counting an absent ray as having multiplicity zero.
There is no criticality assumption.

In particular, at thirteen bases a threefold ray can have
only private extra neighbours in a covered family. Every
perpendicular contact from it to a shared ray must be part
of a basis. For pairs in a basis use the separate bound of
[092b](092b-perpendicular-multiplicities.md).

## 1. The last profile

First take a ray-critical family. The single-axis bound
r(x) ≤ T−10 is [056ay](../base-types/056ay-ten-bases-away-from-every-ray.md)
and T ≥ 12 by [056x](../base-types/056x-twelve-through-thirty.md).
Use [092c](092c-extra-pairs-through-twenty-nine.md) at orders
through 29 and at T ≥ 14. For T = 12 use
[066k](../flat-cycles/066k-no-ordinary-extra-through-thirty.md).
This leaves 30 rays and T = 13.

At least eight bases miss the pair by
[057zj](../large-stars/057zj-eight-off-frame.md). Equality
requires the profile **320**, with three and two incident
bases on the present axes and the third axis absent. Use the
same search as 092c §§2–3, including the two-selection and
private-ray tests. The last row is now complete.

| Key | Words | Records | Nodes | Rows | Interval tests | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|
| 32030 | 501 | 38,698,235 | 2,084,312,276 | 1,412,786,725 | 0 | 0 |

For a general family pass to any ray-critical subset. In the
fixed frame at most two axes are present in that subset.
If two remain, apply the critical result. If one remains,
at least ten bases avoid it. If none remain, every basis
of the subset avoids the frame. All these witnesses are
still geometric bases in X.

## 2. Replay

From this directory use the existing programs, with assertions
enabled, a C++20 compiler and several CPU hours.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
w=$(mktemp -d "$TMPDIR/eight.XXXXXXXX")
python3 -B residual.py "$w" 13
python3 -B eight.py 32030 | "$w/eight" 32030 stream | "$w/run13"
~~~

The record generator alone can be checked by dropping
`stream` and the last pipeline stage. Its totals are
53,438,927 visits, 501 words and 38,698,235 records. The
contact search read all these records. The result uses
no exclusion of a complete order at 29 or 30.
