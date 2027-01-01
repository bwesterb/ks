# No six choices meeting eleven of twelve bases

**Theorem, computer-assisted.** Use all geometric bases and
perpendicularities of at most thirty distinct real rays in
dimension three. In an uncolourable family with twelve bases,
every independent set of at most six rays misses **at least
two** of the bases. No criticality assumption is needed.

This strengthens
[064zzh](../island-skeleton/064zzh-six-for-one-miss.md)
at order at most thirty and T = 12. The larger example
[097a](097a-six-is-sharp-with-all-bases.md) shows why a restriction
such as the order bound matters.

## 1. The last case

By 064zzh we need only consider exactly six independent
choices S missing one basis F. As in
[097e](097e-three-single-blockers.md) pass to a ray-critical
subset. All twelve bases and all six choices remain.
The order N lies in 26–28 or equals 30. By 097e each
axis of F has precisely one blocker in S. The other three
choices are interior to F.

Use the generator and contact solver of 097e §§2–3 with
**h = 3**. The three blocker labels are distinct. There
are five twice-used choices and a single private choice,
whose basis avoids F by 097e §1. The counting formula of
097e remains

    N = 31 − q − (d−f) − p₀.

As before q counts old pairs on the axes, d the sides
through selected interiors, f the distinct new normals on
these sides and p₀ the other interior identifications.
The order bound of 24 interiors in the signed logarithmic
test still applies, since the axes and their three blockers
use six other rays.

## 2. Replay

Use Bash, Python 3, a C++20 compiler and assertions enabled,
from this directory. The programs are the same ones as for
the two-interior case in 097e.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/six.XXXXXXXX")
python3 -B many_build.py "$w"
python3 -B many.py 3 > "$w/three"
for group in under29 thirty
do
    "$w/$group" stream < "$w/three" | "$w/run12"
done
~~~

There are 66,875 patterns before linking normals and 134,218
after linking. At orders 26, 27 and 28 the record counts
respectively are 112,839,161, 73,673,244 and 20,128,122.
Rows count branching nodes of the contact search.

| N | Records | Nodes | Rows | Unresolved |
|---:|---:|---:|---:|---:|
| 26–28 | 206,640,527 | 242,411,056 | 166,248,098 | 0 |
| 30 | 326,290 | 774,112,393 | 526,907,477 | 0 |

For order thirty I checked the input stream byte for byte
against stored records and ran them in consecutive batches
of 10,000 with a last batch of 6,290. Both runs ended before
the interval tests.

## 3. Five shared choices

Any five independent shared rays M meet ten bases by
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
Call the two others F and G. Now **each of their six slots
must be blocked by M**. Otherwise adding an unblocked slot
would give a colouring or six choices with just one miss.
Some member of M blocks a slot of F and a slot of G.

At N = 30 covered rays the list has just six shared rays,
all twice used. Hence at least **five distinct extra
perpendicular pairs** must join M to the union of F and G.
If F and G share a ray, it is the only shared ray outside
M. All five distinct slots need extra perpendicularities.
If F and G are disjoint, at most one of their six slots
can share a basis with a member of M, again proving the
bound.
