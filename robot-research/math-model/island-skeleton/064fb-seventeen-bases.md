# One ordinary cap generates through seventeen bases

Let X be a ray-critical uncolourable family of at most thirty
distinct real rays in dimension three. Impose all geometric
bases and perpendicular pairs. Write T for the number of bases.
Use an ordinary 45° cap, selecting all x with |p·x| > 1/√2
in unit representatives.

**Theorem, partly computer-assisted.** Through T = 17 one
such selection misses just one basis and **generates every
ray of X** by repeated common perpendiculars within X. Its
internal squared cosines already generate the full field
of squared cosines, by
[064b](064b-the-field-from-an-island.md).

Here are strict lower bounds on the area of generating poles
with one miss, in millionths. The last two columns give lower
bounds on the number of different selections, and on how many
different bases can occur as the missed basis of such a selection.

| T | Area | Selections | Possible misses |
|---:|---:|---:|---:|
| 12 | 513285 | 26 | 5 |
| 13 | 400888 | 20 | 4 |
| 14 | 289664 | 15 | 3 |
| 15 | 199839 | 10 | 2 |
| 16 | 90144 | 5 | 1 |
| 17 | 841 | 1 | 1 |

A missed basis is exceptional if every axis belongs to no
other basis and has degree three. Apply
[107zzk](../two-hole-repair/107zzk-generation-at-any-base-count.md)
to obtain generation for any one miss outside these exceptions.
By [107zzl](../two-hole-repair/107zzl-two-exceptional-bases.md)
at most three bases are exceptional, and from fifteen onward
at most two. The proof of [064fa §1](064fa-generating-caps.md)
now gives the table. At seventeen bases the area estimate uses
[039i](../islands/039i-moving-the-pole.md). In detail,

    0.0419 − 2 · 0.020529465 = 0.000841070 > 0.

The subtraction is per exceptional **basis**, even if it
accounts for several islands. The three fixed external contacts
must all be selected, restricting the pole to one sector as
in 064fa. The result at smaller T already follows from
[064f](064f-generating-islands.md).

The same substitution in 064fa §2 gives at least **nine**
unordered pairs of different generating selections from
perpendicular poles at thirteen bases, with at least **three**
pairs having different misses. At fourteen bases there are at
least **two** unordered pairs from perpendicular poles.
Run [generating_caps.py](generating_caps.py) with
`--seventeen` to check the arithmetic.
