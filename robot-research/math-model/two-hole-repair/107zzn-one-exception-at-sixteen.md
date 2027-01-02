# At most one exceptional basis already at sixteen

This extends [107zzm](107zzm-one-exceptional-basis.md) by
one basis. As there, X is a ray-critical uncolourable family
on at most thirty distinct real rays in dimension three. Use
every orthogonal pair and all T geometric bases.

**Theorem, partly computer-assisted.** For T ≥ 16 at most
one basis has three private axes of degree three. Hence for this
range of T any ray x omitted by at most fourteen bases occurs
in an independent selection with just one miss which generates X.
This includes all shared rays when T = 16.

For the consequence at T ≥ 16, double the exceptional basis
if present and off x. Use [107zze §1](107zze-many-misses.md)
and [107zzk](107zzk-generation-at-any-base-count.md).
At smaller T use [107zzl](107zzl-two-exceptional-bases.md)
when at most thirteen bases miss x. The case of fourteen
bases off a private x at T = 15 is separate.

For ordinary caps use the proof of
[064fb](../island-skeleton/064fb-seventeen-bases.md). The area
of poles giving a generating selection with one miss exceeds

    T = 16     0.131203 − 0.020529465 = 0.110673535,
    T = 17     0.0419   − 0.020529465 = 0.021370535.

Since each individual selection costs at most 0.020529465
in area, this yields at least **six** and **two** different
such selections respectively.

## 1. Fourteen-basis diagrams

Take T = 16 and suppose there are two exceptional bases.
Remove them with their six axes. As in 107zzm we seek a
cover of the rows of the remaining fourteen bases by two
disjoint contact triples. Their n ≤ 24 rays have exactly
the original multiplicities.

The first twelve bases can be ordered on at most 22 rays,
the first thirteen on at most 23. Use the proof of 107zzm
§3 with j+10 replacing j+9. Keep the bounds of multiplicity
five at a ray, multiplicity sum nine in any basis and seven
on an extra pair. Use the determinant signs after each
stage before extending.

| Bases | Graphs | Passing signs |
|---:|---:|---:|
| 12 | 32,303 | 28,717 |
| 13 | 145,749 | 114,341 |
| 14 | 732,081 | 463,821 |

For clarity the final count by n before imposing the last
multiplicity tests is

| n | 21 | 22 | 23 | 24 |
|---|---:|---:|---:|---:|
| Signed | 4 | 522 | 40,709 | 422,586 |

## 2. Two groups

Use exactly the tests of 107zzm §§1–2 and §4. The rows of
every signed bare diagram fit in 128 bits. The largest
number observed before the final multiplicity tests was 103.
All interval calls already exclude the graph on the n rays,
without restoring the exceptional axes.

| Graphs | Bare rows | Nodes | Graphs with cover | Pass signs | Pass intervals |
|---:|---:|---:|---:|---:|---:|
| 463,616 | 26,241,110 | 356,298,184 | 11,762,271 | 263,812 | 0 |

For a replay use [the driver](two_groups.py) with assertions
and a C++20 compiler supporting unsigned 128-bit integers.
The check takes about twenty minutes on one core.

    nice -n18 python3 -B two_groups.py --sixteen
