# At most 36 extra pairs with eleven flat bases

**Computer-assisted theorem.** Consider 29 distinct real rays in
dimension three, with every ray lying in one or two of the eleven
orthogonal triples. Include every orthogonal pair and every triple.
If the system is uncolourable then at most **36** orthogonal pairs
are outside the triples, so at most **69** pairs are orthogonal
altogether. For [line 6](../flat-data/flat11.txt#L6) there must be
**33 to 36** extra pairs by [031e](031e-path-of-high-rays.md).

[031c](031c-bases-and-ends.md) gives E ≤ 37 and
[026g](../flat-winners/026g-no-four-bowties.md) excludes line 7.
To exclude E = 37 on the other six lines I ran the same
[checker](upper.cpp) as 031c, with exactly the same proof.
The recurrence and masks there cover every E ≤ 39. In particular
they cover 37 with no change of constants or pruning rules.

Run from this directory with assertions enabled.

```sh
g++ -std=c++17 -O3 -march=native upper.cpp -o /tmp/ks-upper
for i in 1 2 3 4 5 6; do /tmp/ks-upper "$i" 37 < ../flat-data/flat11.txt || exit 1; done
```

| Line | Prefixes | Profiles | Nodes | Cycles | Coloured |
|---:|---:|---:|---:|---:|---:|
| 1 | 115 | 24,395,783 | 207,100,999 | 4,499,140 | 71 |
| 2 | 1,182 | 113,074,131 | 10,915,740,569 | 255,886,738 | 441 |
| 3 | 611 | 46,499,446 | 118,448,113 | 2,097,587 | 0 |
| 4 | 8,906 | 148,873,238 | 1,447,572,028 | 25,051,871 | 12 |
| 5 | 5,802 | 217,685,183 | 2,429,028,701 | 37,614,276 | 82 |
| 6 | 85,969 | 77,075,463 | 1,117,713,143 | 16,003,337 | 28 |

Prefixes count centre placements reaching the degree recurrence.
Profiles count complete degree assignments reaching the fitting
tests. Nodes count calls to the private pair search. Cycles count
strict cycle contradictions, including those at the prefix test.
Coloured counts complete graphs admitting a colouring. Counts can
include repetitions.

The six runs took about 35 CPU minutes in total, 21 of them on line 2.
Over 16,235,603,553 nodes, strict cycles rejected 341,152,949 branches.
All 634 remaining complete graphs had a colouring. There were zero sign
rejections and zero unresolved graphs.
