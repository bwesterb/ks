# One adjacent pair of centres leaves at most 35 extras

**Computer-assisted theorem.** Consider an uncolourable family of
29 distinct real rays in dimension three with exactly eleven
orthogonal triples. Include every perpendicular pair and every
triple. Suppose every ray lies in one or two triples, exactly one
triple contains two shared rays and no triple contains three.
This is [line 6](../flat-data/flat11.txt#L6). At most **35**
orthogonal pairs can lie outside the triples, so at most 68 pairs
are orthogonal altogether. The lower bound of
[040c](../turn-count/040c-tangent-turns.md) forces **exactly 35**
in a hypothetical example. A further improvement by one in the
lower bound would therefore exclude this incidence type.

[031f](031f-at-most-36.md) gives E ≤ 36. To exclude 36 the
[degree-first checker](upper.cpp) of
[031c](031c-bases-and-ends.md) now supports a further restriction
on line 6. The optional argument `charges` activates it.

## The additional restriction

Use the centre table of
[031b](031b-adjacent-centres.md) and its units of 10⁻⁷.
Here A = 155524, B = 26240, D = A−B. Once all centre degrees are
fixed, let W be the sum of their four costs including surcharges
and let T = 2E−50−Σ_centres m. Here m is the extra degree.

Write d = Σ_private (2−m)₊. By 031b,

    max(−T,0) ≤ d ≤ floor((W+50A+TB−10⁷)/D).

Reject an empty interval. While proposing private degrees in
order, subtract (2−m)₊ from the remaining upper allowance. Each
unassigned slot i with current upper degree uᵢ will use at least
(2−uᵢ)₊ more. Store their sum over each suffix and reject when
it exceeds the remaining allowance. Without the option, use the
trivial initial allowance 50, since there are 25 private slots.

Every other test and symmetry restriction is as in 031c. In
particular, strict cycles are tested during the search, and at
complete graphs the final test uses the sign equations of
[026g](../flat-winners/026g-no-four-bowties.md).

## Reproduction

Run from this directory with assertions enabled. The optional
compiler flag `-DREPORT` prints progress every 500 million nodes.

```sh
g++ -DREPORT -std=c++17 -O3 -march=native upper.cpp -o /tmp/ks-upper
/tmp/ks-upper 6 36 charges < ../flat-data/flat11.txt
```

| Stage | Count |
|---|---:|
| Centre placements | 146,926 |
| Prefixes reaching the degree recurrence | 50,003 |
| Complete degree assignments reaching the fitting tests | 1,963,930,949 |
| Nodes in the private pair search | 21,488,778,169 |
| Strict cycle rejections | 623,044,892 |
| Coloured complete graphs | 34,420 |
| Sign rejections | 102 |
| Unresolved graphs | 0 |

Counts can include repetitions. The run took about 51 CPU minutes.
The old command without the option reproduced the line 6 count
at E = 38 and the line 2 count at E = 39.

## Separate lower-bound cross-check

The original [031b checker](search.cpp) also finished at N = 32.
This independently excludes E ≤ 32 and agrees with
[031e](031e-path-of-high-rays.md). It is unnecessary for the
stronger lower bound of 040c.

```sh
g++ -std=c++17 -O3 -march=native search.cpp -o /tmp/ks-line6
/tmp/ks-line6 32
```

The check used 65,255 centre placements, 13,894 prefixes,
12,904,769,411 search nodes and 5,978,762,853 forced pairs.
It ended with 37,968,796 strict cycle rejections, 1,518,571
sign rejections and zero unresolved leaves.
