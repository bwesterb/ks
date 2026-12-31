# Measuring the ban on extra pairs between shared rays

On 29 covered rays with twelve geometric bases, add one unit
clause per candidate extra pair of shared rays. Each clause
forbids its pair by [066j](../flat-cycles/066j-no-ordinary-extra.md).
This applies to a flat list, with every ray occurring once or twice.
It assumes that all geometric bases are present.

I repeated the paired trials of
[032c §4](032c-inside-the-slow-patterns.md) on the two patterns
that were slowest there. The change is bit 16 in
[ordinary.hpp](ordinary.hpp). Mask 25 combines it with the
six-untouched bound (bit 1) and the minimum extra degrees (bit 8).
It supersedes the older partial restriction in mask 13.
The experiment keeps the input lists intact to measure how much
the extra pair search itself changes.

## 1. Paired paths

For each pattern use the same 256 paths as 032c in all three modes,
cycling the run order. Cap each trial at 65,536 conflicts. A trial
hitting the cap contributes 65,536 to the sum and the CPU seconds
actually used. The conflict counts and cap indicators in modes
0 and 13 agree individually with 032c on all paths.

| flat12 | Mask | Conflicts | Capped | CPU seconds | Weighted ratio to original |
|---:|---:|---:|---:|---:|---:|
| 33 | 0 | 1,323,628 | 5 | 54.782 | 1 |
| 33 | 13 | 1,035,667 | 3 | 46.864 | .78024 |
| 33 | 25 | 151,266 | 0 | 22.475 | .11283 |
| 41 | 0 | 4,951,900 | 56 | 142.165 | 1 |
| 41 | 13 | 3,822,400 | 35 | 107.905 | .77868 |
| 41 | 25 | 3,238,169 | 29 | 95.285 | .65914 |

On 33, the new rule saves **89% of clipped conflicts and 59% of
CPU** relative to the original. The whole list can already be
omitted by [087](../path-frames/087-five-basis-path.md). Its
three shared rays with no shared mates made the old restriction
particularly weak. On 41 the savings are **35% and 33%**.

From mask 13 to 25, the conflicts increased on 4 paths and
decreased on 129 on line 33. On line 41 the corresponding counts
are 7 and 73. No new path hit the cap on either line. The final
column weights the clipped count by reciprocal path probability
before taking the ratio. Clipping and the selection of these two
lists limit what can be inferred about total enumeration time.

## 2. Two longer trials

The same split subproblems of ring5 pattern 335 as in 032c give
the following counts without clipping. Both belong to flat12 line
41, cover31 list 336. All six trials finished with no candidates.

| Saved probe | Original | Mask 13 | Mask 25 |
|---:|---:|---:|---:|
| 4 | 907,977 | 702,362 | 542,431 |
| 6 | 844,628 | 431,530 | 325,847 |

## 3. Verification

The [raw results](paired25.txt) have the columns of 032c. Run
`python3 -B compare_rules.py paired25.txt` to check the table
without the archive. To rerun both experiments use the environment
of 032c §5 and the following commands.

```sh
library="${KS_RESULTS:-$HOME/ks-results}/order27/lib/final.txt"
python3 -B run_rules.py --prefix "$PREFIX" --library "$library" --no-pair --slow
python3 -B run_rules.py --prefix "$PREFIX" --library "$library" --no-pair --sample 328 336 >fresh.txt
python3 -B compare_rules.py fresh.txt
```
