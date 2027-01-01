# Two pendant neighbours at every full basis

Take 29 distinct real rays in dimension three with thirteen geometric
bases, using every perpendicular pair. Assume each ray occurs in one
or two bases. Join bases with a shared ray. A full basis has degree
three and a pendant basis has degree one.

**Theorem, computer-assisted.** In an uncolourable family **every
full basis has at least two pendant neighbours**.

Delete two such neighbours at each full basis. There remain three
paths, possibly also one cycle. **The former full bases are now
path endpoints.** The possibilities for the incidence graph reduce
to 78 of 426. This includes all 29 surviving patterns with no full
basis.

## 1. The last case to check

Every deletion of a ray loses a basis and hence permits a colouring
by [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
By [094c](094c-three-paths-and-a-cycle.md) there are at most two
isolated bases, full bases never meet each other, and each full
basis has a pendant neighbour. Sort the three degrees next to a
full basis and subtract one from each, giving its profile. The only
possibilities are 000, 001 and 011. If 011 occurs, it is maximal.

Use the frame at a maximum of type 011, following
[094 §§3–4](094-two-loose-bases-at-thirteen.md). Split by the exact
number j of isolated bases. As in 094c we can leave in some cases
already excluded by the ban on adjacent full bases. There are 560
words and 48,053,999 generator visits per run. All three checks
ended without an interval test or unresolved case.

| j | Records | Nodes |
|---:|---:|---:|
| 0 | 5,822,776 | 633,947,956 |
| 1 | 16,430,571 | 2,349,605,058 |
| 2 | 8,622,942 | 1,547,899,907 |
| Total | 30,876,289 | 4,531,452,921 |

The [driver](packed.py) uses a [transposed index](packed.inc)
for the branching rows. An extra pair is a variable. A row is a
set of variables at least one of which has to be chosen. Store
the set of rows containing each variable in groups of 512 bits.
After dropping the rows hit by the latest choice, accumulate
masks for rows offering at least one, two, three, four open
variables. An empty row ends the branch. Look at the rows with
at most three options first. If none are short, inspect all live
rows. As in 094, a variable incompatible with all options of
an unhit row can be discarded. Dropping variables may make the
initial masks overestimate row lengths, which can postpone
pruning. Before branching, intersect the chosen row again with
the current open set. The priorities among choices and tied
rows are only for speed. With no threefold ray the extra check
for a private ray next to a neighbour of a threefold is vacuous.

### Reproduce

From this directory use Bash, Python 3 and g++ with C++20 and
assertions enabled.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-094e.XXXXXXXX")
python3 -B packed.py "$w"
python3 -B flat.py 011 > "$w/011"
for j in 0 1 2
do
    "$w/exact" 22229 "$j" exec < "$w/011" | "$w/run13"
done
python3 -B shape.py
~~~

The first two runs used restarts at records 750,000 and 9,000,000
respectively. All 9 and 35 overlapping log entries agreed, including
the node counts through records 889,112 and 9,207,747. The replay
uses single streams. I compared the generated word list, solver
source and log-order header byte for byte with the originals and
repeated the record counts with the public generator.

## 2. A direct count of the shapes

With f full bases, deleting two pendant neighbours at each leaves
13−2f vertices, 10−2f edges and maximum degree two. Each component
is a path or a cycle. The difference between the two counts gives
three paths, including singletons. As in 094c, cycles have length at
least five and at most two paths are singletons. At most one cycle
is possible.

Mark each former full basis. All marks are at path endpoints and
none are adjacent by [094b](094b-disjoint-full-bases.md). The deletion
is unambiguous up to isomorphism even with three available leaves.
To reverse it, attach two new pendant vertices per mark. Thus each
path can be described up to reversal by a pair (n,a) giving its
order and its number of marks. We have

    0 ≤ a ≤ min(2,n−1),       Σ (n+2a) + c = 13,

where c is the cycle length or zero. Take multisets of three pairs.
With one mark c ≤ 7. Two marks already need five path vertices,
so c = 0 then. The ten initial edges give f ≤ 3 as before.

| Full bases | No cycle | c = 5 | 6 | 7 | 8 | 9 | Total |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 14 | 5 | 4 | 3 | 2 | 1 | 29 |
| 1 | 20 | 4 | 2 | 1 | 0 | 0 | 27 |
| 2 | 18 | 0 | 0 | 0 | 0 | 0 | 18 |
| 3 | 4 | 0 | 0 | 0 | 0 | 0 | 4 |

[shape.py](shape.py) also checks the results one by one against
the [flat list](../flat-data/flat13.txt) after the exclusions.
The other thirteen-base counts of [098a](../threefold/098a-counting-the-patterns.md)
give **2,367 of 9,388** in all.

In the archived sample of 094c, `python3 -B tally.py --timing`
assigns one initial timeout and 20 clipped trials reaching the
cap to 011. Two initial timeouts and 35 clipped trials reaching
the cap remain. Five weighted probes with a total of 118.75
estimated hours are removed. The other five total 79.03 hours,
out of the original 884.69. They all lie in group 000, which
includes the patterns without a full basis. This small sample
does not determine the speedup across the full list.
