# No full basis at thirteen bases in the flat case on 29 rays

Take 29 distinct real rays with thirteen geometric bases
and all perpendicularities. Suppose every ray belongs to one
or two bases. Call the ten twice-used rays ordinary and the
nineteen others private. A full basis consists entirely of
ordinary rays.

**Theorem, computer-assisted.** An uncolourable system under
these assumptions has **no full basis**. Consequently the graph
whose vertices are bases and edges are shared rays consists of
three paths and at most one cycle, with exactly three odd
components. Isolated vertices count as paths. Of the original
426 patterns, only **fifteen** meet these conditions and the
bound of two isolates.

## 1. Choosing a full basis

Each ray deletion allows a colouring by
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
By [094e](094e-two-pendant-neighbours.md) the only remaining
full-basis profiles are 000 and 001. The profile of F is the
sorted list of the degrees of its three neighbours in the
basis graph, each decreased by one.

For a ray x let r(x) count its bases and put

    k₀(x) = sum of r(y)−1 over its mates in those bases,
    k(x)  = k₀(x) + sum of r(y) over its other perpendicular neighbours.

Choose a full basis F of highest profile and then highest
sum of k on its three axes. For a full basis the sum of k₀
is six plus the sum of its profile digits. Thus it is six or
seven, and comparing those sums recognises exactly the profile
ties. By [094](094-two-loose-bases-at-thirteen.md) at most two
bases are isolated.

Again a ray of multiplicity two with four private mates must
have at least two extra neighbours. Otherwise remove the ray and
the mates. Prescribe zero at the sole extra neighbour if present,
possible on the remaining 24 rays by
[093](../forced-one/093-two-wings-at-twenty-four.md).
Put the ray back at one and all four mates at zero.

## 2. Checking both profiles

Use the full-basis generator of 094 §§3–4. The three axes
and their three neighbouring bases leave nine further bases.
Generate the words and identify interior rays as there, imposing
the preceding extra-neighbour test in the degree bounds.

Check completions by the residual search of
[092c](../eight-off/092c-extra-pairs-through-twenty-nine.md)
with the same extra-neighbour test. The complete neighbourhoods
of the axes are available at initialisation. All their extra
neighbours are plane rays. No axis has any unmet reservation
for a further neighbour since it already has two ordinary mates.
Hence their k sum is known exactly. Elsewhere the search's
running k is a lower bound, including reservations for still
needed neighbours. Reject when the running sum at a tied full
basis exceeds the chosen maximum. This search does **not** use
the exclusion of extra ordinary pairs from
[094h](094h-all-ordinary-pairs.md).

| Profile | Words | Generator visits | Records | Search nodes | Branch rows |
|---|---:|---:|---:|---:|---:|
| 000 | 250 | 102,251,227 | 18,919,641 | 965,930,340 | 667,204,029 |
| 001 | 559 | 140,597,103 | 52,923,527 | 4,971,641,059 | 3,402,261,592 |

No interval test or unresolved case remained. We ran 50 and
112 batches, respectively. Their inputs, up to ordering of the
words and their associated symmetry lists, are the two unsplit
inputs below. The [builder](last_full.py) produces the two C++
sources byte for byte as run.

Use Bash, Python 3 and a C++20 compiler with assertions enabled.
This is a long check. The last command prints the list of
fifteen diagrams and their numbers of maximum matchings.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-094i.XXXXXXXX")
python3 -B last_full.py "$w"
for k in 000 001
do
    python3 -B flat.py "$k" | "$w/generate" 22229 -3 stream | "$w/run13"
done
python3 -B last_full.py
~~~

## 3. What remains

Maximum degree two and thirteen vertices with ten edges give
three path components. The girth is at least five and at most
two paths are singletons, so at most one cycle fits. By 094h
ordinary rays form an independent set whenever their edges form
a matching. Thus [097h](../six-choices/097h-five-at-twenty-nine.md)
excludes a matching of six. In a union of paths and cycles a
maximum matching leaves one vertex in each odd component.
There must therefore be at least three odd components and,
by parity, exactly three.

Here are all fifteen possibilities by order of the paths and
cycle, with one-based line numbers in
[flat13](../flat-data/flat13.txt).

| Cycle | Three paths | Lines in the same order |
|---|---|---|
| None | (1,1,11), (1,3,9), (1,5,7), (3,3,7), (3,5,5) | 307, 309, 313, 315, 325 |
| 5 | (1,1,6), (1,2,5), (1,3,4), (2,3,3) | 87, 88, 89, 91 |
| 6 | (1,1,5), (1,3,3) | 149, 151 |
| 7 | (1,1,4), (1,2,3) | 221, 222 |
| 8 | (1,1,3) | 302 |
| 9 | (1,1,2) | 305 |

All fifteen have maximum matching size five. This is a
restriction on the graph of bases alone, before the further
tests on private rays and extra pairs.
