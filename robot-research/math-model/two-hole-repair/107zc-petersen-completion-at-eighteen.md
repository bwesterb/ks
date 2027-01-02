# Petersen completion removes the restriction on repeated rays

Keep the nine lists of
[107zb §1](107zb-which-ordinary-pairs-extend.md). Thus the nine
real bases include every geometric basis on their union, there
are at most five marked slots, every available ray occurs once
or twice, and exactly four available rays occur twice.

**Theorem, computer-assisted.** Allow arbitrary extra
perpendicularities, even between two twice-used rays. The
conclusion of 107zb still holds. An independent selection on
available rays meets at least eight of the nine bases except
for the unique rigid example over ℚ(√6) of
[107za](107za-yu-oh-and-a-pentagon.md).

In particular, for an uncolourable family of at most thirty
real rays with thirteen geometric bases, take two independent
choices hitting four of them. Mark each slot in the other nine
bases perpendicular to either choice. **If the list hypotheses
hold, the two choices extend to meet twelve** by 107za §§3–4.

## 1. The forced triangle

The cases of an empty list, padding to five marks, and no
list with three doubled rays work exactly as in 107zb. Use
the 102 systems of that note. Allow all contacts in the solver
of [090g](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md).
When a graph passes both real tests, save the graph with its
list masks and exclude the conjunction of all extra contacts
in it.

In addition to 107za there are thirty labelled graphs to
check, all on the same list system, number 45 in the generator
order. It has lengths 2,2,2,2,2,3,3,3,3 and contains the lists

    0 7    1 8    2 9    3 4    5 6
    7 8 9    10 11 14    12 13 14    15 16 17.

The first returned graph has these common normals.

| Pair | Normal | Opposite pair | Normal |
|:---|---:|:---|---:|
| 1,3 | 8 | 2,5 | 9 |
| 1,2 | 16 | 3,5 | 15 |
| 1,5 | 6 | 2,3 | 4 |

By the Petersen completion of
[049q §1](../fields/049q-nineteen-fixed-vertices.md),
perpendicularity in the first two rows forces it in the third.
Indeed for four vectors the three ways to take a dot product
of cross products give, up to sign, the differences among

    (a·b)(c·d),    (a·c)(b·d),    (a·d)(b·c).

Two equalities force the third. Hence 6 and 4 are
perpendicular. But they also both have neighbour 0. The
basis 0,4,6 occurs in no list. This contradiction persists
under every addition of contacts to the returned graph.

Each of the thirty graphs gives such a contradiction.
The checker tries each set of four rays, looking for all
six common normals and two perpendicular pairs in opposite
positions. It accepts a contradiction only if a forced pair
and a common neighbour have no list containing all three.

## 2. Replay

From this directory use [four_repeats.py](four_repeats.py)
with the CaDiCaL installation prefix P of 090g. This is the
unrestricted version of 107zb §3. Only systems 45 and 67
had to be rerun after the unrestricted first pass there.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/four-all.XXXXXXXX")
python3 -B four_repeats.py --all --solver "$w/check.cpp"
c++ -O3 -march=native -std=c++20 -I.. -I"$P/include" \
    "$w/check.cpp" "$P/lib/libcadical.a" -o "$w/check"
python3 -B four_repeats.py | "$w/check" > "$w/log" 2> "$w/left"
python3 -B four_repeats.py --all --check "$w/log" "$w/left"
~~~

The 58,637 selection clauses gave 36,637 sign cuts and 13,974
interval cuts. Every system ended with status 20. Geometry cut
counts may depend on the solver order. The only other recorded
graph, on system 67, was checked in 107za and 107zb.
