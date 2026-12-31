# Can three of the ones reconstruct every ray?

Fix the graph. Call S a one-failure selection if it is independent
and meets all bases except one. Ask whether **some three rays of
S** generate the whole graph by common perpendiculars.

**Result on the controls.** Every graph tested in the two large
collections below admits such an S. On CK31, Peres33 and the cubic
39 this works for **every** S. But the moving 36 gives an exact
ray-critical counterexample to even the existence of a generating
triple of arbitrary rays. And Peres shows why the neighbour
case in [071](071-three-generators.md) is needed.

## 1. Short rings

Classify by the first successful test from 071. A hexagon may
have chords. The neighbour column only allows a neighbour of
a cycle vertex. None of the graphs in the table need the
extra allowance in 071 for a neighbour of a triangle completion.

| Input | Graphs | Pentagon | Hexagon | Pentagon and neighbour |
|---|---:|---:|---:|---:|
| Order 25 | 31 | 29 | 0 | 2 |
| Order 26 | 1,067 | 1,060 | 2 | 5 |
| Order 27 | 524 | 520 | 4 | 0 |
| Order 28 | 153,991 | 152,519 | 1,347 | 125 |
| Recorded graphs, 31–46 | 21,153 | 20,883 | 249 | 21 |

The inputs through 28 are **excluded abstract candidates**.
The recorded graphs are the selected data of
[069e](../valuations/069e-finiteness-on-the-controls.md).
No claim is made that all numerical input graphs admit exact
representations. The discrete tests check uncolourability
of the supplied graphs. Neither collection establishes the
existence of such generators at an untested order.

## 2. Restricting the generators to a selection

| Input | One-failure selections | With generating triple | Graphs with at least one failing selection |
|---|---:|---:|---:|
| Order 25 | 4,176 | 4,172 | 2 |
| Order 26 | 191,240 | 191,215 | 8 |
| Order 27 | 94,984 | 94,984 | 0 |
| Order 28 | 30,691,128 | 30,688,483 | 286 |
| Recorded graphs, 31–46 | 3,488,510 | 3,486,007 | 250 |

Every graph has at least one successful selection.
In one round, adjoin all vertices with at least two neighbours
in the preceding set. On the order-28 inputs the best triple
lying in a one-failure selection takes these numbers of rounds.

| Rounds | 5 | 6 | 7 | 8 | 9 | 10 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Graphs | 91,662 | 61,809 | 406 | 67 | 33 | 13 | 1 |

A proof for all small KS systems would give a short list of
unknown angles and a special kind of selection to seek. Even
the maximum number of rounds here is empirical. The labels of
the new rays and the decisions about which pairs to use are
still part of the search.

## 3. Exact real examples

| System | Size of S | Selections | Generating triples per S |
|---|---:|---:|---:|
| CK31 | 9 | 38 | 68–74 |
| | 10 | 4 | 95 |
| | 11 | 24 | 127–130 |
| Peres33 | 10 | 192 | 35–41 |
| | 12 | 8 | 84 |
| [Cubic 39](../base-types/056c-a-rigid-cubic-example.md) | 12 | 1,080 | 81–121 |
| | 15 | 16 | 199–228 |
| [Moving 36](../fields/049c-arbitrary-fields-and-a-motion.md) | all | 264 | 0 |

In CK31 there are 1,988 independent generating triples, 410
with the two blockers in 071 §3. Every S contains one of the
latter generating in five rounds. In 48 selections some
unrestricted triple even suffices in four.

In Peres33 all 936 generating triples are independent, and
none has the two blockers. No pentagon or hexagon generates,
but a pentagon and neighbour suffice. In each S the fastest
triple takes seven rounds. In the cubic 39 there are 2,403
independent generating triples, including 207 with the two
blockers. Every S has one of the latter taking at most nine
rounds.

In the 36-ray example there is **no** independent generating
triple, hence by 071 none at all. The example is important
for testing proposed generalizations from the recorded data.

## 4. Replay

[triples.cpp](triples.cpp) tries every independent triple,
caching the number of rounds. It checks the short-ring result
against this unrestricted test. To enumerate S, block the
three members of a chosen failed basis and branch on an unhit
remaining basis with fewest available choices. This counts
each such S once since the choices are unique within S and
every vertex is covered. The same recursion without a failed
basis verifies uncolourability. Standard error shows the totals
and four distributions, in order

1. ring type (0,1,2,3 in order of 071, 4 for no generator),
2. best depth among all independent triples,
3. best depth among the selections,
4. worst over selections of their best depth.

Here 99 means failure. Standard output contains just the graphs
lacking any successful selection. Run with C++20 and assertions
enabled, from this directory.

    c++ -O3 -std=c++20 triples.cpp -o /tmp/triples
    for n in 25 26 27
    do
        /tmp/triples < ../../data/order$n/candidates.g6
    done
    gzip -cd ../../data/order28/candidates.g6.gz | /tmp/triples
    xz -cd ../valuations/real46.g6.xz | /tmp/triples
    python3 -B examples.py
    python3 -B examples.py --graphs > /tmp/ks-triple-graphs
    while read -r g
    do
        printf "%s\n" "$g" | /tmp/triples
    done < /tmp/ks-triple-graphs

The last four graphs are CK31, Peres33, cubic 39 and moving 36
in that order. [examples.py](examples.py) uses the supplied
exact orthogonality data and counts the triples in each S.
