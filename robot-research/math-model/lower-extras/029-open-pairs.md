# Compatible covers of surviving colourings

A lower bound on the number E of extra right angles can depend on the
*particular* search node, including its excluded pairs. On the [006
sample](../../for-math-model/006-lean-and-search.md), one small subproblem
refutes 3,185 of 7,506 nodes and improves [013](../flat/013-flat-pair-budget.md)
on another 1,851. This uses only the full bases, colourings and the
absence of squares. It applies also to nonflat graphs and complex rays
in dimension three. The comparison with 013 uses its real flat hypotheses.

These are cuts of partial assignments. They do not exclude an entire
basis pattern, give a uniform bound E ≥ 30, or count independent samples.
The sample is clustered by descent and contains many deep nodes.

## A requirement with a short proof

Let G contain all edges known present. Its triangles are the full list
of bases, with no others allowed, and all rays belong to bases. Let O be
the pairs still open. Each by itself creates neither a triangle nor a
square in G. The remaining pairs are excluded. Write d for the number
of edges of G outside bases. Every completion has the form G + S for
some S ⊆ O, with E = d + |S|. Two distinct rays in three dimensions
have at most one common orthogonal ray, so squares are forbidden.

For every independent set X of G meeting every base exactly once, put

    C(X) = { xy ∈ O | x ∈ X and y ∈ X }.

Choose **any** family F of these rows, including a small subfamily.
Make a reflexive symmetric relation R on their union. Distinct e and f
are related if G + e + f creates neither a triangle nor a square.
Write τ for the minimum size of a set Q meeting every row in F with
Q × Q ⊆ R, or infinity if none exists. The empty family has τ = 0.

**Theorem.** Every uncolourable completion satisfies E ≥ d + τ.

**Proof.** Each X is still a colouring unless some member of C(X)
is added. Thus S meets every row. Restrict S to their union. The result
still meets all rows and every two of its pairs are compatible by the
hypotheses on completions. This proves the bound. ∎

The same proof allows any other positive clause guaranteed to be met
by S. A private ray still of degree two must gain a neighbour if we
also assume vertex criticality. Indeed a colouring after its deletion
extends by choosing this ray exactly when neither base mate is chosen.
This extra assumption is unused in the main replay table.

**Tiny example.** In [flat13](../flat-data/flat13.txt) line 61, seed 1,
probe 2, saved row 10, consider

    X = {0,6,7,10,12,18,22,25,28}
    Y = {1,3,9,10,12,18,21,25,27}.

Their rows consist of pairs from 18 to {0,7} and from 18 to {1,3},
respectively. Every choice in the first conflicts with every choice
in the second. Three create new triangles through 18 using 0–1, 0–3
or 7–3. The fourth creates the square 1–18–7–5–1. Thus two rows already
suffice, although neither forces a single pair.

## Two ways of checking the requirement

The [path consistency idea of Mackworth, §§4 and 7](https://www.cs.ubc.ca/~mack/Publications/AI77.pdf)
applies to a constraint problem whose variables are the rows and whose
values are possible pairs. Here the same pair can be used in several
rows. Store one shared relation on values, with the following safe
deletion rule. For each required row C, delete (e,f) from R unless

    ∃ g ∈ C,  (e,g) ∈ R and (f,g) ∈ R.

When the diagonal (e,e) disappears, delete e entirely. Repeat to a
fixed point or until a required row is empty. A compatible cover Q
survives every deletion, by taking g ∈ C ∩ Q. In testing a pair that
jointly blocks C, at least one of its members blocks at least half
of C. This saves many tests.

A second method branches on a shortest unmet row. On choosing e, drop
all rows it hits and forbid everything incompatible with e. For the next
sibling, exclude e too, partitioning covers by their first chosen member
of the row. If looking for a cover within budget b, decrement b on each
choice. Any greedy collection of pairwise disjoint residual rows lower
bounds the number of further choices. Exceeding a step limit gives
*unknown*, never a refutation. A failed tree uses only rows branched
on or cited at leaves. Its other rows may be omitted, since each
branch split is valid regardless of which row was shortest. This gives
a short conflict explanation for the solver.

In [clauses.hpp](clauses.hpp) both tests share one matrix. For a ray v
let I(v) be the mask of open pairs incident with v and put

    U(v) = ⋃ { I(w) | vw ∈ G }
    V(v) = U(v) ∪ ⋃ { U(w) | vw ∈ G }.

The incompatible pairs of xy, omitting xy itself, are exactly

    (I(x) ∩ V(y)) ∪ (I(y) ∩ V(x)) ∪ (U(x) ∩ U(y)).

The first two terms give adjacent new sides of a triangle or square.
The last gives opposite new sides of a square. Its two witnessing
endpoints are distinct since x and y have no common neighbour. Every
new forbidden cycle must use both added pairs. Three or four new
sides of a cycle can evade this matrix, so passing is only necessary.

## Replay on the same recorded nodes as 006

Run `python3 -B replay.py` here with Python 3 and g++ supporting C++17.
[replay.py](replay.py) checks each [shape](../flat-data/README.md)
against G. [check.cpp](check.cpp) checks the graph hypotheses, enumerates
independent exact transversals, and checks every entry in the matrix
directly. A second recursion without pruning by siblings or time limit
rechecks the sufficient rows of every failed search and verifies each
finite reported lower bound at one less than the claimed cost.

Use rows of width at most eight, in increasing width and then enumeration
order. Skip supersets of earlier rows. Stop at 64 retained rows or
before exceeding 64 different open pairs. This only weakens the bound.
Columns count refuted nodes. Fast and full have 100 and 2,000 recursive
steps, respectively. All full feasibility tests in this table resolved.
The last column is mean wall time per fast test in microseconds on a
shared Ryzen 9 9900X, g++ 15.3, `-O3 -march=native`. It includes selecting
the short rows, indexing the pairs, building the matrix and searching.
It excludes generating the transversal list and the other checks.
The solver already has its positive clauses.

| T | d | nodes | path | fast | full | fast μs |
|---|---|---:|---:|---:|---:|---:|
| 12 | 0–8 | 61 | 1 | 1 | 1 | 2.34 |
| 12 | 9–11 | 356 | 41 | 41 | 51 | 4.35 |
| 12 | 12–14 | 1,157 | 315 | 304 | 347 | 5.68 |
| 12 | 15–17 | 1,264 | 712 | 682 | 736 | 6.95 |
| 12 | 18–20 | 475 | 376 | 375 | 379 | 8.09 |
| 12 | 21–23 | 44 | 43 | 43 | 43 | 6.42 |
| **12** | **all** | **3,357** | **1,488** | **1,446** | **1,557** | **6.31** |
| 13 | 0–8 | 269 | 8 | 9 | 11 | 3.07 |
| 13 | 9–11 | 1,238 | 149 | 136 | 157 | 4.68 |
| 13 | 12–14 | 1,771 | 757 | 723 | 780 | 6.23 |
| 13 | 15–17 | 794 | 607 | 605 | 613 | 6.89 |
| 13 | 18–20 | 75 | 66 | 66 | 66 | 5.51 |
| 13 | 21–23 | 2 | 1 | 1 | 1 | 3.11 |
| **13** | **all** | **4,149** | **1,588** | **1,540** | **1,628** | **5.67** |

For survivors we also search with budgets, counting any interruption
as possible. At T = 12 this improves max(d, 013) on 519 of 1,800
survivors, including eight with bound at least 30. The largest is 31
on line 10, seed 1, probe 42, saved row 56, where d = 19 and 013
gives 25. At T = 13 it improves 1,332 of 2,521, reaching 28 on line
119, seed 2, probe 8, saved row 51, where d = 13 and 013 gives 19.
These are conditional inequalities. A stronger test may still refute
these nodes. Optional `--degree` adds minimum degree clauses before
truncation, which can displace useful colouring rows.

## What changes in the solver

The [existing solver](../../experiments/order28-run/solver/kbH.cpp)
already generates all colouring clauses, degree clauses and optionally
the local clauses from `loc.h`. Its [Mini](../../experiments/order28-run/solver/mini.h)
already forbids triangles and squares as edges are assigned and
propagates positive clauses. The new inference combines many of these
conditions before deciding the next edge. All its cuts are implied
by the original constraints.

[solver-hook.hpp](solver-hook.hpp) takes unmet positive clauses of widths
2 through 7 from Mini's bit counters after propagation and the ring
test. It reads up to 80 per width and considers up to 128 raw rows,
64 distinct pairs and 64 retained rows. With at least three remaining
rows, it tries the 100-step search. This differs from the replay in
both row selection and availability of other positive clauses.

On a refutation give `resolve()` the clause consisting of

* the negations of all present extra edges, and
* the positive literals for all currently excluded alternatives in
  the original rows cited by the failed tree.

Level-zero exclusions are fixed. We can also omit exclusions explained
solely by present edges. In this version the reason codes strictly
between `CBASE` and `NOREASON` for a false pair are the triangle or
square path, `BBASE-r` and `PBASE`. See `Mini::why`. In any assignment
falsifying the resulting clause, all used incompatibilities persist,
and the cited rows still have no additional alternatives. The same
failed tree applies. This explanation depends on the solver version.

## End-to-end test

[bench.py](bench.py) copies the tracked [order-28 solver](../../experiments/order28-run/solver)
from revision `cf4b5dbb` and applies the tracked [cube patch](../../experiments/order28-run/split/cube.patch)
from `92286e53`. It checks source hashes, compiles a baseline, inserts
the hook into the temporary copy and compiles again. It runs each pair
of searches consecutively, alternating which binary starts. CPU seconds
include loading the library and generating the clauses. Both versions
finished all 28 cubes with zero candidates. Each cube is a fixed list
of decisions on extra pairs, using the same lexicographic constraints
as the original run.

| bases | cubes | conflicts before | conflicts after | CPU s before | CPU s after |
|---|---:|---:|---:|---:|---:|
| 12 | 8 | 1,219,086 | 860,536 | 23.91 | 20.62 |
| 13 | 20 | 9,096,355 | 6,685,903 | 174.58 | 143.99 |
| all | 28 | 10,315,441 | 7,546,439 | 198.50 | 164.61 |

The hook cut 3,593,861 times in 11,810,747 calls. This run took 17%
less CPU time overall and improved 25 of the 28 cubes. Swapping the
order in each pair gave identical counts, 206.62 versus 168.77 CPU
seconds and improvements on 21 cubes. Timings on shared hardware are
noisy. Selection favours cubes completed in the original run. The whole
search could behave differently.

**Positive controls.** Use each graph in [eleven.g6](../../experiments/interval-test/eleven.g6)
of minimum degree at least three. Keep its bases fixed. Leave every
fourth absent pair and two thirds of the extras undecided by index
modulo 4 and 3. Pin the rest as in the graph. Use the relaxed solver
flags in `controls()` and `run()`, with no pattern library. All 188
controls emitted the planted graph. The two versions agreed on the
full candidate multiset for each, 23,466 outputs in total. The hook
made 1,275 cuts on 118 controls. These abstract graphs test for false
cuts, with no assumption that they are representable by rays.

**Reproduction.** Both binaries require g++, nauty and CaDiCaL as in
the order-28 experiment. Give the prefix containing the headers and
the two static libraries `libnautyL1.a` and `libcadical.a`. Only the
timed search needs the archived order-27 forbidden-pattern library
`order27/lib/final.txt`, SHA-256
`80a0e17a20a55557992b11432f988cdf16eeaffe699cf915c74f18cfe5fb7c73`.
That library is separate from this directory.

    python3 -B bench.py --prefix "$PREFIX"
    python3 -B bench.py --prefix "$PREFIX" --category all --library "$LIBRARY"

The first runs just the positive controls. The second runs those and
the timed cubes. Each result line gives tag, version, CPU seconds,
conflicts, hook calls, hook cuts and output count. Use `--reverse` to
swap the order in each pair.

## Data provenance

[sample.txt.xz](sample.txt.xz) retains only public graph records and
their indices from the four 006 files `nodes.T.seed`. Each header
`# T seed probe shape` is followed by rows `d level G O` with two graph6
strings. Probe, shape and saved row numbers start at one. Vertex numbers
start at zero. Shape indexes [flat-data](../flat-data). The accompanying
[probes.txt](probes.txt) gives T, seed, probe, shape and the signed
decision list for every archived run with status 0 and recorded time
above 0.3 seconds. No run times or absolute paths are needed to replay
the saved nodes. To verify the conversion from the original files run

    python3 -B replay.py --archive "$DIRECTORY_WITH_NODES_FILES"

The archive's ENDS sampler used the CHAIN solver with an extra
`DOPEN` dump of the open pairs before branching. It selected a random
flat structure, descended one to four random splits and sampled the
states printed every 499 decisions after the existing rules. For each
T it used 60 probes with seed 1, a 10 s limit and up to 60 saved nodes
per probe, then 20 probes with seed 2, a 90 s limit and up to 100 saved
nodes. Of 160 probes, 118 supplied nodes. The dump records the graph
as `G` and open neighbours as `av[v] & ~G[v]`. The archive controls
which samples were saved under those time limits. The paired timing
test above starts the tracked solver afresh from the archived cubes.
