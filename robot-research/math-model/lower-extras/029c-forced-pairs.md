# Forcing and choosing extra edges by compatible covers

The [029](029-open-pairs.md) test can also tell the solver that an open
edge is forbidden. When it cannot make a deduction it can often suggest
a useful branch. In a paired run the solver spent **46% less CPU time** on
the same 28 cubes as 029. Both run orders improved every cube, with total
speedups 1.85× and 1.81× relative to the original solver.

The cubes are partial assignments on 29 rays with 12 or 13 bases. The experiment leaves all the geometric
filters in place. These are measurements of a search procedure. They
do not establish a lower bound on the number of rays.

## A requirement conditional on one extra edge

Use the graph G, open pairs O, d present extra edges and family F of
required rows from 029. Let S ⊆ O be the added pairs in a hypothetical
uncolourable completion with no new triangles or squares. Rows may come
from any valid positive clause.
For an open pair e define

    Fₑ = { C ∩ R(e) | C ∈ F and e ∉ C },

where R(e) contains the open pairs individually compatible with e in
the current G. Give Fₑ the same relation as F. An empty row requires
infinite cost. Then

    e chosen  ⇒  E ≥ d + 1 + τ(Fₑ).

Indeed S minus {e} must hit every remaining row using choices compatible
with e, and its own choices must be mutually compatible. This also proves
the inequality for any subfamily of Fₑ. In particular a finite proof
that no such cover exists forces e absent. It suffices to retain the
rows used in that proof. Unconditional failure of an entire row gives
a conflict by 029.

An equivalent case split orders one row and branches on the first
chosen pair in it. The later branches assume the earlier pairs absent.
If the first r branches fail, none of those r pairs is possible. This
follows by taking the earliest present one, which would satisfy all
the assumptions of its branch. To propagate a later failure one must
keep the earlier proofs too. The code only saves the first failure
and uses the pooled reasons when every branch fails.

This is an application of [failed-literal probing in SAT](https://fmv.jku.at/papers/BiereJarvisaloKiesl-SAT-Handbook-2021-Preprocessing-Chapter-Manuscript.pdf#page=5).
Here the probe solves a restricted transversal covering problem by
bounded search. Eliminating a branch does not require that any
individual positive clause has become a unit.

**Example.** In [flat12](../flat-data/flat12.txt) line 9, seed 1,
probe 1, saved row 26 (d = 18), consider these two independent exact
transversals of the current graph.

    X = {0, 5, 8, 12, 14, 15, 18, 22, 25, 26}
    Y = {0, 6, 7, 9, 12, 13, 18, 22, 25, 27}

Their only open blocking pairs are respectively {8–14, 18–26} and
{13–18, 18–27}. Adding 18–26 would leave no way to block Y. The first
choice would create the square 18–26–11–13–18, the second the triangle
18–26–27–18. Therefore 18–26 is forbidden and X forces **8–14**.
There is still a compatible cover of the tested subfamily.

## What the hook actually does

[guidance.hpp](guidance.hpp) uses up to 64 rows on up to 64 variables.
[guided-hook.hpp](guided-hook.hpp) takes at most the first 80 eligible
rows per residual width from 2 through 7, in increasing width and then
solver order. It stops before the union exceeds 64 variables or after
128 raw rows or 64 retained rows. As in 029 a superset of an earlier
row is redundant. The hook skips the test if fewer than three rows remain
or if there are more than 32,768 original positive clauses. Neither
limit can cause a false rejection.

* Among the options in up to 20 rows of minimum width, take a pair with
  the most occurrences across all retained rows. Break ties in solver
  variable order. Use its first row and try that row's options by
  decreasing frequency.
* Allow an 80-step search including the root. A complete failure gives
  the standard 029 conflict. If the first option failed but a later
  search succeeded or timed out, forbid that first option.
* If the first option succeeded or timed out and the root width is
  at most four, prefer its variable for the next SAT decision. The
  solver retains its usual choice of sign. This preference carries
  no logical force.

For a forced absence, build the 029 conflict clause from the first
failed branch's rows and append the negative of that edge. All its
other literals are false now. The negative literals for present extras
preserve every used triangle or square obstruction. Positive literals
for excluded alternatives in cited rows prevent extra choices from
appearing. The same exceptions as in 029 apply for level-zero exclusions
and native negative reasons implied by present extras. In every model
falsifying those other literals the refutation under e is still valid.
Use Mini's existing fUnit to store and enqueue this consequence, then
return to propagation. If fUnit declines a unit, no restriction is added.

### A separate implementation simplification

In the same temporary solver copy, replace the sequential counter for
the existing E ≥ K condition with the check

    2K ≤ ∑ᵥ popcount(av[v]).

Mini keeps av exactly on open and chosen extra edges. This tests
d + |O| ≥ K and becomes E ≥ K on a complete assignment. When it fails,
the positive clause on every currently excluded variable is valid,
since even making every other variable true would miss K.

In the original encoding each extra variable is assigned to its first
pair of disjoint bases. Two chosen edges in one such group would form a
new triangle or a square with the bases, so the number of occupied groups
equals E. Thus the counter and the lazy rule impose the same condition
on complete assignments. The lazy version can propagate less. The
script aborts on attempted fallback with an active lazy bound. The
comparison uses exactly the old K, without [029b](029b-unequal-bases.md).

## Independent checks

[guided-check.cpp](guided-check.cpp) uses the [029 archive](sample.txt.xz),
the independent exact transversal enumeration and the direct triangle
and square check from [check.cpp](check.cpp). It compares the packed
subset test to scalar insertion, then rechecks every deduction using
only the cited rows. The second recursion uses neither a step limit nor
sibling exclusions. For a rejected e it starts with e selected. Every
entry in the “with cover” column also has a separately checked cover
of all retained rows without e. Other rejected branches were followed by
timeouts. Ties in row order and variable numbering follow the replay
enumeration. The live solver can have additional positive clauses.

| bases | nodes | skip | conflict | reject one pair | of those, with cover | prefer a pair |
|---|---:|---:|---:|---:|---:|---:|
| 12 | 3,357 | 146 | 1,282 | 258 | 170 | 1,671 |
| 13 | 4,149 | 164 | 1,408 | 279 | 202 | 2,298 |

The checker also tries 20,000 deterministic random covering problems on
4–11 variables, using budgets of 1–9 steps. Direct subset enumeration
verified 2,917 conflicts and 2,085 rejections including 1,095 followed
by timeout. To reproduce both tests, run here with assertions enabled.

    g++ -std=c++17 -O3 -march=native guided-check.cpp -o /tmp/guided-check
    xz -dc sample.txt.xz | /tmp/guided-check

## End-to-end results

[guided.py](guided.py) reuses the tracked solver, exact source hashes,
cube patch, [probes](probes.txt), command-line options and library of
[029](029-open-pairs.md#end-to-end-test). It changes only temporary
copies and alternates the order within each pair of runs. Both binaries
finished every cube with no candidates. CPU time includes startup and
clause generation on a shared Ryzen 9 9900X.

| bases | cubes | original conflicts | guided conflicts | original CPU s | guided CPU s |
|---|---:|---:|---:|---:|---:|
| 12 | 8 | 1,219,086 | 587,846 | 29.07 | 17.36 |
| 13 | 20 | 9,096,355 | 4,655,733 | 204.41 | 108.71 |
| all | 28 | 10,315,441 | 5,243,579 | 233.48 | 126.07 |

Swapping the order of every pair gave 234.07 versus 129.17 CPU seconds
with identical conflict counts. The hook made 9,485,063 calls,
2,699,743 conflict deductions and 1,064,349 successful assignments of
a forbidden pair. It guided 5,213,583 decisions. The lazy cardinality
test had zero conflicts on these cubes. The speedup measures the whole
combination of propagation, branching, representation and cardinality
changes. These cubes were used in tuning, so new cubes and larger
searches could behave differently.

In a separate paired comparison against the **029 hook** using
`--against-open`, CPU time went from 169.93 to 110.76 seconds (1.53×),
and conflicts from 7,546,439 to 5,243,579. The guided version was faster
on 26 of the 28 cubes. Compare CPU times only within each run, since
background load varies.

The following means use the timestamp counter around the hook only,
including clause collection, explanations and enqueuing, excluding
subsequent SAT propagation. Bins use the current SAT decision level.

| level | calls | mean ticks | mean ticks in reversed order |
|---|---:|---:|---:|
| 0–4 | 539,869 | 10,003 | 10,087 |
| 5–14 | 8,941,325 | 14,246 | 14,666 |
| 15+ | 3,869 | 15,146 | 16,197 |

**Positive controls.** Use the same 188 planted abstract eleven-base
graphs as 029, with relaxed options and no pattern library. A second
pass sets the lower bound on E to each planted graph's own number of
extras. Both binaries emitted every planted graph and agreed on the
whole candidate multiset per control in each pass.

| test | total outputs each | cover conflicts | forced absences | lazy count conflicts |
|---|---:|---:|---:|---:|
| normal | 23,466 | 1,208 | 611 | 0 |
| with planted E floor | 20,622 | 1,207 | 610 | 1,526 |

**Reproduction.** Use the same dependency prefix and library as in
[029](029-open-pairs.md#end-to-end-test). The first command runs just
the positive controls. The others also run the timed cubes.

    python3 -B guided.py --prefix "$PREFIX"
    python3 -B guided.py --prefix "$PREFIX" --category all --library "$LIBRARY"
    python3 -B guided.py --prefix "$PREFIX" --category all --library "$LIBRARY" --reverse

Use `--against-open` to replace the original baseline with the 029 hook.
Each result line gives tag, version, CPU seconds, conflicts, output count,
hook calls, hook conflicts, hook ticks, forced absences, guided decisions,
lazy count conflicts and three (calls, ticks) pairs in level order.
