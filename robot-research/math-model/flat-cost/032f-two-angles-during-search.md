# Two angles during the search for extra pairs

The useful count for an unfinished graph is often the number k
of equations on a pair of angles inside **one generated piece**.
See [105c](../local-freedom/105c-counting-equations-from-a-path.md)
for the mathematics. We can do this even when the total number
of pairs is unremarkable.

* Of 3,240,073 decisions in an archived survey, **683,287** have
  a piece with k ≥ 2. In that group **616,509** are geometrically
  impossible, and in another **59,712** we prove that the selected
  piece has only finitely many placements up to rotation. This
  leaves **7,066** unresolved.
* In a separate solver comparison at thirteen bases the simplest
  polynomial test saved **23% of conflicts and 5% of CPU at 29**
  and **28% of conflicts and 12% of CPU at 30**. The comparison
  uses 748 paired trials, each run to completion. The solver
  used no finiteness tests.

These are results on samples. The archived survey counts repeated
visits. There is no reason to expect the solver to save a fraction
of its time equal to the fraction of impossible visits.

## 1. Survey

Replay exactly the trials of [032e](032e-edge-counts-during-search.md).
At each decision after propagation, try every induced path on four
vertices. Closure adds a vertex whenever two of its neighbours are
known. If a path endpoint has a mate in the neighbourhood of the
next vertex, it is enough to take the first of the two, since
each recovers the other.

For each closure S of size at least ten, count

    k = e(S) − 2|S| + 5.

Select the largest k, breaking ties by larger size and then by
first encounter. The size columns below separately describe the
largest closure of any path, without the k criterion.

| Rays | Bases | Decisions | Some closure ≥22 | Some closure is all | k ≥ 1 | k ≥ 2 |
|---:|---:|---:|---:|---:|---:|---:|
| 29 | 12 | 577,512 | 137,969 | 12,016 | 154,642 | 77,877 |
| 29 | 13 | 868,638 | 308,320 | 34,470 | 323,045 | 178,027 |
| 29 | 14 | 76,083 | 35,277 | 5,486 | 34,258 | 22,229 |
| 30 | 12 | 538,516 | 153,593 | 17,581 | 159,332 | 90,884 |
| 30 | 13 | 954,480 | 361,828 | 44,331 | 361,130 | 229,692 |
| 30 | 14 | 224,844 | 113,472 | 20,685 | 114,109 | 84,578 |
| Total | | 3,240,073 | 1,110,459 | 134,569 | 1,146,516 | 683,287 |

For the 1,146,516 positive cases apply the two-angle calculation
in [chain.hpp](chain.hpp), with A,B > 0. Take the next vertex
and its two parents to minimize the sum of the parents' maximum
partial degrees, then the sum of the bit lengths of their
coefficient masses. The mass of a direction is the sum of the
absolute coefficients in its three components. After each cross
product remove the common integer content and powers of A,B.

Before computing a dot or cross product stop if the product
of the masses exceeds 2⁶⁰, or if the sum of maximum partial
degrees plus one reaches 128. These are safe bounds on the
output because each ordered pair of components contributes at
most once, and the metric increases the exponent of each
variable by at most one. Stopping is inconclusive.

* **733,633** have an edge polynomial with all nonzero coefficients
  of the same sign, proving impossibility.
* **405,414** more have a nonzero polynomial. This leaves at most
  one continuous parameter for the selected piece.
* **74** have only identically zero edge polynomials with this
  construction. **7,395** more reached a size limit.

In the same positive cases apply the determinant signs of
[104f](../projective-incidences/104f-perpendicular-pairs-through-eighteen.md)
to the **whole** current graph. This rejects 422,950 visits.
The overlap is 375,203, giving **781,380** rejections in total
before varying the path. More elaborate checks of complete
graphs are in [057zzaj](../path-signs/057zzaj-signs-and-rank.md).

## 2. How often do two equations leave finite choices?

Restrict to the 683,287 with k ≥ 2. Of these 110,568 survived
both initial tests. For these use the following exact, sufficient
test implemented in [chain_finite.hpp](chain_finite.hpp).
It deals with the positive real solutions of the equations.

Strip a common monomial from each nonzero polynomial separately.
Substitute B = 71A+620 modulo 65,537. Ignore any polynomial
whose total degree is not preserved as univariate degree.
If a sublist of the resulting univariate polynomials has gcd one,
the corresponding original polynomials have no common nonconstant
factor. Indeed a common factor over the rationals could be taken
primitive over the integers and would divide each of the originals
there. Its degree would have to survive specialization, by
additivity of degree in each product. A common complex factor
would likewise give a common rational factor, for example by
taking gcds over the rational function field in one variable
and checking the univariate contents as well.

Order the retained polynomials by degree. If the first degree
is d and the gcd first becomes constant at degree D, there are
at most **dD** possibilities for A,B. To see this take a generic
linear combination of the polynomials used so far. For each
irreducible factor of the first polynomial, divisibility of the
combination by that factor is a proper linear condition. Avoid
all finitely many such subspaces, then apply the plane Bézout
bound to the first polynomial and this combination. Each
positive parameter pair determines at most one placement up to
rotation, since projective directions also identify reflection
through the origin. Any extra conditions of distinctness can
only decrease the number.

Already the first path gives a finite bound on 74,005 visits.
For each of the 110,568 try up to forty other paths generating
the same piece. The new parameters need not coincide with the
original ones. A contradiction in any construction is decisive,
and otherwise take the best finite bound. Only surplus equations
actually computed before a size limit are used.

| Outcome | Visits |
|:---|---:|
| Rejected by the two initial tests together, counting their union | 572,719 |
| Rejected by changing the path | 43,790 |
| Finite bound, no contradiction found | 59,712 |
| Neither conclusion | 7,066 |

Of the 59,712, the upper bound on the number of placements
is one in 212 visits, at most four in 4,984, at most sixteen
in 17,136 and at most 64 in 38,287. Finite includes zero.
No bound on the number of placements of rays outside the
selected piece follows without more information.

## 3. Putting the test in the solver

Use the [hook](chain.inc) in a temporary copy of the archived
solver from 032c. All three modes use thirteen bases and the
six-untouched budget, bit 1 of [032c](032c-inside-the-slow-patterns.md).
Each ray lies in one or two of the bases.

* Mode 0 is the baseline.
* Mode 1 peels to the 3-core before trying paths. Skip a graph
  when a previous graph considered by this check contained all
  current core edges. Stop the path search early on a positive
  k for a path covering the entire core. Try one selected path
  with positive k. Test only the polynomial signs and identically
  vanishing constructed vectors.
* Mode 3 also applies the determinant signs to the 3-core if
  a path was tried and the polynomial test was inconclusive.

A shortcut can miss a cut. Every actual cut is justified by
the current edges alone. A determinant contradiction gives a
clause on all the extra pairs of the core. For a polynomial
contradiction use the three path edges and the two parent edges
of each vertex needed in the calculation. Include the failed
edge, if any. Retain the steps giving the first six vertices to
justify the chart in 105c. Drop edges already required by the
basis list. The disjunction of the negations of the remaining
edges is the new solver clause. There is no need to specify
any absent pairs.

For 29 take all 78 lists with profiles 000 and 001 remaining
after [094c](../loose-thirteen/094c-three-paths-and-a-cycle.md).
There are also 78 remaining lists of profile 011, omitted from
this measurement. Use four descents of depth six per list.
For 30 use all 218 archived flat lists and two descents of
depth seven per list. Use the same random descents in all three
modes, cycling the order of the modes. The first budget was
65,536 conflicts per trial. At 29 one trial reached it in at
least one mode. At 30 twelve did. Rerunning these thirteen
triples of trials with a budget of 1,048,576 completed all of
them. No trial returned candidates.

The table uses these completed trials, replacing the first run
in **all three modes** for each repeated case. All times are
CPU seconds including process startup and reading the library.
The replay column comes from a second run with identical conflict
and clause counts. The first run used separate workers for the
two orders. The replay ran them consecutively.

| Rays | Trials | Mode | Conflicts | Polynomial cuts | Sign cuts | CPU | Replay CPU |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 312 | 0 | 1,056,060 | 0 | 0 | 42.69 | 43.53 |
| 29 | 312 | 1 | 812,292 | 66,331 | 0 | 40.49 | 41.48 |
| 29 | 312 | 3 | 810,485 | 66,310 | 5,185 | 40.67 | 41.85 |
| 30 | 436 | 0 | 2,681,810 | 0 | 0 | 82.61 | 82.93 |
| 30 | 436 | 1 | 1,928,750 | 108,674 | 0 | 72.92 | 71.63 |
| 30 | 436 | 3 | 1,889,997 | 107,859 | 12,234 | 74.72 | 74.60 |

At 29 the conflicts in mode 1 decreased in 181 trials, stayed
the same in 114 and increased in 17. At 30 these counts are
99, 331 and 6. Weighting each trial by reciprocal descent
probability gives conflict ratios of 0.769 and 0.725 to mode
0. For this sample I would use mode 1. The extra determinant
check in mode 3 saves further conflicts but costs time.

These runs cover sampled branches of flat lists only. The first
survey uses different budget rules, depths and case selection.
For example, the 29-ray twelve-base cases there have since been
excluded by [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
Neither calculation estimates the total cost of enumerating all
bases at either order.

## 4. Checking and replay

From this directory use Python 3.10 or later with assertions
enabled. The first command checks and summarizes the saved
[survey](chain_survey.xz) and [search](chain_search.xz) rows.
The second reruns both with the archive and library prefix of
032c §5. It requires a C++20 compiler and prints fresh timings.

    python3 -B chain_search.py
    TMPDIR="$HOME/tmp" python3 -B chain_search.py --replay "$PREFIX"

Add `--only survey` or `--only search` for one part. The
[driver](chain_search.py) expands the 25-vertex determinant
checker to 32 slots in a temporary header. It checks every
survey row against the decision counts of 032e and every
replayed search row against the saved data apart from CPU.

The survey columns are trial number, order, bases, list index,
depth, path weight, conflicts and cap flag followed by the
counters in `observeChain` of [chain.inc](chain.inc). In the
search file they are repetition, order, bases, list index,
depth, mode, conflicts, cap flag, CPU microseconds, polynomial
calls, polynomial cuts, determinant cuts, sum of clause lengths,
output lines and path weight. Each order has its initial rows
followed by any repeated trials.
