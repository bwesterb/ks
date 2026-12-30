# Thirteen interiors and a bound of fourteen through order thirty

**Theorem, computer-assisted.** In real dimension three fix **any**
orthonormal frame. An uncolourable system with at most thirteen
rays off its three coordinate planes contains one of the following
sets up to permuting the axes and their signs.

* [Conway–Kochen 31](../../experiments/local-minimality/ck31.txt).
* [Peres 33](../../experiments/local-minimality/peres33.txt).
* The 34-ray integer configuration below.

All three are ray-critical. This is a containment theorem regardless
of criticality, the number of bases or the presence of the axes in
the original question. We may impose all geometric bases and pairs.

Consequently any uncolourable set on **n ≤ 30** has **at least
fourteen interior rays in every frame**. In the notation of
[047](047-twelve-interior-rays.md),

    deg(x)+deg(y)+deg(z) ≤ n − 11       on a base,
    deg(x)+deg(y)+h      ≤ n − 14       on an extra pair,
    Σₓ r(x) deg(x)       ≤ (n − 11) T   over T listed bases.

In the second line the common normal must be absent and h counts
the other rays in the span of x,y. The first line bounds the
degree sum by **18 on 29 rays, 19 on 30**. The averaging and
matching argument of [048d](../frame-budget/048d-small-ray-counts.md)
now gives **n ≥ 25** independently of previous full graph searches.
This remains below the known order exclusion.

## 1. The integer example

The 34-ray system has 19 bases and 78 perpendicular pairs. Include
the axes and the eighteen plane rays given by all signed coordinate
permutations of (0,1,1) and (0,1,2), identifying antipodal points.
The thirteen interiors are

    (1,±1,±1)    all four,
    (2,1,1),     (2,1,−1),     (2,−1,1),
    (1,2,−1),    (1,−2,1),     (1,−2,−1),
    (1,1,2),     (1,1,−2),     (1,−1,−2).

In [recover13.py](recover13.py) these use the convention of
[completion.py](completion.py), so 3 encodes (√2)² = 2.
The code verifies uncolourability and that deleting any single
ray gives a colouring.

## 2. Searching on just the thirteen interior rays

Pass to an inclusion-minimal uncolourable subset. The cases with
at most twelve interiors are settled by 047 and
[047b](047b-twelve-forces-conway-kochen-or-peres.md). Thus the
only case to check has thirteen interiors R, each in a base since
the subset is critical. Complete R by adjoining all axes, the
plane normals hᵢ(x) and their perpendicular mates as in 047.
The completion is uncolourable, since all other plane rays can
be restored as in 047 §1. We do **not** assume that deleting
an interior would make this completion colourable.

Construct G from the interior triples and side bases of the
completion. The bases covering R in the critical subset are also
present in the completion, so G has no isolated vertices. The
same generation, octant assignment and search over necessary
relations as in 047 and 047b apply. In particular we use *all*
geometric side edges in G whether or not the corresponding plane
rays were in the original set. This point matters in the test
for a missing side edge below.

## 3. Exact reductions on the log equations

At the end of each branch the necessary equalities of vᵢ values
give homogeneous integer equations in two log ratios per interior.
For each imposed perpendicular pair take the two forms u,w from
047 (3) satisfying exp(u)+exp(w)=1. In particular both must be
strictly negative. [logs13.cpp](logs13.cpp) first substitutes
the equations into **all** forms with a common positive scale,
so equalities of forms remain meaningful.

If two forms coincide, so do their partners in the exponential
equations. Add this linear consequence and repeat as long as
the rank increases. Exclude zero forms. Test strict negativity
by combining forms with positive coefficients to eliminate a
variable, as in Fourier–Motzkin elimination. If a resulting list
exceeds 50 distinct forms, stop this test with no conclusion.
Finding a zero instead proves impossibility.

Finally use the equations to check for forced coincidences.
Two rays in the same octant with two equal log ratios coincide.
If two rays have equal signed log ratio vᵢ and equal sign σᵢ
then they have a common normal in plane i. This excludes a
common interior neighbour. It also requires any perpendicularity
between them to be an edge of G. All arithmetic here is integer,
using checked 128-bit intermediate products.

For the remaining records apply the plane construction and the
depth-one interval test of 047b §2. This leaves eleven records.

## 4. Recovering a critical subset

The rational rank test in 047b §3 applies in two ways.

* In three records the equalities have rank 25 on 26 variables
  and all exponent forms agree modulo the equations. Hence the
  forms equal −log(2), fixing every interior. In all three rows
  the resulting set is the one in §1. Its completion is critical.
  Omitting even one member would allow a colouring, since any
  further plane rays can always be restored.
* In the other eight records, delete one interior z and retain the
  recorded relations among the other twelve. A choice of z gives
  rank 23 on 24 variables with all exponent forms again agreeing.
  The twelve interiors are thus prescribed. Their completion is
  Conway–Kochen in six records and Peres in two. Their plane rays
  are auxiliary at this point, so one must still account for z.

Let R₀ be the twelve prescribed interiors and X₀ their completion.
Since our subset is critical, z lies in some base. It cannot be
a third interior on an edge of R₀, since every such edge has a
plane normal, as checked directly. Thus z lies in a side base with
some x in R₀. Its only possible directions are

    z = x × (x × eᵢ),      x in R₀,     i = 1,2,3,

where eᵢ is the ith axis. Discard members of R₀ and deduplicate.
For each possibility complete R₀ ∪ {z}. The following are the
counts by size of this enlarged completion.

| X₀ | 34 | 36 | 38 |
|---|---:|---:|---:|
| Conway–Kochen | 4 | 16 | 0 |
| Peres | 0 | 0 | 24 |

For each enlarged completion and **each** plane ray of X₀,
including axes, the checker finds a colouring after deleting that
plane ray. Hence every plane member of X₀ must be present in the
original critical subset. This would give X₀ as a proper
uncolourable subset, contradicting criticality. This step uses
only exact arithmetic in ℚ(√2). It rules out all eight records
in the critical thirteen-interior case.

## 5. Reproduction

First verify 047 and 047b. Then in this folder run

    python3 -B verify13.py

Use standard Python with assertions and a C++20 compiler supporting
128-bit integers. The run takes about 75 minutes on the test
machine. The runner pipes about six GB of records through the
log tests. The last steps use [recover13.py](recover13.py).
These are the counts, allowing repetition as in 047.

| Stage | Count |
|---|---:|
| Input graphs | 964,358 |
| Octant assignments passing the initial test | 167,503,282 |
| After symmetry and orders | 40,918,943 |
| Starting the search | 6,318,053 |
| Nodes | 290,290,136 |
| Final records | 49,558,687 |
| Excluded by a zero form | 45,955,055 |
| Excluded by strict signs | 3,127,063 |
| Forced duplicate | 2,265 |
| Two common normals | 18,171 |
| Missing side edge | 798 |
| Tested by intervals | 455,335 |
| Surviving intervals | 11 |

The eleven zero-based indices after the log tests are
0, 1, 878–882, 3788, 3790–3792.
