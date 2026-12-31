# Extra pairs around an isolated threefold ray

**Theorem, computer-assisted.** Consider a ray-critical KS family of
29 or 30 distinct real rays in dimension three with exactly twelve
geometric bases. Impose all perpendicular pairs and all geometric
bases. Suppose X occurs three times, all its neighbours occur once,
and each other ray occurs once or twice. Then the following bounds
hold.

| Rays | Extra perpendicular pairs E | All perpendicular pairs |
|---:|---:|---:|
| 29 | ≥ 27 | ≥ 63 |
| 30 | ≥ 29 | ≥ 65 |

Here a neighbour means any perpendicular ray, and an extra pair lies
in no basis. The general nonflat bounds in
[046g](../winner-backup/046g-extra-pairs-with-high-rays.md)
were 25 and 26 extra pairs for one threefold ray. The assumption
on the other multiplicities follows from
[056v](056v-two-nonorthogonal-high-stars.md).

We combine angular inequalities on all twelve bases with a second
obstruction on the nine bases away from X. Prescribing X forces an
active extra neighbour at every ordinary ray with two private mates
in the same base. This includes the leaves of a wholly shared base.

## 1. Prescribing the threefold ray

Use r for multiplicity, m for extra degree. Private rays have r = 1,
ordinary rays have r = 2. There are 34−n ordinary rays, numbering
five or four. Write W for the six mates of X in its three bases
and P for the b extra neighbours of X. By
[056y §5](056y-the-cost-of-a-common-mate.md), **b is two or three**.
All of W and P are private. Two members of W ∪ P can be perpendicular
only in a base through X.

All ordinary rays belong to the remaining nine bases. On these nine
bases join two when they share an ordinary ray. The graph is
subcubic and simple with girth at least five by the common normal
argument of [flat-data](../flat-data/check.py). It has 34−n edges.
For an ordinary ray, let the code ij count ordinary mates in its
two bases, with i ≥ j. Thus z = i+j is the number of such mates.

The rays outside X, W and P are **active**. Each has at most one
neighbour in W ∪ P by uniqueness of the common perpendicular.
Prescribing X at one leaves nine bases, each needing one active
choice. Impose also at most one per pair of active neighbours.
This problem is impossible, since otherwise the chosen rays and X
would give a colouring. Retain the constraints from the nine bases
and take an inclusion-minimal set F of extra pairs between active
rays keeping it impossible. The following two observations also
apply to the whole active problem before minimising.

* Every active private ray has an incident edge in F.
* Every ordinary ray of code i0 has an incident edge in F.

Indeed, omit a base containing the ray in question. At an ordinary
ray omit the base leaving a base with two private mates. By
[027c](../zero-arcs/027c-nine-required.md), the other eight bases
can be met with X at one, even imposing all perpendicular pairs.
If the omission was missed and the ray has no edge in F, select
that ray. In the ordinary case restore its other base by putting
both private mates at zero. This contradicts the choice of F.

At an active v write z(v) for the number of ordinary mates and put

    k_F(v) = z(v) + Σ_{uv in F} r(u).

If v has a mate in P, write ε(v) = 1, otherwise zero. We have

    k_F(v) ≤ 5−r(v)+ε(v),     k_F(v)+k_F(u) ≤ 8 on uv in F.        (1)

For the first bound apply 056y (1) at v with the other ray X.
The common perpendicular, if present, contributes at most one to
the correction a. A contribution from a mate of v requires a mate
in P. A contribution from W comes from an extra neighbour of v
discarded in k_F. The second bound follows from
[056n §4](056n-two-threefold-rays.md) since restricting to F can
only decrease k. Applying the first argument with **all** extra
neighbours retained gives r(v)+k(v) ≤ 6 for active rays, where k
counts all neighbours with the same weights. Thus for an ordinary
ray m ≤ 4−z.

## 2. Angular restrictions

Let M count extra ends on X and the ordinary rays, d = 2E−M,
H = Σ_private (m−2)₊, and let δ count private rays with m = 1.
Each private ray has m ≥ 1 by ray criticality, so for h private
rays we have δ = 2h+H−d. Let Z = Σ_ordinary z and R be the sum of
min(m,2) over ordinary rays with code at least 20.

Use the costs U at ordinary rays and X and the two savings D,D′
per base from [046f](../winner-backup/046f-both-mates-and-high-rays.md).
In particular use the hi row for each of the three bases through X.
The value of U at X is 561595 for b = 2 and 704812 for b = 3.
Let o indicate a five-cycle on the nine bases. This is the only
possible odd cycle since there are at most five ordinary rays.
Using units of 10⁻⁷, both residuals below must be nonnegative.

    155524 d − 129284 H + Σ U − Σ D − 10⁷,
    25·145450 d − 63500 H + 17(Σ U − Σ D′)
         + 8(446582 M + 122963 Z + 80500 o − 61000 R) − 25·10⁷.   (2)

These are 046f (1),(2) with the pentagon cost of
[056t §4](056t-twenty-five-extra-pairs.md) and its paired marker
deduction (2) at k = 0. The latter is local at an ordinary ray in
a wholly shared base. The presence of X causes no change. In the
graph joining two candidates in one base, the component of X can
contain only X and its private mates. Every other component is
a path or cycle as in 056t. The proof of 046f §4 applies after
discarding extra prohibitions at unavailable ordinary candidates.
The directed marker deductions use only components away from X.

The [degree checker](isolated_star.py) enumerates the 13 and 7
graphs on nine bases by the component generator of flat-data.
Their code multisets are distinct at a fixed order. For each b,
try E from zero to the entry claimed in the theorem minus one.
Try all ordinary m from [j = 0] to 4−z and all H from
max(0,d−2h) to d−h. Thus 0 ≤ δ ≤ h. For each residual separately
take the minimum available savings at total δ by convolution over
bases as in [056r](056r-blocked-candidates.md). A record consists
of H, δ and the ordinary degrees in labelled order. Here are all
remaining possibilities.

| n | E | Codes | b = 2 records | b = 3 records | Max H | Max δ |
|---:|---:|:---|---:|---:|---:|---:|
| 29 | 26 | 11 11 11 11 11 | 11 | 6 | 0 | 2 |
| 29 | 26 | 20 20 20 20 22 | 11 | 5 | 0 | 2 |
| 30 | 28 | 10 10 11 11 | 5 | 3 | 0 | 2 |
| 30 | 28 | 10 20 20 21 | 29 | 17 | 1 | 3 |

## 3. Horizontal contacts and the double star

Every neighbour of W ∪ P outside X and this set is active. Each
active ray appears at most once in the following count of active
rays touching W ∪ P.

    B = Σ_W m + Σ_P (m+1) ≥ 12+3b−δ.                               (3)

Indeed each member of P has two active mates and one extra neighbour
X. Write e for the number of edges in F. The number of all active
extra pairs is E−b−Σ_W m−Σ_P (m−1), hence

    e ≤ E−12−2b+δ.                                                  (4)

For a partial set of edges define dᵢ as its degree at i and
H₀ = Σ_active private (dᵢ−2)₊. Let s count active private rays of
dᵢ ≥ 2 without a mate in P. Such a ray can meet W ∪ P only by
spending an additional unit of H beyond H₀. By (3),

    s ≤ n−7−12−4b+δ+H−H₀.                                         (5)

Now consider the second row in the table. The two wholly shared
bases meet at a ray x of code 22. In every surviving record m(x)
is zero, so x has no neighbour in W ∪ P. At b = 3 we get
B ≥ 19 whereas at most 18 active rays besides x are available.

For b = 2 the maximum second residual is 1928992. Write the two
bases as {x,a,c} and {x,d,f}. Each of a,c,d,f ends at a base
with two private mates. As in
[056w §2](056w-twenty-seven-extra-pairs.md), for the marker from
a towards x take both disjoint chains a,x,d and a,x,f. With the
notation of 056t, their deductions give

    C(a)−H(a,d)−H(a,f) = (Y(a,d)+Y(a,f))/2 ≤ 122963−61000.

Here the two angles are complementary. Use 056t (2) at k = 0,
whose uniform upper bounds hold for each source angle separately.
Do the same at each of c,d,f towards x. No charge towards x has
been used in R since m(x) = 0. Thus the residual must reach
8·4·61000 = 1952000, a contradiction.

## 4. Search on five connected and four loose bases

All remaining records have five connected bases, called the core,
and four loose bases. Use labels starting at zero, with the
ordinary rays first. Use a for ray 10 in the table.

| Type | Shape | Five bases |
|---:|:---|:---|
| 0 | Pentagon | 015, 126, 237, 348, 409 |
| 1 | Path | 045, 016, 127, 238, 39a |
| 2 | Fork | 012, 034, 156, 278, 39a |

The [active search](active_five.cpp) uses the following reduction.
It keeps just X, the nine bases, the edges from X to P and the
edges of F. All geometric tests on this graph are necessary for
the original rays, even though several true pairs may be missing.

**Core.** Try every possible subset of P among private core rays.
Two such rays cannot be perpendicular or have a common neighbour
in the core. Put the other members of P on the first slot of
distinct loose bases. Generate F inside the core by trying all
subsets of possible pairs with active ends. At every insertion a
new triangle would be an unlisted geometric base and a four-cycle
would contradict uniqueness of the common perpendicular. Exclude
both. Use the symmetries of the five bases to minimise first the
chosen members of P and then the edge list. These symmetries
are obtained by permuting ordinary labels and permuting private
slots within the resulting image bases. Every base in each core
is determined by its ordinary subset.

**Loose choices.** Between two disjoint bases there is at most one
contact, by the square and common normal arguments. Try zero or
one edge at each pair of loose bases, using only active slots.
Try unused slots within a base in order of first use. Check (1)
and the triangle and square conditions. To remove symmetries record
for each slot the mask of loose bases it contacts, then sort these
three masks within each base. Keep the least list over permutations
of the loose bases preserving which ones meet P. No active edge
is incident to a member of P, so a specified such slot always
accounts for one zero mask. The remaining masks describe the
graph up to permutations of active slots because each pair of
bases has at most one edge.

**Crossings.** List all independent choices meeting each core
base once and all independent transversals of the loose bases,
always avoiding P. Every pair of such choices must have a conflict
across the two parts. At a partial graph take an unblocked pair
with few possible crossing edges. Branch on its first new crossing,
forbidding earlier choices in later branches. Only edges preserving
(1) and avoiding triangles and squares can be added. In particular
one can exclude all proposed pairs already at distance at most
three.

The degree upper bounds, H, (4) and (5) must hold for at least
one record. Additionally the rays requiring an incident edge by
§1 must have one or still be able to receive one. Their unfilled
counts on the two sides each lower-bound the number of further
edges needed in (4).

**Terminal test.** Once every pair is blocked, minimality of F
precludes further edges. First check that every retained edge
can be the unique conflict. For a crossing simply ignore it in
the test of pairs of choices. For an edge within one part allow
the choices in that part which would become valid after its removal.
Every remaining graph is refuted by
[squared_intervals.hpp](../squared_intervals.hpp) at depth eight.
This concludes the proof.

## 5. Reproduction

Run in this directory with assertions enabled.

    g++ -std=c++17 -O3 -march=native active_five.cpp -o /tmp/active-five
    python3 -B isolated_star.py /tmp/active-five

Counts of loose graphs below are per input core, hence summed
with possible repeats. Nodes count calls to the crossing search,
including the root and immediately rejected nodes.

| Type | b | Core inputs | Loose graphs | Nodes | Interval refutations |
|---:|---:|---:|---:|---:|---:|
| 0 | 2 | 3 | 280 | 983857 | 10652 |
| 0 | 3 | 3 | 314 | 140398 | 24 |
| 1 | 2 | 59 | 4784 | 15863591 | 14428 |
| 1 | 3 | 65 | 6879 | 9918433 | 12902 |
| 2 | 2 | 29 | 2627 | 32145235 | 173360 |
| 2 | 3 | 36 | 3956 | 27647111 | 352642 |
