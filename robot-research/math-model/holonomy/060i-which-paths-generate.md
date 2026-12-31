# When do the six paths generate the whole system?

Fix a finite uncolourable family X of distinct real rays in
dimension three. Keep all perpendicular pairs and specify a list
of bases. **Label** rays by the four antipodal octants of any
reference frame whose coordinate planes avoid X. This is proper,
since rays with the same label cannot be perpendicular. For each
pair of labels take any one of the alternating paths of
[060h §1](060h-six-alternating-paths.md). Its support consists of
the bases witnessing its initial and final singletons and all
backward steps. Use the rays in these bases as starting rays.
Each internal basis already has two of its rays on the path.
For an endpoint basis it suffices to add one of its other rays.

**Computer-assisted results.** For Conway–Kochen 31, Peres 33 and
the cubic 39, **every generic reference frame and every choice
of six paths and witnesses generate the whole system**. Generation
means repeatedly adjoining a ray of X with at least two known
neighbours in X. Their cross product determines it. This assumes
the orthogonality graph or suitable instructions for which pairs
to use. It does not reconstruct the graph from six abstract paths.

* On Conway–Kochen 31 even the endpoints of **one contact per
  label pair** suffice, without retaining any witness bases.
* The 36-ray example that admits a motion shows that the choice
  of reference frame can matter. One explicit frame allows all
  six paths to live inside a closed set of 30 rays. In a second
  explicit frame every choice generates all 36.

There is also a general hand criterion for generation, including
the deletion setting of 060h. It describes the obstruction in
terms of colourings of proper subsets.

## 1. The exact test

Call C closed when the two-neighbour operation adds nothing. If
C is proper, its complement R is a **fort**, meaning nonempty with
at most one neighbour outside R at every member. See
[034d](../skeleton-general/034d-forts-and-counterexamples.md).
Use the induced problem on C, retaining precisely the bases
fully contained in C. A colouring is an independent selection
meeting these bases.

**Criterion.** Fix any proper four-labelling of X. Every choice
of six path supports generates X if and only if **each proper
closed C has a colouring using at most two labels**.

Indeed in C any two labels meet each retained basis in their
union. The directed test of 060h §1 is exact for using only
these two labels. Along a path, selecting the first singleton
candidate forbids the next candidate, forcing its mate, and so
on until the final singleton cannot be met. If no path exists
the reachability construction gives a selection. Every path
with its witnesses inside C is also a path in X. Conversely,
if some six supports fail to generate X, their closure is such
a C with a path for every pair. This proves both directions.
It suffices to check maximal proper closed sets since a colouring
using at most two labels restricts to any subset.

More generally, a prescribed collection of additional starting
rays suffices for **every** choice of paths just when it meets
each fort for which X minus the fort admits no such colouring.
This is immediate by applying the same proof to closed sets
containing those starts.

**Deletion version.** Suppose G−v has a proper three-labelling,
where G is the ray graph. Use the three P and three Q problems
of 060h §3. Every choice of the six cycles generates X if and
only if **each proper closed C containing v admits a colouring
using at most two labels away from v**. Indeed P tests v = 0 and
Q tests v = 1. Apply the same proof with both tests on C. Here
the pivots alone suffice because at each P endpoint we have v
and the candidate, and at each Q endpoint we have the horizontal
and the candidate.

For a single path test, a basis is a necessary witness in
every solution exactly when dropping that basis requirement
allows a selection from the two classes. This follows by the
same path equivalence. Similarly a candidate ray is a necessary
pivot exactly when deleting it and all bases through it allows
such a selection. In the latter statement singleton and
backward witnesses containing the candidate necessarily use
it. This is a reason to compare the paths with the deletion
types of [056b](../base-types/056b-deleted-basis-types.md).


## 2. Two quick filters for a closed subset

Six paths require at least four bases, since each label is
missing somewhere. They also require at least **six distinct
perpendicular pairs** supplying contacts between disjoint bases
of the subset. Each path supplies at least one, and their label
pairs are distinct.

The following geometric filter is useful even when there are
enough contacts. **No directed cycle can follow the four octants
in a fixed cyclic order, repeated any number of times.** To see
this, orient all representatives toward a coordinate pole.
The four octants become the four projected quadrants. Given
a cyclic order of the four labels, we may choose one of the
three poles and one sense of rotation to put the quadrants in
that order. Indeed the opposite pairs then differ in just the
pole coordinate up to simultaneous sign reversal. The three
poles give the three possible matchings of opposites.

The planar projections of two perpendicular rays have strictly
negative dot product. Going to the next quadrant therefore
strictly increases the azimuth **modulo 90°**, measured from
the beginning of each quadrant. This cannot continue around a
cycle. This uses the order restriction of
[051m](../connectivity/051m-cycles-of-quadrant-switches.md)
for all three poles simultaneously.

## 3. Exact calculation

Run `python3 -B path_closure.py` here. Inputs are as in
[060h](060h-six-alternating-paths.md) and 034d. Starting at the
empty closed set, append a new generator of increasing index
and close. If some new ray other than the generator has smaller
index, skip that branch. Indeed, for any target closed set,
always choosing its least still unknown ray gives a branch never
skipped, and this is its unique branch.

| System | Closed sets including X | Largest proper size | Proper sets with ≥ 4 bases and ≥ 6 contact pairs |
|---|---:|---:|---:|
| Conway–Kochen 31 | 1,669 | 9 | 0 |
| Peres 33 | 4,847 | 17 | 3 |
| Cubic 39 | 15,298 | 15 | 0 |
| Moving 36 | 10,513 | 33 | 3 |

For Peres each of the three survivors has 17 rays, 8 bases and
14 distinct pairs supplying contacts. Fix the labels on one
basis. Among 21,632 proper labellings on each survivor, just
56 allow all six paths. **Every one of these 56 has a directed
cycle forbidden by §2**. The test removes vertices with no
outgoing edge to the next label, repeatedly, for each of the
three cyclic orders up to reversal. A nonempty remainder
contains a directed cycle by following edges.


For the stronger Conway–Kochen statement, take contacts supplied
by **any** bases of X, even if the witnesses are outside C.
There are 40 distinct ray pairs supplying them. Only ten proper
closed sets contain six or more such pairs. In each of the ten
these are precisely the six edges of two triangles sharing one
ray. The shared ray has four incident edges but at most three
possible label pairs there. Thus they cannot supply six different
pairs of labels. This argument works for every proper labelling,
as does the main statement for the cubic 39.

## 4. A change of reference frame

Use the [moving example](../../experiments/rigidity/moving36-whole.txt)
at its integer position. For a quaternion (x,y,z,t) with scalar
last, use the three rows of its rotation matrix as reference
axes. Both frames below are generic, checked over the integers.

* For **(0,1,3,4)** the three proper subsets passing the contact
  count all admit six paths. Their sizes are 30, 33 and 33. At
  size 30 the omitted rays in zero-based input indices are
  **27, 29, 30, 31, 34, 35**. They form two disjoint bases
  (27,31,34) and (29,30,35) joined by the extra pair (29,34).
* For **(0,1,3,5)** none of the three admits six paths. The
  six supports always generate all 36.

The deletion setting has the same sensitivity. Over all 86
choices of v and proper labelling of G−v up to permutation,
the closure of the six sets of mandatory pivots from 060h has
size 30 in 60 cases, 33 in 16 and 36 in 10. The checker verifies
that all six paths can actually be chosen simultaneously inside
each such closure. Thus the sizes are the exact minima over
choices of paths. In general an intersection over solutions to
a path problem need not itself contain a path.

The remaining question for a minimum system is whether there
always exists a frame with no obstructing fort. A positive answer
would still leave the enumeration of the six supports and the
instructions adjoining their common perpendiculars.
