# Two disjoint label classes each recover the system

Consider a ray-critical KS system X of at most 30 distinct real
rays in dimension three. Impose every perpendicular pair and all
T geometric bases. In the perpendicularity graph close a set by
adjoining any vertex with two neighbours already present. The two
neighbours determine its direction by a cross product.

**Theorem, partly computer-assisted.** Suppose T ≤ 14. Let S be
**any independent set meeting all bases except one**, F. Then

* S generates every ray of X, or
* F consists of three private rays of degree three. Its three
  external neighbours are distinct and forced to one in X−F.
  In this case S generates exactly X−F.

The proof extends [064e](../island-skeleton/064e-only-two-exceptions.md)
to arbitrary signs among the chosen rays. The seven unrecovered
rays left open there are also excluded. Generation fails exactly
when all three missed axes are private of degree three. Existence
of a real example of this type remains open.

**Consequence for holes.** Suppose in addition that all rays occur
in at most two bases. Given **any** proper three-labelling off two
holes, there are **two disjoint label classes, each generating X**.
Each of these classes misses one basis. If the missed basis has
even one axis with a unique blocker, the field of squared cosines
within the class gives the entire field by
[064i](../island-skeleton/064i-one-square-root.md).
The two classes need not have the same size.

At 29 rays such a labelling exists by
[062e](../frame-cover/062e-prescribing-a-hole.md) and
[104c](../projective-incidences/104c-seventy-two-by-pentagons.md).
At 30 rays up to 72 pairs use [107e](107e-seventy-two-pairs.md).
The two recoveries require the graph, or instructions for taking
the cross products. They do not themselves repair the holes.

## 1. Why there are two classes

Every ray occurs in some basis by criticality. Private means
occurring in just one, shared means occurring at least twice.
Every label must be absent somewhere since a class hitting all
bases would give a KS colouring. The number of absences, with
multiplicity, is the sum of the two hole multiplicities.

* With two shared holes this gives four absences, hence two
  classes failing just once. Both failures are at bases with
  a shared member.
* With one private hole there are three absences. At least two
  different labels fail at bases through the shared hole. This
  remains true when the two holes meet.
* Two private holes would give just two absences, impossible.

Thus the theorem gives the conclusion for each labelling. In
particular, **at 29 rays and thirteen bases** at least one of
these generating classes has size at most ten. The third class
meets at least eleven bases, so contains at least six rays. The
first two together use at most 21 others. At this order and basis
count criticality already follows from coverage by
[087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).

There is also an argument **without a bound on T** when both
holes are shared and have no common basis. It is in §2 below.

## 2. A repair on the part left over

Write R for the closure of S and O for the rest. Suppose O is
nonempty and write m = |O|. The structural reduction is from
[064](../island-skeleton/064-one-failure-generators.md). It
works regardless of the signs or the number of bases.

Every unselected ray has a neighbour in S, called a blocker.
Otherwise it is in F and adding it repairs F. Knowledge of one
vertex propagates through its component of X−S, using a blocker
at each step. By 064, adjoining any axis of F to S generates X.
Hence O is a single connected component containing F. Each ray
there has a **unique** neighbour in R, its blocker in S. Each
vertex has degree at least three in X by criticality, hence at
least two in O.

The only triangle of O is F. Every other basis meeting O uses
a matched edge in O with its blocker as normal. These edges are
disjoint since a ray and its blocker determine the other ray.
They cover all vertices of O outside F, and possibly some axes
of F. Write q for their number and e for the number of matched
axes. There are k bases entirely in R, with

    2q = m−3+e,             T = k+q+1.

The three blockers of the axes are distinct. Each is in a basis
of R whose other two members also have blockers besides it, by
064 §2. To see the repair behind this, select the axis and drop
its blocker. In every missed basis at the blocker choose a free
mate. Different such pairs in one plane cannot conflict, and
none of the pairs through the chosen axis needs repair. Hence
some pair has both mates blocked. Both mates are recovered from
S alone, giving the asserted basis. In particular k ≥ 3.

**If an independent selection in O meets F and every matched
edge, its selected axis forces its blocker to one in R.** Indeed
take any colouring of R omitting that blocker. Use the selection
on O, dropping vertices with a selected blocker. This still
meets F and every active pair and avoids all conflicts across
the cut. Thus when m ≥ 6 such a selection is impossible, by
[093](../forced-one/093-two-wings-at-twenty-four.md) since
|R| ≤ 24. At m = 4 or 5 the minimum degree in O is impossible.
Every non-axis has at most one neighbour in F. With two such
vertices both would need a neighbour in F and an edge between
them, giving either a second triangle or a four-cycle. At m = 3
all three axes are available separately, giving the stated
exception. Conversely three private cubic axes have just one
external neighbour apiece, so no first axis can enter the closure.

Here is the advertised **argument at arbitrary T**. If m ≥ 6,
deleting any axis x from O must leave it nonbipartite. Otherwise
take a whole part of a bipartition of O−x, choosing the one with
the matched partner of x if any. This selection hits every pair
and exactly one of the two remaining axes, impossible. Now take
a label class failing once when both holes are shared and have no
common basis. Its missed basis F contains just one hole x. The
other hole cannot be in O because the rays of O outside F are
private. Thus the remaining two labels bipartition O−x, a
contradiction. The case O = F was already excluded by the shared
axis. This proves generation in this case without §§3–6.

## 3. Testing the outside through fourteen rays

For the rest use T ≤ 14. We have T ≥ 12 by
[056x](../base-types/056x-twelve-through-thirty.md).
At m ≥ 10 **any one ray can be selected in R ∪ F**. This set
has at most 23 rays and k+1 = T−q ≤ 10 geometric bases since
q ≥ 4. The only possible obstruction by
[091m](../cubic-zero/091m-forced-zero-through-twenty-three.md)
is [091](../cubic-zero/091-ten-bases-forcing-zero.md).
But F is a basis of private degree-three rays in R ∪ F. The
only all-private bases in 091 are 4,5,20 and 6,7,21 and each
contains a ray of degree four.

Use [064d §§1–3](../island-skeleton/064d-thirteen-and-fourteen.md).
In brief, take a label for each matched edge and each unmatched
axis. These labels denote blockers. They have no connection with
the three labels of §1. A bit at one forbids the corresponding
vertices of O. A bit at zero activates the pair if present.
Require F and all active pairs to be met by independent choices.
Record the **failures** for words in which the three axis bits
are not all one.

Every colouring of R missing an axis blocker must give a
recorded word, or else the repair works. Moreover each bit
must occur at one in a recorded word by the individual choices
on R ∪ F. We can test this first with all labels treated as
different. For a specified free bit, meaning one outside the
three axis bits, all other free bits can be taken zero in this
test. Indeed turning a free bit on just lets us drop the choices
from its pairs.

Generate connected graphs of minimum degree two and with no
four-cycle, using nauty geng. Impose one triangle F. Enumerate
matchings covering every non-axis, avoiding edges of F. The first
filter is failure at all zero by §2. There are **no** such
failures through m = 9, so the bit test is needed only at m ≥ 10.

| m | Graphs | Unique triangle | Matchings | All zero fails | Each bit can occur | Partitions after signs |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| 5 | 2 | 0 | 0 | 0 | 0 | 0 |
| 6 | 3 | 1 | 2 | 0 | 0 | 0 |
| 7 | 10 | 3 | 6 | 0 | 0 | 0 |
| 8 | 28 | 8 | 18 | 0 | 0 | 0 |
| 9 | 112 | 29 | 67 | 0 | 0 | 0 |
| 10 | 533 | 127 | 346 | 12 | 0 | 0 |
| 11 | 3,126 | 641 | 1,928 | 196 | 2 | 0 |
| 12 | 22,707 | 3,849 | 13,749 | 1,795 | 5 | 5 |
| 13 | 199,507 | 27,332 | 113,055 | 27,267 | 464 | 664 |
| 14 | 2,090,509 | 226,668 | 1,124,024 | 306,227 | 7,350 | 12,470 |

For the last column partition the labels according to equality
of blockers. Different slots at the same blocker must be at
distance at least three, since each has at most one mate in that
plane and two distinct vertices of the plane have their common
neighbour outside O. Keep the three axis blockers separate.
Retest the individual bits on the compressed records. Add the
actual blockers and use the determinant sign equations of
[057zzaj](../path-signs/057zzaj-signs-and-rank.md). No positivity
is required here or in the remaining checks.

## 4. Twelve outside rays

The five partitions all have e = 3 and q = 6. The number h of
different blockers is five or six. Thus 5 ≤ k ≤ 7. Build R on
at most eighteen rays, starting from S. Its size s satisfies

    6 ≤ s ≤ h+k−3.

The lower bound is [064zzh](../island-skeleton/064zzh-six-for-one-miss.md).
The three axis blockers all occur in bases of R, and each
member of S beyond the h blockers must also occur there, giving
the upper bound. Every R-ray outside S is covered by these bases.

The [search](twelve_left.cpp) distributes the k pairs among the
s centres of S, one pair for each basis. Order the last s−h
centres by decreasing number of pairs. Take each pair in turn,
reusing old endpoints or appending new ones. Within a centre
the pairs are disjoint, and can be taken in increasing order of
the smaller endpoint, using an old endpoint first if available
in the desired pair. When both endpoints are new, either can be
the first one reused. Use the lower name first. Indeed if the
higher were used first, swap the names. As the names are
consecutive, this preserves the order among pairs at that centre.
Reusing both in one pair is forbidden by the original pair.
Discard four-cycles.

Use these bounds on multiplicities in X.

* Every multiplicity is at most four by
  [056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
* A basis has multiplicity sum at most seven by
  [057zj](../large-stars/057zj-eight-off-frame.md) for T ≤ 13
  and [092e](../eight-off/092e-nine-at-fourteen.md) for T = 14.
* A pair outside all bases has sum at most five by
  [092f](../eight-off/092f-extra-pairs-through-thirty.md).

Try all choices among S and one endpoint per remaining pair in R.
Keep the independent choices whose words permit repair on O.
Each such choice must be blocked by a further edge. Branch on
one of its available edges, omitting earlier alternatives in later
siblings. Allow no additional edge inside S or creating a triangle
or four-cycle. Only the R distances need be tested for this
exclusion. Require possible degree at least three for each ray
of R outside S and the possibility of the blocked pairs of §2
at the three axis blockers. Test signs on the combined graph
after 5, 8 and 11 inserted edges and at every terminal where
all repairs have been blocked.

| k | Pair allocations | Basis forms | Nodes | Terminals | Passing final signs |
|---:|---:|---:|---:|---:|---:|
| 5 | 101 | 16,310 | 107,039 | 0 | 0 |
| 6 | 321 | 273,733 | 3,203,229 | 0 | 0 |
| 7 | 821 | 4,055,575 | 33,616,042 | 36 | 0 |

## 5. Thirteen and fourteen outside rays

For these two sizes reuse [064d §§4–5](../island-skeleton/064d-thirteen-and-fourteen.md)
with the new outside records and without the positivity constraints.
Generate the union J of the bases in R through 30−m vertices.
Every remaining vertex of R is a free label in S. Enumerate S
on J, its three axis blockers and the neighbourhoods of the new
vertices. As there, a colouring of R losing an axis blocker must
lose at least three labels. Otherwise the repair uses at most two
stars and succeeds by 064d §2.

Use the same comparisons of the projected words. For each match
test the signs on R ∪ F, then try all consistent assignments of
actual blockers in O to the terminals of R. Check directly that
the joined graph is uncolourable. All joins failed the full
sign equations.

| m | Graphs J | After degree and loss tests | After word comparison | After R ∪ F signs | Joins | Pass full signs |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | 5,783,223 | 222,338,489 | 5,875 | 88 | 352 | 0 |
| 14 | 551,519 | 11,188,044 | 2,147 | 62 | 319 | 0 |

## 6. Fifteen or more outside rays

Here |R| ≤ 15. Use [064e §§1–3](../island-skeleton/064e-only-two-exceptions.md)
with three changes to the generation bounds.

* Use |S| ≥ 6 by 064zzh.
* With n vertices of J and p new labels in R, require
  3p ≤ 27−n. Each such label needs at least two non-axis
  vertices of O in a pair of its own.
* Allow multiplicity at most four throughout by 056ay.

Use no sign assumptions on S. After the degree and loss tests
on the 63,061 possible graphs J, there were 739,805 choices of
R with the selection and axis blockers. As in 064e every
colouring of R missing an axis blocker has to be obstructed by
adding enough contacts between the matched pairs and F in O.
The allocations count possible distributions of these pairs
among the chosen normals. Besides losing three different labels,
if two or more axis blockers are lost, at least four pairs must
be active by 064e §2. The tests column counts allocations left
after these two requirements.

| m | Allocations | Tests | Nodes | Terminals | Pass full signs |
|---:|---:|---:|---:|---:|---:|
| 15 | 60,833,278 | 1,494,785 | 17,962,083 | 0 | 0 |
| 16 | 5,579,616 | 359,006 | 4,843,984 | 0 | 0 |
| 17 | 707,831 | 92,067 | 1,616,609 | 8 | 0 |
| 18 | 74,583 | 17,150 | 307,707 | 2 | 0 |
| 19 | 1,092 | 648 | 22,599 | 78 | 0 |
| 20–22 | 0 | 0 | 0 | 0 | 0 |

Larger m is impossible since R contains the six or more members
of S and at least two more rays in the bases of the axis blockers.

## 7. Controls and replay

Use the [107g](107g-which-holes-keep-a-class.md) controls with
at most fourteen bases, plus Conway–Kochen. Count all independent
selections missing one basis. The order-29 and order-30 samples are
abstract flat uncolourable graphs, allowing fewer than twelve bases. Separately count all proper
two-hole labellings up to permutations, counting every occurrence
of a class missing just one basis. In both tests every failure
of generation left exactly three rays. The application to real
systems does not follow from these samples.

| Order | Rows | Selections | Failures | Labellings | Class occurrences | Class failures | Labellings with two such generating classes |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 29 | 202 | 143,296 | 369 | 104,029 | 269,221 | 816 | 104,029 |
| 30 | 1,507 | 848,953 | 887 | 651,249 | 1,602,065 | 1,764 | 651,249 |
| 31 | 1 | 66 | 0 | 1,308 | 1,820 | 0 | 600 |

For the checks with [one_failure.py](one_failure.py) use
Python 3.10 or later with assertions enabled, a C++20 compiler
and nauty geng. The driver prepares the sources of 064d and
064e, changing the sign inputs and bounds as above. The
[controls](classes.cpp) use the proper labelling search of 107.

    nice -n18 python3 -B one_failure.py --geng /path/to/geng

Use `--part controls`, `--part small` for §§3–4,
`--part middle` for §5, or `--part large` for §6. The
last two accept `--cores FILE` with the output of the
[covered graph generator](../connectivity/low_degree_mates.cpp)
on `--list 17`. The twelve-ray node counts can depend on the
order of vertices returned by geng.
