# Seven edges across every balanced cut through order 31

**Theorem, partly computer-assisted.** Split a real KS family
of at most 31 distinct rays into two parts A and B of at most
sixteen each. Count **all** crossing perpendicular pairs, even
those belonging to bases. There are at least **seven**.
More precisely let k count geometric bases crossing the cut,
its other crossing pairs being called extras.

| k | Extras required | Crossing pairs required |
|---:|---:|---:|
| 0 | 10 | 10 |
| 1 | 6 | 8 |
| 2 | 3 | 7 |
| 3 | 1 | 7 |
| ≥ 4 | 0 | 2k |

This concerns a balanced cut of the full graph, with **no**
restriction on the total number of bases. It applies for
example to every 14–15 split at order 29 and every 14–16 or
15–15 split at order 30. A further result is the four-mark
theorem in §1.

Every crossing basis contributes two edges, and these are
distinct for different bases. We can assume ray-criticality.
Take a ray-critical subfamily if necessary. Neither side alone
can be uncolourable by [073](../three-colours/073-seventeen-to-need-four.md),
discarding uncovered vertices first. The number of crossing
bases can only decrease and the first four lower bounds in the
last column are nonincreasing. The last row holds directly.
Now all rays are covered and of degree at least three. The first
row is [084c](084c-nine-crossings.md).

## 1. Three colourings on four marks

**Four-mark theorem.** On at most eighteen rays covered by
bases, take any four marked rays. There are three KS colourings
such that each mark is selected in exactly one of them, except
precisely when the marks are the four body diagonals in a
Yu–Oh system present in the family. Even there any three of
the four can each be selected once, with the fourth never
selected. In particular we may always require two marks exactly
once and two others at most once.

A proper three-colouring suffices by selecting its three label
classes. By 073 and [073c](../three-colours/073c-eighteen-covered-rays.md)
there are just six graphs at seventeen and 35 at eighteen left
to check. Run [four_marks.py](four_marks.py) here with Python 3.
For each graph enumerate all KS selections. For each unordered
triple of selections, repetitions allowed, record the set of
vertices selected exactly once. Discard masks contained in
others and test all four-element subsets for containment.

At seventeen each graph has one exceptional quartet, and at
eighteen 31 graphs have one apiece. All six pairs in each such
quartet carry Clifton gadgets, so [016](../yu-oh/016-virtual-cliques.md)
identifies the four body diagonals. Conversely every colouring
takes at most one of them. The program checks the assertion
about three marks on those quartets as well.

As a bonus, in the **absence of Yu–Oh**, every five marks can
be selected exactly once across three colourings. For the four
exceptional graphs without Yu–Oh, use the numbering of 073c.
The same containment test gives

| Row | First number of marks for which this can fail | Failing subsets of that size |
|---:|---:|---:|
| 6 | 7 | 45 |
| 59 | 7 | 56 |
| 71 | 6 | 5 |
| 73 | 7 | 12 |

## 2. Passing a crossing basis to one side

For a crossing basis (p,y,z) with p alone on A and y,z on B,
copy p onto B. Do this for every crossing basis, using a single
copy when the same ray occurs more than once. Call p a terminal.
Use the full geometric constraints within each enlarged side.
Agreement on the terminals and avoiding all crossing extras
suffice to glue two colourings. With k crossings of bases the
enlarged sides have size at most \(16+k\).

An enlarged side may have uncovered rays. Only original
terminals can be uncovered. To apply a result on covered sets,
temporarily remove isolated rays and cover an uncovered terminal
by adding the common normal to it and a neighbour. All added
constraints may be imposed for producing colourings, and any
isolated rays may be assigned freely afterwards. Thus copies and
new rays together cost at most k new positions on either side,
since the two uses on a given side correspond to different
crossing bases.

We use the following standard prescriptions in these notes.

* Through nineteen rays every two rays can receive zero by
  [051c](../connectivity/051c-sharp-two-zeros.md), and every ray
  can receive one by [051e](../connectivity/051e-integer-forced-zero.md).
* Equality of two bits in every colouring is impossible through
  sixteen. At seventeen it is impossible if either mark has
  degree two. Indeed both terminals in each of the two cases
  of [054e](../small-cuts/054e-equality-on-seventeen.md) have
  higher degree, by its §3 and [057b](../type-costs/057b-six-base-equality.md).

## 3. One crossing basis

Put p on A as above and suppose there are at most five extras.
We first show that p is covered within A.

If A has size at most fifteen, it has a proper three-colouring
after the possible one addition of §2. Each of the two label
classes omitting p needs at least two extras, since on the
other side we could prescribe p and one endpoint zero. The
class selecting p needs at least one, since p can be selected
on B with its copy. Thus the split has to be 2,2,1. If p were
uncovered, switch it to zero in this last class. The zero
prescription on the other side now suffices.

If A has size sixteen, B with its copy has size at most sixteen
and is covered, so use its proper three-colouring. If p were
uncovered on A, each of the two classes omitting p would need
at least **three** extras. On A minus p we could avoid any two
endpoints, restoring p at zero. This also costs too much.

Now fix a proper three-colouring on A. The 2,2,1 split applies.
Write c for the B endpoint of the unique extra at the class
selecting p. Every colouring on B with the copy selecting p
must select c, since otherwise it combines with that class.
In particular the extra cannot be incident to p. Thus in
\(B\cup\{p\}\) the copy has just the two neighbours y,z.

In B the triple y,z,c hits every selection. Here c differs
from y,z since p and c can be selected together. Moreover y
and z are both covered in B itself. If y were uncovered,
prescribe z,c zero and then give y zero. This would allow
p one and c zero. The same works for z. So B itself admits a
proper three-colouring by 073. Extend it to p by the missing
label on y,z. The 2,2,1 split now applies in both directions.

In the two A classes omitting p let U,V be the two pairs of
B endpoints. Each pair hits every colouring of B selecting
y or z, and has two distinct members by the two-zero result.
Neither contains c, since the B class selecting p contains c
and meets only one extra. No member of y,z occurs in both
pairs. Otherwise the B class selecting that member has both
its extras there. Their A endpoints together with p lie in a
common plane. They can all be set to zero on A by
[053](../plane-types/053-coplanar-clauses.md), a contradiction.

All degree-two vertices of B outside y,z must occur among
c,U,V. Finally there must be a colouring of B selecting c and
meeting y,z, since otherwise p and c always agree, impossible
by §2 for a degree-two copy. The first test of §6 excludes
all these possibilities.

## 4. Two crossing bases

Suppose there are at most two extras. Each enlarged side
admits three colourings selecting each terminal once and
each of its at most two extra endpoints at most once, by
§§1–2. Repetitions among marks cost no more. Each extra rules
out at most one of the nine pairs of colourings.

With one terminal there are five agreeing pairs. With two
terminals p,q there are five when on both sides the terminals
are selected together, three when on neither side. Thus the
only possibility is that one side shows 11,00,00 and the
other 10,01,00. The two agreeing pairs must be blocked by
different extras. In particular neither extra touches a
terminal. The two singleton colourings on the second side
avoid both extra endpoints, since its 00 colouring uses both.
Consequently the first side **cannot** admit either singleton
in any colouring. It forces equality.

The terminals cannot be perpendicular since 11 is attained.
Each copy on the equality side has degree two there. Indeed
it belongs to just one crossing basis as a copy, and neither
extra reaches it. With zero or one copy the equality is
impossible by §2. With two copies write their bases as
(p,y,z) and (q,u,v). Removing p,q leaves at most sixteen
rays. Every colouring extends uniquely, and equality says
\[
                        y+z=u+v                            \tag{1}
\]
in bit values. A shared endpoint would imply equality on the
other two distinct endpoints, impossible. Each of the four
endpoints is covered in the smaller set. Otherwise select it
and then switch it off alone, violating (1). Discard any
other uncovered rays since they can be given zero. The two
edges now lie outside triangles by uniqueness of the common
normal. This is excluded by the second test of §6.

## 5. Three crossing bases

Suppose there are no extras. With at most two terminals give
them all zero on both enlarged sides. With three terminals
and both enlarged sizes at most eighteen we are done by
[054d](../small-cuts/054d-balanced-three-ray-cuts.md).

Otherwise all three copies are on one side of size nineteen.
Call it B with the copies, and the smaller side A. Then
\(|A|\le15\). Write p,q,r for the terminals. The two types
on them must be disjoint. One side forbids 000 and so allows
every singleton, by prescribing any two zeros. The other
side therefore forbids every singleton.

If p and q are perpendicular, let t be their common normal.
If t is r, every colouring on both sides is a singleton,
impossible. Otherwise A admits a singleton by adjoining t
if necessary and setting t,r to zero. Thus B admits none.
By selecting p, then separately q on B, it must allow 101
and 011. On A this leaves only the three singletons since A
forbids 000. Therefore after adjoining t to A the bits t and
r agree, impossible on at most sixteen rays.

Suppose then that p,q,r are pairwise nonorthogonal. If A
forbids singletons, all terminals are covered there. Two
uncovered marks could be given zero after selecting the third.
One uncovered mark could be given zero freely and would force
equality of the other two. If A forbids 000, again all are
covered by the two-zero prescription. All other rays are
covered and of degree at least three in A.

The third test of §6 gives a singleton on A, and since A must
then forbid 000 it gives all three doubles there as well.
Hence B forces all three marks equal. Each copy has degree
two there. Delete r, which can always be restored from its
mates. This gives exactly the excluded two-copy equality of
§4 on the other two marks.

## 6. The three small graph checks

Run these commands here, using assertions and a C++20 compiler.

    python3 -B four_marks.py
    c++ -std=c++20 -O3 ../connectivity/low_degree_mates.cpp -o /tmp/cogen
    c++ -std=c++20 -O3 crossing_marks.cpp -o /tmp/marks
    c++ -std=c++20 -O3 ../small-cuts/three_separation.cpp -o /tmp/verify
    /tmp/cogen --list 16 | /tmp/marks > /tmp/marks.in
    /tmp/verify --glued < /tmp/marks.in | sort | uniq -c

The [checker](crossing_marks.cpp) visits every square-free
triangle-covered graph through sixteen, as in 084c. For each
it lists all selections by branching on an unmet triangle.
Empty lists would be impossible by 073.

1. For each edge yz outside triangles, intersect all selections
   avoiding y,z to obtain possible c. Find all pairs meeting
   every selection that meets yz. Try two of these as U,V,
   allowing repetition and applying the conditions of §3
   including the exclusion of equality. Add p at yz.
2. Try every pair of disjoint edges outside triangles for (1).
   Add a degree-two common normal at each.
3. Through order fifteen try all independent marked triples
   containing all vertices of degree below three. Keep those
   with no singleton or with 000 absent and at least one
   double missing.

After checking for squares use squared-cosine intervals at
depth five. The final column is passed to the path sign test
of [057zzaj](../path-signs/057zzaj-signs-and-rank.md) in the
[054d checker](../small-cuts/three_separation.cpp).

| Check | Original size | Tests | Passed to signs |
|---:|---:|---:|---:|
| 1 | 15 | 3 | 3 |
| 1 | 16 | 927 | 323 |
| 2 | 14 | 1 | 0 |
| 2 | 15 | 3 | 3 |
| 2 | 16 | 20 | 5 |
| 3 | 12 | 2 | 0 |
| 3 | 13 | 1 | 0 |
| 3 | 14 | 25 | 2 |
| 3 | 15 | 181 | 48 |

Other counts are zero. The last command reports **384 P**,
meaning every remaining row fails the path sign equations.
