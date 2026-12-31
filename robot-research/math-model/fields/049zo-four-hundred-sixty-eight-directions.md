# A finite set of rational directions around Yu–Oh

Use distinct real rays in dimension three, imposing all
geometric bases and perpendicularities. Write Y for the
thirteen Yu–Oh rays and C for the twelve signed permutations
of \((1,1,2)\) as rays. Let \(Z=Y\cup C\). A support of a
ray in this note is a perpendicular member of Z, whether
or not that particular member of Z is in the system.

Let W be the 468 positions constructed in
[049zn §3](049zn-ten-active-positions.md). Here is an
intrinsic description.

1. Begin with all positions outside Z having at least
   two supports, and all members of rational orthogonal
   triples outside Z with at least one support at each slot.
2. For every position x from step 1 and every support p
   of x, add the common perpendicular of p and x.

The two lists in step 1 have 72 positions and 88 triples.
There are 228 distinct positions in their union. Step 2
adds 240 more. These are exact finite sets obtained
from the equations in [049zd §3](049zd-fourteen-rays.md).
In particular no bound on integer height is needed.

**Theorem, computer-assisted.** Suppose
\[
             Y\subseteq X\subseteq Z\cup W,\qquad |X|\le31.
\]
If X is uncolourable it consists of all 31 Conway–Kochen
positions, up to a signed permutation of coordinates.
More strongly, unless X contains one of the six
nineteen-ray configurations of
[049z](049z-sharp-losses.md), **at least two** of the
twelve choices on Y selecting a body diagonal extend to X.

No lower bound on \(|X\cap C|\) is assumed. The generating
property of the closure in 049zn is also unnecessary.

## 1. Looking for a position outside W

This gives a restriction on the remaining classification
problem from 049zn. Work with an uncolourable family minimised
outside \(P=X\cap Z\), as there. Suppose all positions are
generated and the nineteen-ray case is absent. Some position
lies outside \(Z\cup W\).

Consequently one of the following must occur.

* A basis entirely outside P has some slot without a
  support **present in P**.
* A basis has one vertex p in P and both other slots outside
  \(Z\cup W\), each with **only p** as a support even in the
  full set Z. The two slots have no further basis in X.

In fact if the first possibility fails, all bases disjoint
from P are in the first step defining W, since generation
gives rational coordinates. Every member x outside \(Z\cup W\)
must lie in some basis by essentiality, hence has a support
p in P. It has no second support, by definition of W.
Its mate v at p also lies outside \(Z\cup W\). Otherwise
p,v,x could not form a basis, since \(v\in Z\) implies
\(x\in Z\), and W is closed under taking mates at supports.
That closure follows by uniqueness of the mate. A vertex
new in step 2 has just the support used in its construction.
Neither x nor v can then be in any further basis.

## 2. Component losses

Fix the exact set \(P=Y\cup C'\), \(C'\subseteq C\), and
write \(c=|C'|\). The twelve old choices of
[049s §2](049s-dominating-yu-oh.md), one for each axis
and body diagonal, give assignments on P by forcing C′.
Their restrictions to Y are distinct. For \(A\subseteq W\)
let \(L(A)\) be the set of old choices not extending to
\(P\cup A\).

Remove members of \(X\setminus P\) of degree less than three
or lying in no basis. This preserves the entire set of losses.
An uncovered ray is restored at zero and a covered ray of
degree two is restored by inspecting its two neighbours.
Repeat until neither deletion applies. For the connected
components \(A_1,\ldots,A_t\) of the remaining graph outside
P, the losses on X are exactly

\[
                            \bigcup_j L(A_j).
\]

Indeed, a common old choice extending to every component
gives a joint extension. There are no contacts between the
components. Each has at least two members, since a ray of W
cannot complete a perpendicular pair within Z.

For fixed P we may discard a pair of vertices of W from
simultaneous consideration whenever these two plus P would
include a nineteen-ray configuration. More explicitly, these
pairs are the signed images of \((1,-2,0),(2,1,0)\) for
which all four neighbours in C lie in C′. Their appearance
in an uncolourable X forces Conway–Kochen by
[049q](049q-nineteen-fixed-vertices.md), as explained in
[049zg §2](049zg-two-new-bases.md). The count of two
extending choices is asserted only when all such pairs
are absent.

## 3. Exact search on components

Use one representative for each of the 218 orbits of C′
under signed coordinate permutations. For each representative
the search uses the following steps.

**Possible vertices.** Take the perpendicularity graph on W.
Remove the edges between forbidden pairs in §2 and retain
the prohibition on choosing both ends. Test degree and
coverage in the remaining graph together with P. Repeatedly
delete any vertex of W failing either. Every component
needed for §2 survives.

**Connected sets.** Begin with one surviving vertex d.
Keep the partial connected set A, forbidden vertices and
all other available neighbours of A. Forbid both the
explicit branch exclusions and all partners prohibited
by §2. Use the bound \(|A|\le18-c\).

Whenever v in A needs further neighbours to reach degree
three, at least one further available neighbour of v has
to be taken. Check the number of such neighbours against
the deficit. If v is not yet on a basis, restrict these
candidates to those participating in some possible basis
through v. The basis can use one new position and a support
in P, or it can be a triangle outside P whose other positions
are already taken or still available. If just one place
remains, at most one new vertex may be needed for this basis.

Choose one such necessary list. Branch on the first member
included in any completion, excluding earlier members. When
there is no deficit, record A and continue branching on its
remaining available neighbours, since every strict connected
enlargement uses one. At the top level, after completing the
search for root d, exclude its orbit under signed permutations
preserving P. This covers all required sets up to that symmetry.
At each recorded set include every image of its loss set
under the same group.

**Loss of a connected set.** Maintain a twelve-bit mask of
old choices consistent with a given independent selection.
For each still unhit basis, branch over all its eligible
outside positions and any old choice hitting it at a member
of P. A newly selected outside slot requires removing every
old choice selecting one of its supports. Remove its outside
neighbours from future selections as well. If a previously
handled basis was hit by the old choice, its outside slots
are already excluded by that support check. The union of
the masks obtained on hitting all bases gives precisely the
extending old choices.

**Union bound.** For each nonempty loss mask L record the
smallest size of a component producing it. Keep a second
table giving, for each union mask U, the least total cost
using masks processed so far, starting with zero for the
empty union. For each L retain existing entries and also
offer \(U\cup L\) at the cost of U plus the recorded size
for L. A repeated mask does not change the union. Costs
above \(18-c\) may be omitted. This allows combinations of
components that might intersect or otherwise be incompatible.
Every actual union from §2 is included within its budget.

## 4. Verification

In this directory run `python3 -B yu_locus.py`.
The [driver](yu_locus.py) constructs Z, the 88 triples
and the representatives for C′, and compiles the
[checker](yu_locus.cpp) with assertions and signed-overflow
checks. The checker uses GNU C++20 bitset iteration.

| c | Orbits | Remaining vertices of W | Search nodes | Recorded sets | Upper bound on losses |
|---:|---:|:---:|---:|---:|---:|
| 0 | 1 | 60 | 11,228 | 732 | 0 |
| 1 | 1 | 152 | 279,140 | 17,372 | 3 |
| 2 | 5 | 186–202 | 5,130,464 | 332,343 | 4 |
| 3 | 13 | 207–228 | 25,952,047 | 1,799,498 | 6 |
| 4 | 27 | 226–252 | 64,737,145 | 4,666,074 | 7 |
| 5 | 38 | 244–263 | 83,650,411 | 6,241,290 | 9 |
| 6 | 48 | 258–274 | 64,980,440 | 5,099,700 | 9 |
| 7 | 38 | 277–285 | 30,577,753 | 2,455,204 | 10 |
| 8 | 27 | 292–296 | 9,178,578 | 781,346 | 9 |
| 9 | 13 | 303–306 | 1,653,126 | 141,808 | 8 |
| 10 | 5 | 315–316 | 192,214 | 17,219 | 7 |
| 11 | 1 | 326 | 11,146 | 1,093 | 5 |
| 12 | 1 | 336 | 521 | 45 | 3 |

The last column takes the maximum over the orbits. It
never exceeds ten, proving the result.
