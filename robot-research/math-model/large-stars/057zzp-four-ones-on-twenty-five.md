# A private forced one or a mate of high degree on 25 rays

**Theorem under local hypotheses, computer-assisted.** Use
all geometric bases and perpendicularities on 25 distinct real
rays in dimension three. If the system is colourable and at
least four rays are forced to one, then

* some forced one is private, meaning it occurs in just one
  basis, or
* a mate of a forced one has perpendicularity degree at
  least five.

A mate is another member of an incident basis. This applies
in particular to the 25-ray group of the exceptional matching
partition of [072c](../rigid-pieces/072c-splitting-rigid-pieces.md).
On 24 rays the second alternative is necessary by
[057zzi](057zzi-one-wing-and-two-pairs.md) §6.

## 1. Counting the slots

Suppose neither alternative holds. Write F for **all** the
forced ones and Z for their mates. Put f = |F| ≥ 4. Every
basis through a member of F is called a star basis. There
are h of them in total, since none contains two members
of F. Write r(u) for the number through u.

We may thin the extra edges, meaning the perpendicularities
outside all bases, in any way preserving the forcing of F.
No new ones can be forced by removing constraints.

In every such list each vertex outside F still has degree
at least three and occurs in a basis. Otherwise delete it.
Any colouring after deletion would extend, by assigning zero
to an uncovered vertex or restoring a vertex of degree two
from its two mates. Thus all of F would still be forced.
In the full geometric system on the remaining 24 rays, there
are no further forced ones either, since every original
colouring restricts to that system. Mates are still of
degree at most four, contradicting 057zzi §6. A member of
F must itself occur in a basis or it could be set to zero.
Hence every member has r(u) ≥ 2 by assumption.

Each of the 2r(u) mates of u needs another neighbour outside
u and its mates. These neighbours are distinct because two
rays have only one common perpendicular. Thus 4r(u) ≤ 24.
Each member of Z occurs at most twice in the stars. A pair
in F shares at most one mate. Consequently

    2f ≤ h ≤ 6f,      |Z| ≥ max(h, 2h−binomial(f,2)).

It follows that f ≤ 8 and there are at most eleven residual
vertices outside F and Z.

## 2. Constructing the basis patterns

The [checker](four_ones_25.cpp) uses the relabelling and strict
projection tests of [051k](../connectivity/051k-degree-four.md).
The relabelling key identifies only isomorphic graphs. The
strict test rules out cycles of strict inequalities between
squared projections. Insert each new basis at pairwise
distance at least four, allowing infinite distance. Otherwise
an edge of an existing basis would repeat, two vertices
would have two completions or there would be a square.

Generate all sorted profiles r, then build the stars as in
[057zzn](057zzn-four-ones.md) §3, now without a special
restriction at threefold vertices. Build in decreasing
order of r. Mark F with loops in the relabelling key so
that the current degrees distinguish completed centres from
an unfinished centre and the centres still to come.

After a whole number of stars, use the switch test of 057zzn
§2. If the bases so far can be met by some selection of the
completed centres and the twice-used mates, omitting a
completed centre, reject the branch. Indeed, the twice-used
mates are already saturated at degree four. Keep all other
values of any colouring containing F, including as yet
unused centres at one and all other mates at zero. The
change is compatible with every later requirement.

Every remaining basis is either a triple of residual vertices
or a pair of residual vertices together with a once-used
mate. A basis with two members of Z would have its third
member forced to one, so would be a star basis. Each
once-used mate can complete at most one of the pairs.

Construct the residual triples first, and then the pair
edges by the same distance rule. For this generation the
relabelling key on the residual graph needs no marks. The
edges in no triangle are precisely the pairs. At each stage
use only the next available indices for new vertices.
Whenever all residual vertices are covered, test this
pattern and also continue growing it. Require at least ten
bases in total by
[057c](../type-costs/057c-one-and-two-terminal-table.md).
The independent selections meeting these triples and pairs
must have empty intersection. Every true colouring restricts
to one, since each completing mate has value zero, and no
residual vertex is forced to one.

Attach a different once-used mate to each pair, rejecting
squares. In this fixed pair order use the smallest assignment
of mates under automorphisms of the stars preserving F. It
suffices to skip a candidate if one of the automorphisms
tested fixes all previously assigned mates and sends the
candidate to a smaller label. The code checks the full
permutation and adjacency conditions on each automorphism
it uses.

## 3. Additional edges

As in 057zzn §4, call an independent selection hitting all
bases good if it contains F, and bad otherwise. Keep the good
selections separately. Their intersection must still be F
after any subset of the target edges.

Choose a minimal list of additional edges blocking the bad
selections. Every remaining edge of the list joins vertices
together in some surviving bad selection, by its private
witness. Make a list of the possible edges in each surviving
bad selection and a list at each vertex outside F with
degree below three. Two further tests give shorter lists.

* If x belongs to a loose basis, meaning its three members
  are private, and has just one extra edge, the target lies
  outside F and Z by
  [057zzo](057zzo-loose-cubic.md) §4. Indeed no star basis
  is loose, and a member of Z in a different basis would be
  shared. Thus if x has degree three with its extra edge to
  F or Z, another edge is needed. If it has degree two and
  no possible target outside F and Z, two are needed.
* If x has a private companion y in its only basis, then
  for each u in F, forcing u alone requires an extra edge
  at x even ignoring any edge to u. Otherwise delete x,y,
  give u zero by [057zzg](057zzg-always-assign-zero-on-23.md)
  on the 23 remaining rays, and restore y zero and x one
  exactly when the third slot is zero. Here both x and y
  are outside F. When such an edge is still needed, take a
  minimal subset of the remaining target edges blocking
  just the surviving bad selections omitting u. This subset
  contains a required edge at x, so one such edge occurs
  in a surviving bad selection omitting u.

Branch on a shortest necessary list, rejecting empty lists.
For later choices in the same list ban earlier candidates.
Allow edges at distance at least four only. All bases have
already been installed. Respect the upper bound on degrees
in Z, and for each vertex x use

    1 + Σ over neighbours y of x of (deg(y)−1) ≤ 25.

This counts distinct endpoints of nonbacktracking two-step
walks from x. Charge at least two for every neighbour,
including any needed to bring x up to degree three.
For transpositions of twins of the starting graph within
each role, use the same lexicographic test as 057zzn §4.
At completion apply the strict projection test, then the
squared-cosine interval tests of 051k at depths 1, 8 and 34.

## 4. Verification

Run from this directory with assertions enabled. A compiler
warning from a renamed old entry point is harmless. It is
never called.

    g++ -std=c++20 -O3 -march=native four_ones_25.cpp -o /tmp/four-25
    /tmp/four-25 4 4
    /tmp/four-25 5 8

The two arguments give an inclusive range of f. Omitting
them runs all values together.

Here are the counts for each value separately. The stars
column counts the placements after the switch and strict
tests. Shapes are completed basis patterns entering the solver.
The last three columns count terminal strict tests, interval
tests and unresolved cases.

| f | Stars | Shapes | Nodes | Terminal | Intervals | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1831 | 5285097 | 425412030 | 1777 | 159 | 0 |
| 5 | 21575 | 1049916 | 5102899 | 76 | 16 | 0 |
| 6 | 127615 | 193335 | 597250 | 6 | 0 | 0 |
| 7 | 55182 | 49568 | 61112 | 3 | 2 | 0 |
| 8 | 0 | 0 | 0 | 0 | 0 | 0 |

The full run took about 21 minutes on one core.
