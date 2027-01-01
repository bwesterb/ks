# A coplanar star needs a completely blocked basis

**Theorem, computer-assisted.** Let at most thirty distinct
real rays in dimension three form an uncolourable family,
using all geometric bases and pairs. Suppose e and three
of its neighbours d₁,d₂,d₃ each occur in at least three
bases, with the three d rays pairwise nonperpendicular.
If the geometric basis quartics have rank below ten, then
**there is a basis avoiding the d rays whose three slots
are perpendicular to the three respective d rays**. In
particular the product

    σ = (d₁·d₂)(d₂·d₃)(d₃·d₁)

is negative. This holds without a criticality assumption.

Indeed [101h](101h-high-rays-force-factors.md) requires all
bases to be level for the quartic

    P(X) = (e·X)(d₁·X)(d₂·X)(d₃·X).

In other words P sums to zero over the three unit rays
of each basis. We exclude systems of such bases for which
selecting the three d rays, called leaves below, gives no
completely blocked basis. We use both signs of σ. In the
positive case the absence of a completely blocked basis is
automatic by [101n](101n-a-unique-hexagon.md).

## 1. Counting

Keep only rays in bases. Restoring any removed rays at zero
would extend a colouring. Denote the order by N and the
number of bases by T. Let k be the number of bases through
the leaves. Each contains one leaf, so k ≥ 9. A remaining
basis is called residual. A ray is horizontal if perpendicular
to e. By
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
at least six bases have **no horizontal**. These six are
residual, so T ≥ 15.

Block all rays perpendicular to a leaf. The n other rays,
apart from the leaves themselves, are available. The only
ray blocked by more than one leaf is e. Write mᵢ = e × dᵢ,
using unit representatives. Let c count the mᵢ present,
equivalently the leaf bases containing e. Let g count blocked
rays other than e in no leaf basis. Then

    N = 4+2k−c+g+n,        n ≤ 8+c ≤ 11.                         (1)

The first four rays are e and the leaves. Every mate slot
of a leaf other than the c occurrences of e is distinct.

By the pencil argument of 101h a ray outside these first
four occurs in at most two level bases, counting even those
absent from the list. Every blocker besides e occurs in
a level basis through its leaf, so it can occupy just one
residual slot at most.

By 101n each residual basis now imposes a pair or a full
triangle on available rays. In particular every basis without
a horizontal needs at least two nonhorizontal available rays.
Their multiplicities are at most two, giving

    n ≥ 6 + 2a + b,

where a counts residual bases through e and b counts the
other available horizontal rays. Indeed the a bases through
e give a matching on 2a horizontals. In particular c+a ≥ 3.

## 2. Geometry of the available rays

The following properties will restrict the small graph search.

1. The pairs on nonhorizontal rays consist of isolated edges
   and possibly paths of length at least two or a whole
   cycle, all the latter components on the one hexagon in
   101n. In this note call just the vertices of those longer
   components marked. Each is already in two level bases on
   the complete hexagon, so cannot occur in a full triangle.
   Among marked vertices impose **all** the hexagon edges,
   even when the completing blocker is absent. These are
   their only contacts with one another.
2. A nonhorizontal available ray outside the marked set can
   touch at most one marked vertex. For consecutive vertices
   the common perpendicular is blocked. For opposite vertices
   it is horizontal by reflection. At distance two it is the
   intermediate hexagon vertex. If this intermediate vertex
   occurs, it must itself occur in one of its two level
   bases. That would join it by a required edge to a marked
   vertex, making it marked too.
3. A horizontal touching a marked vertex also touches its
   opposite if present. Two perpendicular horizontals cannot
   both touch marked vertices. Indeed any two of the three
   horizontal projection directions of the hexagon have
   consecutive representatives, with nonzero vertical
   components and perpendicular in space. Their horizontal
   projections therefore have nonzero dot product. Every
   nonhorizontal ray apart from e has at most one horizontal
   neighbour, by uniqueness of the common perpendicular with e.
4. A residual basis containing a horizontal Y but avoiding
   e has two slots at squared height 1/2. Indeed put
   w = e × Y. None of the three factors dᵢ·w vanishes,
   since Y is no leaf. On the other two slots, in the
   plane of e,w, the sum of P is proportional to

       sin θ cos θ (sin² θ − cos² θ).

   The first two factors cannot vanish. Thus those slots
   are the two rays e ± w up to scale. This applies also
   when Y is a blocked mᵢ. All these pairs together form
   an induced matching, since a perpendicular pair of rays
   at squared height 1/2 must have the same horizontal
   projection direction.
5. Two distinct blockers on a single leaf basis cannot
   have a contact between their respective available pairs.
   Their slots have nonzero components along the leaf and
   the dot product reduces to the product of those components.

## 3. Generating residual graphs

Use [star_frames.py](star_frames.py). For each 6 ≤ n ≤ 11
choose a,b as in §1. If σ is positive, choose any subset
of edges of a labelled six-cycle without isolated edges,
including the empty set. Use one choice up to rotation and
reversal. If σ is negative take just the empty set. This
fixes the marked vertices and their requirements. Add
p isolated pairs of nonhorizontal rays in all possible
counts and the a pairs of horizontals through e.

Add full triangles as in
[101i §4](101i-four-diagonals.md#4-a-graph-lemma-on-available-rays).
Their three vertices must be at pairwise distance at least
four before insertion. Impose multiplicity at most two,
no marked slots and at most one horizontal per triangle.
Impose §2 part 3 against multiple horizontal neighbours.
Check every stage with all vertices used and at least six
requirements avoiding horizontals. Give the available rays
unknown P values with sum zero on every requirement. Set
horizontal values to zero. Reject a forced zero on any
nonhorizontal ray by rational linear elimination.

Each of the following sets of available vertices needs
an internal edge.

* A transversal of the residual requirements, since otherwise
  the three leaves could be selected along with it.
* Any m−3 twice-used available rays, where m = T−k counts
  residual requirements. Adding these rays to the three
  leaves would give independent weight at least
  k−3+m−3 = T−6, violating
  [096c](../two-misses/096c-a-bound-on-shared-rays.md).

As in [101m §2](101m-four-independent-high-rays.md#2-generating-residual-graphs)
branch on a still unsatisfied set with fewest possible
edges. If none are available reject the branch. Again require
distance at least four, since the geometric triangles are
complete. Apply parts 1–3 of §2. Stop once all these sets
have an internal edge. Other contacts are left for §5.

At the triangle stages skip equal graph keys as in 101i,
using colours to mark each hexagon vertex individually
and to distinguish the two kinds of horizontals, the p
pairs and the remaining rays. The triangles can be read
from the graph, as can the p pairs since at this stage
their edges are outside triangles. During contact branching
skip identical labelled graphs for the same starting data.
At its end use the coloured keys again, now attaching a
new vertex of a further colour to each of the p pairs to
preserve them under relabelling.

## 4. Restoring the leaves

The search so far gives **n ≥ 9**, and all cases with n ≤ 10
have a = 0. Thus c = 3, using c+a ≥ 3 for n ≤ 10 and (1)
for n = 11. Also k ≤ 10. Assign all possible leaf sizes
starting at three, so either 3,3,3 or 4,3,3 in some order.
For every possible order N the budget g is now fixed by (1).

Restore the three bases e,dᵢ,mᵢ and the remaining free bases
at each leaf. Assign a different blocker to every required
nonhorizontal pair. On a marked edge its label is fixed by
the edge index modulo three by 101n, with indices starting
at zero in the code. This merely chooses names for the leaves.
Otherwise try any label. For labels left interchangeable
by the sizes and the marked edges, use order of first
appearance. Each assigned blocker has one of three forms,

* a new ray perpendicular to the given leaf, using exactly g
  such new rays in total,
* the fixed mᵢ, only for isolated pairs by §2 part 4, since
  reflection exchanges the endpoints of such a pair and
  gives opposite vertices on the hexagon,
* a mate in a free basis at the leaf, numbering these bases
  and their slots by first use.

Use §2 parts 4 and 5 for the restrictions on half-height
rays, horizontal neighbours and free mates.

## 5. Contacts

Apply the search of
[101m §5](101m-four-independent-high-rays.md#5-searching-for-the-other-edges)
without changing the solver. Its bounds apply here too,
since T ≥ 15 and the order is at most thirty. We have
T ≤ 24 from at most five occurrences at the four high
rays and at most two at all other rays.

Impose the graph edges fixed in §3, the perpendicularities
of new blockers to their labels, and all horizontal contacts
to e. Forbid contacts of leaves with available rays and
contacts of available horizontals with any blocker other
than e. The latter follows since the horizontal projection
of each such blocker is along mᵢ for some i. Also forbid
contacts of e with any nonhorizontal ray other than itself.

The sign equations of 101m use the following data, with
each specified dot product nonzero. Sign the leaves so all
three pair products have the sign of σ. Orient mᵢ as e × dᵢ,
so the same signs hold among the mᵢ. Use three unknown bits
for the signs of mᵢ·dⱼ at i < j, reversing sign at j < i.
Orient all other blockers besides e as mᵢ + s e up to positive
scaling. Their signs against every mⱼ and against dⱼ at
j ≠ i agree with those of mᵢ. Orient every nonhorizontal
available ray positive against e. For a marked vertex all
three dot products against the leaves have the same sign,
alternating around the hexagon by 101n §3. Orient e so the
even vertices get positive signs.

## 6. Replay

Use Bash, Python 3.10 or later, a C++20 compiler and assertions
enabled, from this directory.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/star.XXXXXXXX")
python3 -B build_box.py "$w"
for n in 6 7 8 9 10 11
do
    python3 -B star_frames.py "$n" | "$w/box_edges"
    python3 -B star_frames.py --negative "$n" | "$w/box_edges"
done
~~~

The profiles count residual graphs at the end of §3. The next
three columns give records sent to the contact solver by order.
Rows count branching nodes of the contact search.

| σ | n | Profiles | N = 28 | 29 | 30 | Nodes | Rows | Unresolved |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Either | 6–8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| + | 9 | 10 | 577 | 2,685 | 6,772 | 85,936 | 64,192 | 0 |
| + | 10 | 278 | 0 | 41,130 | 193,939 | 3,389,235 | 2,414,863 | 0 |
| + | 11 | 4,512 | 0 | 0 | 1,083,709 | 8,659,902 | 6,226,305 | 0 |
| − | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| − | 10 | 17 | 0 | 3,824 | 16,946 | 246,095 | 171,390 | 0 |
| − | 11 | 348 | 0 | 0 | 65,151 | 545,625 | 380,473 | 0 |
