# Two ways round a zero ring after deleting a ray

Let X be a ray-critical real KS system, with all geometric bases and
perpendicularities imposed. A colouring here selects exactly one ray
per base and no two perpendicular rays. Write G for its ray graph
and r(v) for the number of bases containing a ray v.

**Result.** Colour X minus v in *any* way. If r(v) ≤ 2, the unselected
rays contain an odd hole C, an induced cycle of length at least five.
At a private ray in the eleven-base problem on 29 or 30 rays there
are at least two such holes. There is also a precise alternative
when the unselected rays are bipartite, possible only at r(v) ≥ 3.

For a minimum system or a ray-critical one through order 31, choose
**any** such C. There are two simple rings of frames through v,
using opposite arcs of C, with the following simultaneous property.

* Match slots away from v to respect the chosen colouring. The two
  open paths between the same incident frames of v induce different
  transports. One closing matching at v cycles the axes on the first
  ring and the other does so on the second.
* Let θ be the shorter closing angle, between 0 and 45°. One open
  route costs more than 180°−θ. The other costs more than 90°+θ.
  In particular the sum exceeds **270°**, with parts used twice
  counted twice. The routes together with the two different
  closing turns therefore cost over 360°.

The non-closing maps have to respect the colouring, so some turns
can exceed 45°. Every turn used is below 90°. The two rings
individually have distinct frames and distinct pivots. There is
no claim of disjointness between the rings.

## 1. Why there is an odd hole on zero rays

Let S be the selected rays, Z = X minus S and v. There is no
triangle inside Z since every remaining geometric base is hit.
At least one base through v has neither mate selected, or else
we can put v at zero. Some neighbour of v belongs to S, or else
we can put v at one.

Suppose Z is bipartite. Colour the graph G−v properly with three
colours using one colour on S and two on Z. Each base through v
leaves two mates with different colours, missing a third. If any
colour is never missing, taking its class alone and putting v at
zero solves X. Thus all three colours are missing somewhere,
requiring r(v) ≥ 3. Otherwise Z has an odd cycle and a shortest
one is an odd hole.

Here is a useful strengthening for arbitrary choices of zeros.
Let D be **any** set meeting each base exactly once, even with
perpendicular pairs inside D. Then G−D contains an odd hole, as
does G−(D ∪ {x}) for any additional private ray x. In fact deletion
of D leaves two mates in each base. Deleting x costs at most one
of those pairs a member. A bipartition would give a colouring by
taking the side containing the one remaining member of that pair.

More precisely, if deleting just x from G−D makes it bipartite,
then x must have two distinct base mates in G−D in the **same**
remaining component and on opposite sides. Otherwise choose the
sides of the components independently to select all required mates.
Thus if G−D has just one odd hole, all its vertices are shared.
Indeed deleting any vertex of the hole then leaves no odd hole,
and therefore no odd cycle since the graph is triangle-free.

For r(v)=1 use D=S ∪ {v}. With eleven bases covering at least
29 rays, at most four rays are shared since there are 33 incidences.
No odd hole consists entirely of shared rays. This proves the
two-hole assertion. The same proof works whenever the shared rays
induce no odd hole and the mates of **every** base through v are
unselected. The two holes may overlap.

## 2. Split the frame attachments of v

Use the bipartite incidence graph of original rays and completed
frames from [060 §4](060-frame-rings.md). Each extra pair has a
separate third slot. This graph stays connected after deleting any
one vertex, by the hypotheses in the result and 060.

Give each frame a selected slot. Use its member of S if there is
one. Otherwise on a base through v use v, and on an extra frame
use its third slot. In an extra frame with v and no member of S
one can equally use v. On all other incidences of original rays
the selections agree. Split v into v⁺ and v⁻ according as its frame
selects v or some other slot. Each gets at least one incident edge
by §1.

Use coherent incidence maps as in 060 at every original ray except
v, respecting the selections. Specifically give the ray vertex
three slots, of which slot zero represents the ray. Match the ray
itself to zero and the selection to a common chosen slot, zero if
that ray is selected and one otherwise. At a selected ray we may
choose the matching of the remaining two slots independently per
incidence. Keep the same choices throughout the argument.

An odd hole C on Z lifts to a simple incidence cycle by inserting
the frame of each edge. No frame repeats, since in an induced
cycle of length at least five no two edges belong to one triangle.
At each pivot the two incident frames select their respective
third slots relative to the ring edges. Thus the incoming
neighbour goes to the outgoing neighbour. In the numbering
of [060c](060c-cycling-pentagons.md) this is map A at every
pivot. The return is a transposition since the length in pivots
is odd. Its total turn is at least

    m acos(2 cos(π/m)−1),       m = |C|,

by [060d](060d-odd-rings.md).

## 3. Two disjoint paths and two closing turns

There are vertex-disjoint paths from v⁺ and v⁻ to two distinct
vertices of the lifted C. In fact no one vertex can meet every
path from the two copies to C. Deleting a copy leaves access from
the other by connectivity after deleting v. After deleting any
other vertex, follow a simple path from v to a surviving vertex
of C in the original incidence graph avoiding that deletion.
It starts at one of the two copies after splitting.

For completeness the two-path implication follows by splitting
each vertex into input and output joined with capacity one.
Give the links in either direction capacity two, and join a
source to the two starting inputs and the target outputs to
a sink, also with capacity two. Send one unit along any path.
If a second cannot be sent even allowing reversal of that first
unit on used edges, the vertices reachable by residual edges
give a cut of capacity one. Indeed all edges leaving are full
and none entering carries flow. The unique split vertex of this
cut would meet every path, which was excluded. Two integral
units decompose into the required paths after discarding loops.

Truncate at the first contacts with C. Join the two paths by
either arc. We have two simple paths from v⁺ to v⁻. Omit their
end edges and write F,H for the respective first and last
frames, the same for both paths. The transports from F to H
take the selected slot of F, namely v, to the selected slot of H,
which differs from v. They differ by a transposition because of
the return on C. Thus their parities are opposite.

There are two return maps H to F fixing v, also of opposite
parities. Each of the four composites moves v. The two even
composites must therefore be three-cycles. They use different
paths and different closing maps. Identifying the split vertices
gives simple incidence rings, proving the first assertion.

The two maps at v have costs θ and 90°−θ. Distinct incident frames
are geometrically different so 0 < θ ≤ 45°. The strict turning
bound [060b](060b-half-turn.md) gives both open-path inequalities.
These hold at ties as well.

This argument also works for **any** simple incidence cycle
avoiding v with transposition return under the chosen maps.
Only the existence and known return of C used the all-zero
hypothesis.

## 4. The other alternative gives three edge-disjoint odd cycles

Suppose G−v has a proper three-colouring, for instance the one in
§1 when Z is bipartite. For **each pair of colours** i,j, look at
the graph induced by them. Some component connects a mate of colour
j at a base missing i to a mate of colour i at a base missing j.
Otherwise swap i and j in every component meeting the first kind
of mate. Every base formerly missing i now misses j, none formerly
missing j now misses i, and a base missing the third colour still
misses it since its mates are adjacent. This contradicts §1.

Take a shortest such connecting path. It has odd length, alternates
i and j, and together with v gives an odd ring. It cannot have just
one edge, since the two mates would then have to belong to the same
base through v. No frame repeats along the ring. At an interior
pivot the previous and next rays have the same colour. At an end
pivot the next interior ray differs in colour from the remaining
mate at v. Both facts prevent two consecutive edges from belonging
to one triangle, and nonconsecutive edges are disjoint.

The three odd rings obtained this way are **edge-disjoint in G**.
Off v each edge has a unique pair of colours. At v each used edge
specifies the colour of the mate and the missing colour of its
unique base through v, hence also the pair. They may share vertices.
These are odd cycles, with no assertion that they are induced.

Thus every deletion colouring either supplies an all-zero odd hole
or has this three-ring alternative. This part uses no connectivity
or order bound. The use of colour swaps is related to
[round 29](../../notebook/29-chains-and-switches.md).

## 5. Checks on three real examples

Run `python3 -B deleted.py` in this directory. The counts range
over all pairs consisting of a deleted v and a colouring after
deletion, including optional choices at rays no longer in any
base. The range counts **induced odd holes on Z** per colouring.
A dash for the shortest hole means Z can be bipartite, with the
number of such cases in the last column.

| System | r(v) | Pairs | Range | Possible shortest lengths | Bipartite |
|---|---:|---:|---:|---|---:|
| CK31 | 1 | 52 | 2–20 | 5,7 | 0 |
| CK31 | 2 | 124 | 2–27 | 5,7,11 | 0 |
| CK31 | 3 | 60 | 0–6 | –,5,7,9 | 24 |
| CK31 | 4 | 114 | 0–21 | –,5,7,9,11 | 20 |
| Peres33 | 1 | 384 | 4–6 | 7 | 0 |
| Peres33 | 2 | 96 | 2–6 | 7 | 0 |
| Peres33 | 4 | 456 | 0–6 | –,5,7 | 120 |
| Cubic39 | 1 | 2676 | 3–26 | 5,7 | 0 |
| Cubic39 | 4 | 3234 | 0–29 | –,5,7,9,11 | 177 |

In particular the bound r(v) ≤ 2 for the all-zero assertion is
sharp even on CK31. A restriction to pentagons would miss every
case of r(v) ≤ 2 on Peres33.
