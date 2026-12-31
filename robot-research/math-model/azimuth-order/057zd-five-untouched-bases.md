# Five untouched bases and the signs of projected walks

**Theorem, computer-assisted.** Suppose a family of distinct real
rays in dimension three has exactly eleven geometric bases, pairwise
disjoint. Impose every perpendicular pair and every geometric base.
If the family is uncolourable, **each covered ray has at most four
extra neighbours** among the covered rays. Thus deletion of a
covered ray and all its neighbours leaves at least six bases.

By [057zc](../turn-count/057zc-no-cubic-at-thirty-nine.md), at
39 contacts all bases are disjoint and every covered ray has at
least two extra neighbours. The possibilities at this count have
therefore narrowed to 2, 3 or 4 at every ray.

The argument gives a local test usable at any number of bases.
It works by finding a colouring with the chosen ray at zero.
It uses only the cyclic order of groups of azimuths, with no
bounds on the angles. The new rules in §3 propagate actual
dot-product signs along walks in this order.

## 1. The order of five untouched bases

Discard uncovered rays, which can later take zero. Take X in
a base with U and V. Write m(Z) for the number of neighbours
of Z outside its own base. Every m is positive by
[036](../frame-average/036-ten-bases-always-colour.md). Indeed
if m(Z) were zero we could omit its base, colour the other ten,
and select Z.

Put X vertical. Call its neighbours horizontal, all other
rays except X active, and a base of three active rays untouched.
Each of the m(X) further horizontals Y occurs in a different
base with two active rays. Call these bases sides. No two such
horizontals can be perpendicular since that gives another base
through X. A side therefore has the form Y,a,b with the
projections of a,b onto the horizontal plane pointing in
opposite directions along the line perpendicular to Y, after
orienting them towards X. The number of untouched bases is

    t = 10 − m(X).

Use [051l §§1–2](../connectivity/051l-quadrant-switches.md).
Here are the details in this setting. Give each active ray its
directed azimuth, measured after orienting it towards X. Two
perpendicular active rays have smaller azimuthal separation
strictly greater than 90°. An active ray can be perpendicular
to at most one horizontal, by uniqueness of the common
perpendicular with X. Make one group of all active neighbours
of U or V, one for each Y of all its active neighbours, and
singleton groups otherwise. Within a group, azimuths agree
modulo 90°. Each untouched base uses three distinct groups.
In fact two members in one group could be perpendicular only
on the same projected line, giving a triple with their common
horizontal.

A small independent rotation of each group's azimuths can
separate all group residues modulo 90°, preserving the strict
separations. This uses no perturbation of a ray. Divide the
circle into four consecutive open quadrants away from the
azimuths. For **any** quadrant j we can select all active rays
in j and complete all bases other than the untouched ones,
with X zero. Give a horizontal zero if the line perpendicular
to it has a direction in j, and one otherwise, using the
perturbed line of the group. This selects exactly one of U,V
and works on each side.

Let dⱼ be the number of untouched bases missing j. If no
colouring has X zero, then

    dⱼ ≥ 1,      Σ dⱼ = t.

At a group let wⱼ count its occurrences in untouched bases
in quadrant j. Sweeping the boundaries forward through the
group replaces dⱼ by dⱼ+wⱼ−wⱼ₊₁. So t ≥ 4, and at t = 4
every w is constant on the four quadrants. Only the group
at U,V can then contribute, impossible for an untouched base.

For the rest assume **t = 5**. Exactly one quadrant has dⱼ = 2.
At each group the total of the positive rises wⱼ₊₁−wⱼ is at
most one. A group at Y uses only two opposite quadrants, so
Y has at most one neighbour z among untouched rays. Call such
a side attached. All other sides can simply use Y. Indeed this
horizontal has no further active neighbour. A neighbour on any
other side would have two horizontal neighbours.

At U,V we have s = m(U)+m(V) occurrences, all among untouched
rays by the same reasoning. We have 2 ≤ s ≤ 5. Relabel by
a rotation to get the following sole possibilities for w.

| s | 2 | 3 | 4 | 5 |
|---|---|---|---|---|
| w | 1100 | 1110 | 1111 | 2111 |

These follow just from the bound on positive rises. Call
these s rays anchors. Choose the quadrants just before the
group of anchors crosses. List the remaining n = 15−s
untouched rays by increasing group residue, numbered 0 to
n−1. Each contributes only once in its group.

**Ray i lies in quadrant (s+i) mod 4.** At a single occurrence
in quadrant k the double miss moves from k−1 to k. At the
anchor crossing it moves to s−1 for s ≠ 4. At s = 4 the
anchor crossing has no effect and we may start with the first
single occurrence in quadrant zero by rotation.

An untouched triple in increasing residue order must use
three consecutive quadrants in increasing cyclic order. For
two different residues in this order, the quadrant increment
must be 1 or 2 to permit strict separation greater than 90°.
For all three pairs this forces the two successive increments
to be 1.

## 2. A finite list of tests

[The generator](quadrant_orders.py) puts the anchors in
quadrants 0,1,…,s−1 modulo four. Take U perpendicular to
the even anchors. An anchored triple gets two later positions
of the required quadrants. At s = 5 order the two triples
with a quadrant-zero anchor by their first later position.
Form the other triples in order of their first positions.
This gives 112,64,37,11 lists at s = 2,3,4,5 respectively.

For h attached sides, choose h of the n positions i. A horizontal
Y can appear here only once, and no two can use the same i.
The projection of its chosen z points along the projection
of one of the two side options, say a. Thus a uses the same quadrant as z,
and b uses the opposite one. Orient Y by the quarter turn
forward from z. Use U,V at the anchor residue in quadrants
one and zero, respectively. All these specifications are
unchanged by sufficiently small group perturbations as
direction relations within each group.

Try either U or V. Take one ray per untouched triple avoiding
neighbours of the chosen mate. For each attached side whose z
was chosen, use either a or b. At every other side use Y. If
such a selection fails it must contain a pair of perpendicular
active rays. Call this a blocking edge.

For uncolourability the actual edges must block **every**
selection in this list. Start with the perpendicular pairs of the bases,
X joined to each Y, the anchor incidences at U,V, and the links
Y to z. New edges cannot form a triangle or square by the
full list of geometric bases and common perpendicular uniqueness.
They cannot join rays of one group since a horizontal would
complete the pair to a base. The signed tests below narrow
the options further.

## 3. Signs from one projected order

The following two rules hold for **any** finite set of rays
with a vertical pole X and the active orientations above.
Orient horizontals by either sign. Denote by [a,b] the sign of

    X · (a × b).

For the vectors used below this sign is read from the projected
order. For instance, for a quadrant increment of one it is
positive, and for an increment of two it is negative when the
residue of b is larger. When a,b are distinct neighbours of
the same active i it is **nonzero**. Indeed projection along
X on the plane i⊥ is injective since X·i > 0. Thus the
perturbed order gives the true sign in every such use.

Start with positive dot products whenever both rays are
active and their projected dot product is nonnegative. When
at least one is horizontal use the sign of the projected dot
product if nonzero. These initial signs are valid with the
perturbed order. A zero horizontal dot product in the actual
configuration occurs within a group or for the two paired
horizontals, so is preserved. We omit X from these initial signs.

**Three edges.** On any perpendicular walk a,i,j,b with i,j
active and no immediate reversal,

    sign(a · b) = [a,j] [i,b].

Indeed with unit vectors and w = i × j, a is a linear combination
of j,w and b of i,w. Their dot product is the product of their
w coefficients. The signs in the formula are the negatives
of the corresponding coefficient signs since X has positive
dot product with both i,j. This rule allows a = b.

**Three neighbours.** For distinct neighbours a,b,c of active
i write c = λa + μb. The coefficient signs are

    sign λ = [c,b] [a,b],        sign μ = [a,c] [a,b].

This follows by taking cross products against b and a.
For any ray d, if the two summands in

    c · d = λ (a · d) + μ (b · d)

have the same known nonzero sign, or one is zero and the other
has a known nonzero sign, that sign is forced on the left.
Propagate symmetrically to closure. Any contradictory signs
or a required nonzero dot product on an edge rule out that
partial graph. In particular every newly determined nonzero
sign forbids the corresponding future blocking edge.

## 4. Computation

A row records all possible blocking edges for one selection.
Discard rows already blocked, and branch on the remaining
available edges in a short row. In each branch add the chosen
edge and exclude the earlier alternatives of that branch.
An empty available row refutes the branch. This search is
complete since any blocking graph must contain a first available
edge of the row. The three-edge rule is used throughout.
Rerun the forms surviving this first pass from scratch with
the three-neighbour rule as well.

Run in this directory with assertions enabled.

```sh
g++ -std=c++17 -O3 projection_signs.cpp -o /tmp/ks-projection-signs
python3 -B quadrant_orders.py 0 5 | /tmp/ks-projection-signs
```

[The checker](projection_signs.cpp) gives these counts.

| Attached sides h | Forms | Second pass | Unresolved |
|---:|---:|---:|---:|
| 0 | 224 | 0 | 0 |
| 1 | 2741 | 0 | 0 |
| 2 | 15490 | 0 | 0 |
| 3 | 53537 | 0 | 0 |
| 4 | 126280 | 14 | 0 |
| 5 | 214698 | 315 | 0 |

There are 28127810 nodes in the first pass and 78845 in the
second with the tested row order. Ties in row sorting can
change the node counts. Since m(X) = 5 implies t = 5 and
h ≤ 5, this proves the theorem.

The local conclusion is slightly more general. With **any**
number of disjoint geometric bases and t = 5 at X, suppose
m(U),m(V) are positive. If at most five sides are attached,
there is a colouring with X zero. The initial reference to
036 only supplies positivity of the mate degrees in the
eleven-base application.
