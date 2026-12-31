# Four arbitrary additions to the first even family

**Theorem, computer-assisted.** Every system of at most
31 real rays containing the 27-ray pattern of
[057zzam](057zzam-minimum-even-bases.md) is colourable.
Use all geometric bases and all perpendicularities.
In particular that pattern cannot be the source of a
binary row dependence in a KS system through 31 rays.

A geometric ingredient is that any outside ray has
**at most three** perpendiculars in the old family.
The calculation works across the entire two-dimensional
family of placements in [057zzan](057zzan-moving-twenty-seven.md).

## 1. Old contacts

Write A(x) for the set of old rays perpendicular to an
outside ray x. Two members must be at distance at least
three in the old graph. For distance one their third
basis member would be x, and at distance two their common
neighbour would be x. In either case x would be old.

For a triple of pairwise distant old rays, the determinant
of their representatives must vanish if they all belong
to A(x). Apply the positive-parameter substitution from
057zzan §3 to the determinant. If the result has at least
one term and all nonzero coefficients have the same sign,
the triple is impossible for every placement. Remove all
its shifts as well by relabelling.

Of 381 distant triples, only 72 in eight orbits remain.
No four-set has all four triples remaining. Thus there
are only 289 possible contact sets to check, including
the empty set, 27 singletons, 189 pairs and 72 triples.
This is a superset of the possibilities in any one
placement.

For the 45 old zero-one colourings, denote the selected
rays by S. Two finite extension rules hold.

1. For any two nonperpendicular old rays, possibly equal,
   some S contains both.
2. For every candidate contact set A and old ray p outside
   A, some S contains p and misses A.

## 2. New bases

Every new basis has at least two outside rays since every
perpendicular old pair already lies in an old basis. In
the graph on the outside rays label each edge belonging
to a mixed basis by its unique old member. Thus a label p
on xy means A(x) ∩ A(y) = {p}.

If there is a triangle of outside rays, the possible fourth
ray meets at most one triangle vertex by the common-normal
rule. There is at most one mixed basis. Pick a triangle
vertex away from this edge. Its contacts omit the label,
which cannot be perpendicular to two triangle vertices.
Select that vertex, set the other outside rays to zero,
and use rule 2 with the label. With no label choose any
p outside its contacts.

Otherwise the outside graph is a forest since squares
are impossible. With at most two labels, counted with
multiplicity, use rule 1 and set all outside rays to
zero. The exception is two perpendicular labels p,q.
Their edges are disjoint since old contacts at a vertex
must be distant. Select one endpoint of the q edge,
whose contacts therefore omit p. Use rule 2 to select
p and avoid these contacts. No other outside ray is
selected.

## 3. Three labelled edges

Only a star or a path on four vertices remains, with no
other outside edges. All three labels are distinct.
Incident edges with a common label would have the same
two rays and hence complete to the same basis. On a
path, a common label on the two end edges gives a square
with three consecutive vertices.

In the star let T be the three labels. They form one of
the 72 candidate triples as all meet the centre. Either
some S contains T, or there is a label p such that for
every possible contact set A at its leaf, some S contains
T minus p and misses A. The check uses just A ∩ T = {p},
by uniqueness of the common normal of the leaf and the
centre. In the second case select this leaf alone outside.

For a path use the notation

    x —p— y —q— z —r— w,     t = A(x),   u = A(w).

Here p,r are each distant from q. By relabelling put q
in U₀ and by reversal take p < r in the numerical labels
of 057zzam. Each leaf meets only its own label among the
three. Indeed meeting q gives two common perpendiculars
with its adjacent vertex, and meeting the opposite label
gives a square. Also |t ∩ u| ≤ 1.

Of 108,207 choices for the labels and leaf contact sets,
all but 28 can be coloured with q selected. Look for an
S containing q such that either p belongs to S or t
misses S, and similarly for r,u. Use the leaf of each
missing label.

For the remaining cases try the candidate sets a = A(y)
and b = A(z). They must satisfy

    a ∩ t = {p},      a ∩ b = {q},      b ∩ u = {r},
    a ∩ u = ∅,        b ∩ t = ∅.

The empty intersections follow by square exclusion.
One of two choices always works. Select y, choosing S
to miss a and either contain r or miss u. In the latter
case also select w. The other choice exchanges the two
ends of the path. This exhausts the possibilities.

## Reproduction

Run [even_extension.py](even_extension.py) with assertions
enabled from this directory. It uses only Python's standard
library and the polynomial functions in
[even_patterns.py](even_patterns.py).

    python3 -B even_extension.py

The run takes less than a second here.
