# Thirteen rays outside two planes with absent normals

**Theorem, computer-assisted.** Let a finite uncolourable family
of distinct real rays in dimension three omit two distinct
directions X,Y. At least **thirteen rays lie outside X⊥ ∪ Y⊥**.
There is no upper bound on the order.

If X,Y are perpendicular, use them in an orthogonal frame. By
[047f](../interior/047f-fourteen-interiors.md), at most fourteen
interiors would force one of five systems containing all three
axes of this frame. Thus at least fifteen rays are interior.

For nonorthogonal X,Y follow
[057zo](057zo-two-absent-normals.md), adding a test of
**both** attempted selections, X = 1 and Y = 1, to reduce
the number of possible assignments of leaves before joining
them. Each attempt is made after adjoining the indicated
direction.

## 1. Twelve would give at most thirty rays

Pass to an inclusion-minimal uncolourable subset, taking all
geometric bases and perpendicularities. Every ray belongs
to a basis and has degree at least three. Let F be the rays
outside the two planes. At least twelve remain by 057zo.
Suppose exactly twelve remain.

Write h for the common perpendicular of X and Y, and H for
its presence indicator. Call the rays in X⊥ except h the
X-leaves, similarly for Y. Write Lₓ,Lᵧ for their counts.
As in [057zn](057zn-outside-two-planes.md), count

* t triples entirely in F,
* a,b pairs in F completed by X-leaves and Y-leaves respectively,
* e pairs in F completed by h,
* s singletons in F completed by one leaf from each plane.

The total number of bases is T = t+a+b+e+s and H = [e > 0].
The X pairs together with the h pairs form a matching avoiding
all singleton vertices, as do the Y pairs together with the
h pairs. Exchange the planes so a ≥ b.

Adjoin Y temporarily. Exactly 12+Lₓ other rays are nonorthogonal
to Y. By [030c](../active-extension/030c-eighteen-nonorthogonal.md)
and 057zn (1) we have

    6 ≤ Lₓ ≤ s+a ≤ 9−e,

and similarly for Lᵧ and s+b. Thus **e ≤ 3** and

    N = 12+Lₓ+Lᵧ+H ≤ 12+2s+a+b+H ≤ 30−2e+H ≤ 30.

This allows all the contact bounds in
[057zj §4](057zj-eight-off-frame.md). In particular we can
use T ≥ 12 by
[056x](../base-types/056x-twelve-through-thirty.md) and
r(v) ≤ min(5,T−9) at every ray v, where r counts occurrences
in bases. These multiplicity bounds use 030c and
[027c](../zero-arcs/027c-nine-required.md).

## 2. First tests on the twelve rays

Take the entire perpendicularity graph on F. There is no
four-cycle. Every vertex has degree at least one since at most
two neighbours are outside F. Use the generation of
[057zm §2](057zm-ten-common-nonorthogonal.md), adjoining a
vertex of minimum degree at each extension. Deleting any vertex
of minimum degree proves completeness by induction. Allow isolated
vertices through order eleven.

Use every triangle as a triple. On each edge outside triangles
choose an X, Y or h mark to indicate its completion, or leave
the edge outside bases. The endpoints of h marks have no other
neighbour outside F, so have at least two neighbours in F.
Endpoints of different h pairs cannot be adjacent or share
a neighbour in F. Choose the singleton set S, requiring each
vertex to occur in at least one basis. Check the counts of
§1 and the test t+b ≥ 4−H from 057zn (2).

Use the strict comparisons and weight tests of
[057zp §2](057zp-one-absent-normal.md). In particular
the nonzero weights (X·v)(Y·v)/(X·Y) sum to one on every
triple and marked pair, and are one at singletons. Propagate
integer weights and check that weight-one vertices induce
a bipartite graph. No vertex can have three such neighbours.
If some independent set in F already meets every triple,
marked pair and singleton, selecting just this set gives
a colouring.

Before assigning leaves use the following lower bounds on
degree and contacts. Write dᵢ for degree within F, rᵢ for
multiplicity, Pᵢ for the set of mates of i within F, and
U = 12+2s+a+b+H. Let cᵢ count forced neighbours outside F,
two for a singleton or for an endpoint of both an X and a Y
mark, one for any other marked endpoint, and zero otherwise.

    mᵢ = max(dᵢ+cᵢ, 2rᵢ+[rᵢ=1], 3),
    kᵢ = Σ over F neighbours j of (rⱼ−[j ∈ Pᵢ])
         + max(0, mᵢ−dᵢ−2rᵢ+|Pᵢ|).

These bound degree and the number of bases missing i but
containing a neighbour. Indeed 2rᵢ−|Pᵢ| outside neighbours
are mates, and any further ones cost at least one each. Use

    mᵢ ≤ dᵢ+2−[i at an h mark],    mᵢ ≤ U−19,    rᵢ+kᵢ ≤ T−6,
    mᵢ+mⱼ ≤ U−15                    on edges outside bases,
    Σ mᵢ ≤ U−12,    T−1 + Σ(rᵢ−1−kᵢ) ≥ 0     on triples.

The contact bound rᵢ+kᵢ ≤ T−6 is
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md).
The degree sums are from 047f, and the last bound counts
entirely interior triples as in 057zj.

## 3. Testing a single plane

Partition the X marks and singleton vertices into Lₓ nonempty
groups, one per X-leaf. Give each other member of F outside
the h marks an optional contact to at most one group. Contacts
are compulsory at degree one in F. Use exactly the restrictions
of 057zo §3. In particular two singletons cannot use the same
leaf. Perform the following test with Y adjoined and selected.

Enumerate independent sets in F meeting all t triples and
all Y and h marks. Each X-leaf must be selected if the choice
misses its group. Otherwise the leaf must be omitted and the
choice must meet every X mark and singleton in the group. In
the latter test an optional contact suffices to force omission
of the leaf, but cannot meet a mark or singleton.

Every surviving choice must select two perpendicular leaves.
Such pairs form a matching, and there cannot be an edge in F
between any two paired groups, by the square condition. As
in 057zp §4, branch on a choice having few available pairs,
using the first pair taken. Stop at a partial matching
obstructing every choice. Extra unrecorded pairs could only
obstruct more choices.

Check strict comparisons once more, this time including
all the X-leaves and the pairs used in the matching. For a
perpendicular pair u,v spanning Y, another neighbour z of u
has |Y·z| < |Y·v|. Apply both ways on every Y mark, every
h mark, and each singleton paired with its X-leaf. These
comparisons must be acyclic.

Keep a leaf assignment if at least one such partial matching
survives. Forget the matching itself. Repeat symmetrically
for the Y assignments with X adjoined and selected.

## 4. Joining the planes

For every surviving pair of assignments use the full joint
test in 057zo §3. It includes all cross edges at singletons
and all possibilities for further F neighbours of h. The
square test uses the external directions too. The colouring
test and degree and contact bounds use only original rays.
In particular the remaining decisions about edges among the
leaves and h allow no new triangle on the original rays.

At each search node demand an extra neighbour at every private
ray and at every shared ray with at most one shared mate.
Also find an independent selection meeting the bases if one
exists. Every such selection demands at least one further
edge inside it. Branch on a short unmet demand. A node with
no selection and no unmet degree requirement would be
unresolved.

## 5. Reproduction

Run [external_twelve.py](external_twelve.py) in this directory
with assertions and a C++20 compiler. It uses
[external_twelve.cpp](external_twelve.cpp), the graph generator
in [two_planes.py](two_planes.py), and the leaf assignment
and contact routines in [external_contacts.hpp](external_contacts.hpp)
shared with [external_planes.cpp](external_planes.cpp) for 057zo.

```sh
python3 -B external_twelve.py
```

| Stage | Count |
|:---|---:|
| Graphs on F | 126864 |
| Markings before the choice of S | 46562733 |
| Covered markings including S | 135866670 |
| Passing the first degree tests | 125991905 |
| Passing the remaining contact and degree tests on F | 17365811 |
| Passing the weight tests | 2165333 |
| No colouring selecting only rays in F | 2164884 |
| At least one X-leaf assignment survives | 1232513 |
| Assignments possible on both sides | 709541 |
| Single-plane assignments tested | 211962188 |
| Passing strict comparisons before matching | 138396124 |
| Admitting a partial matching | 27271478 |
| Combined assignments | 338496975 |
| Choices after h contacts | 339018825 |
| Contact search nodes | 157944780 |
| Unresolved nodes | 0 |

All cases close, excluding twelve counted rays. The order-eleven
calculation on F in 057zo also reproduces its original counts
using the shared routines.
