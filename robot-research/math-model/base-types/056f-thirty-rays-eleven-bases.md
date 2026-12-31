# Eleven bases on thirty rays cannot have a basis of shared rays

**Theorem, computer-assisted.** Suppose thirty distinct real rays in
dimension three are covered by precisely eleven orthogonal triples.
Require every geometric triple and every perpendicular pair. In an
uncolourable system, **each basis contains a private ray**.

Equivalently deleting any basis leaves at least **eight** bases,
one more than [056e](056e-seven-through-thirty.md) guarantees for a
general list through order thirty. This conclusion here assumes all
geometric bases are counted and all rays covered.

Indeed no ray lies in three bases by
[027c](../zero-arcs/027c-nine-required.md). Exactly three rays occur
twice. The theorem excludes the triangle case of
[040d](../turn-count/040d-multiple-centre-mates.md) by working at the
basis where these three rays meet.

## 1. Four bases at the axes, seven away

Suppose B is a basis of shared rays. Use B as coordinate frame, with
axes 1,2,3. There are exactly three further bases meeting B,

    Dᵢ = {axis i, pᵢ, qᵢ}.

Write Hᵢ for the plane normal to axis i. The other seven bases are
pairwise disjoint and avoid every Dᵢ. As in 056, each is an interior
triple or a side base, the latter having a plane ray h in Hᵢ and two
interiors orthogonal to h. Every interior has all three coordinates
nonzero. Write g for the number of interior triples and sᵢ for the
number of side bases of label i. There are 14+g interiors. The
non-axis rays of Hᵢ are exactly the pair pᵢ,qᵢ and the sᵢ side
normals. None of those side normals has a mate in Hᵢ, as this would
give another geometric basis through the axis.

By [036](../frame-average/036-ten-bases-always-colour.md) the
requirement on B is indispensable. Thus each sᵢ ≥ 1 by
[056d §1](056d-essential-basis-at-six.md). Explicitly, in a colouring
with B omitted all three axes are zero. Switch axis i to one and
its neighbours to zero. A side basis of label i must have lost its
selection. The number of bases untouched by axis i is uᵢ = 7−sᵢ.
By [024d](../single-centre/024d-five-untouched.md) this is at least
five. Hence

    1 ≤ sᵢ ≤ 2,      1 ≤ g ≤ 4.

Two more contact conditions hold. They use the nine-base cost of
ruling out a prescribed one from 027c.

* Every side normal h is perpendicular to an interior in a different
  residual basis.
* Both pᵢ and qᵢ have interior neighbours. These neighbours avoid
  the side edges of label i since their unique plane normal is
  already taken.

For either assertion suppose the indicated plane ray has no such
contact. Prescribe another axis a ≠ i at one. This meets B and Dₐ.
Omit the basis of the indicated plane ray and meet the other eight
bases with that prescription, possible by 027c. If the omitted
basis is still unhit, select the indicated ray. Its only possible
neighbours besides its own mates are axis i, already zero. This
would colour the whole system.

## 2. Seven forms

Use the four octants 0,1,2,3 and the sign test of
[056 §3](056-six-after-deleting-a-basis.md). An octant common to
all g interior words must be missed by at least one side edge of
each label. Three common octants require both sign classes of
each label. Two common octants require both classes for two
labels, and one class for the third. These conditions give the
following complete table up to symmetry.

| Form | Interior words | Side words |
|---:|:---|:---|
| 1 | 012 | 01, 02, 03, 12, 13, 23 |
| 2 | 012, 013 | 02, 03, 12, 13, 23 |
| 3 | 012, 013, 023 | 23, 13, 12, 23 |
| 4 | 012, 013, 023 | 23, 13, 12, 01 |
| 5 | 012, 013, 023, 012 | 23, 13, 12 |
| 6 | 012, 013, 023, 123 | 23, 13, 12 |
| 7 | 012, 013, 023, 123 | 01, 02, 03 |

For g = 2 there must be exactly two common octants. For g = 3
there must be exactly one, labelled 0. The three mandatory sides
then avoid 0, with two choices up to symmetry for the fourth.
For g = 4 there is either one common octant and a repeated interior
word or all four interior words. In the latter case the three
side words choose one of each complementary pair of edges of a
tetrahedron. These are a triangle or a star. Each occurrence of
a letter is its own ray.

## 3. Projection groups in one plane

Use the actual-contact relations Rᵢ and blocking rows from 056e.
Recall that Rᵢ(x,y) for different interiors means that both have
present normals in Hᵢ, and these normals are equal or perpendicular.
The sign σᵢ(x) = sign(xⱼ xₖ) is positive on octants 0,i. Equal
signs in the same class mean equal normals. The following extra
conditions distinguish this problem.

1. For a side normal h the class containing its two endpoints has
   only one sign and no endpoint of any other side of that label.
   By [051l](../connectivity/051l-quadrant-switches.md) it contains
   at most uᵢ−4 additional interiors, since these all occur once
   in untouched bases. By §1 it contains at least one additional
   interior. Add a row requiring such a relation.
2. There is only one possible paired group, the neighbours of
   pᵢ and qᵢ. Require one mixed-sign Rᵢ by §1. Every mixed class
   must merge with this group, as must every class outside the
   side endpoints of size greater than uᵢ−4. The code tests any
   new mixed relation only if both ends could still join the
   already compulsory group. Every required cross relation must
   still be available.
3. In a class outside the side endpoints, at most uᵢ interiors can
   occur, with at most uᵢ−3 in any one octant and at most one
   octant attaining that bound. Indeed the four quadrant weights
   of the full group sum to at most uᵢ and have range at most uᵢ−4
   by 051l. If the maximum is at least uᵢ−3, each other entry is
   at least one, so equality and three ones are forced. These
   upper bounds persist on every subset. Within the paired group
   the four directions correspond to the four octants. Indeed after
   orienting each ray with its i-coordinate positive, the projections
   on Hᵢ have four distinct coordinate sign patterns, one per direction.

Count at most one contact per pair of residual bases. Two distinct
perpendicularities between disjoint bases would either have the same
endpoint, identifying a common axis, or give a square. Thus reserve
a pair of bases when adding a perpendicularity between their interiors,
or when adding a new interior neighbour of a side normal in the other
base. Also reject an interior edge creating a second common neighbour
of two interiors already known to have the same plane normal.

Since all geometric triples are listed, an additional interior
triangle or a new geometric side basis is impossible. The checker
therefore retains the triangle tests of
[047d](../interior/047d-orders-of-signed-log-ratios.md).

## 4. Breaking symmetry when g = 4

Here each side label has one normal hᵢ. For each hᵢ choose one
interior neighbour xᵢ outside that side basis as in §1. It must have the sign
of the endpoints of that side. The checker computes permutations
of the octants fixing 0, together with permutations of the seven
contexts preserving the words. These induce permutations of the
interiors and the three side labels.

Among all choices of the xᵢ and all such labellings, take a
lexicographically least tuple (x₁,x₂,x₃). Impose its three
relations. Ban another such contact of hᵢ whenever substituting
that neighbour for xᵢ and relabelling could give a smaller tuple.
This keeps a branch for every possible system. No symmetry reduction
on neighbours is used at g < 4.

## 5. Reproduction

Run in this directory with Python 3 and a C++20 compiler using
libstdc++.

    python3 -B star.py

[star.py](star.py) uses the code generation of 056e in a temporary
directory, widening to 18 interiors and 153 pairs. The new
[contact tests](star.hpp) and [group rules](star_search.hpp)
implement §§1, 3 and 4. The remaining search and signed log
comparisons are those of 056e.

The full check took about eleven minutes on one CPU.

| Form | Interiors | Search nodes | Surviving leaves |
|---:|---:|---:|---:|
| 1 | 15 | 280,960 | 0 |
| 2 | 16 | 402,995 | 0 |
| 3 | 17 | 924,757 | 0 |
| 4 | 17 | 1,594,173 | 0 |
| 5 | 18 | 13,875,015 | 0 |
| 6 | 18 | 4,932,925 | 0 |
| 7 | 18 | 5,619,233 | 0 |

Every form closes, after 27,630,058 nodes in total.
