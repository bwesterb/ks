# At least twelve rays off the three coordinate planes

**Theorem, computer-assisted.** Choose **any orthonormal frame** in
real dimension three. In every uncolourable system at least twelve
distinct rays have all three coordinates nonzero. There is no bound
on how many rays may lie on the three coordinate planes. The three
axes need not belong to the system.

Here a colouring selects one ray in each required orthogonal triple
and no two perpendicular rays. We can impose every geometric
constraint, since this only strengthens the requirements. The result
is sharp. In the [31-ray Conway–Kochen set](../../experiments/local-minimality/ck31.txt)
there are three axes, sixteen other rays on the planes and twelve
off the planes.

**Degree consequences.** For a full graph on n rays, any base x,y,z
satisfies

    deg(x) + deg(y) + deg(z) ≤ n − 9.                            (1)

Indeed the union of the planes contains the three axes and
Σ (deg(x)−2) non-axis rays. If x,y are perpendicular and their
common normal is absent, the bound is

    deg(x) + deg(y) + h ≤ n − 12,                               (2)

where h counts rays in their span other than x,y. In this case
the two neighbourhoods are disjoint, include x,y between them and
avoid these h rays. The bounds also apply if we count fewer pairs
on the left, taking care that the absent common normal really is
absent in (2). For example (1) gives **20 at n = 29, 21 at n = 30**.
Summing (1) over required bases gives Σ r(x) deg(x) ≤ (n−9)T, where
r(x) is the multiplicity in the T bases.

The proof enumerates only a small part of a putative system. It
does not use a previous lower bound on the size of a KS set. We
use the forest of [033](../frame-skeleton/033-frame-forest.md),
eliminate the plane rays and derive linear comparisons between logs
of ratios of coordinates.

## 1. Completing the planes

Call a ray with all coordinates nonzero interior. Given a set R of
interior rays, add the three axes. For each interior ray x and
each i = 1,2,3 add to the plane Hᵢ perpendicular to axis i the ray
hᵢ(x) perpendicular to x, and its mate in that plane. This mate is
the projection of x onto Hᵢ. Coincident rays are included just once.

This finite completion captures arbitrary plane rays. Non-axis
rays in different planes have just one overlapping coordinate, so
cannot be perpendicular. In one plane the perpendicularity relation
on non-axis rays is a matching. A ray of Hᵢ with an interior neighbour
is already included, as is its mate. Thus any further rays occur in
pairs or singly, with no constraints outside that pair except those
involving axis i. If the axis is selected assign both zero. Otherwise
select one of each pair. Consequently a colouring of the completion
extends to arbitrary further plane rays.

Suppose a counterexample has at most eleven interiors. Choose a
subset R of its interiors minimal for uncolourability of this
completion. The empty set is colourable. A base containing any
interior has one of two forms.

* An **interior triple** has all its rays in R.
* A **side base** has two rays x,y of R and hᵢ(x) = hᵢ(y) for
  some i. Its edge xy gets label i.

Every member of R occurs in at least one of these bases. Otherwise
omit it, colour the smaller completion, restore all plane rays,
then restore the omitted ray with value zero. Thus |R| ≥ 2.

Form the graph G on R of just the edges of these two types of
bases, including all three edges of each interior triple. A pair
has only one common normal, so G has no four-cycle. Every triangle
in G is an interior triple, and no side edge belongs to a triangle.
The edges outside triangles are precisely the side edges. At most
one edge of each label occurs at any vertex.

These edges form a forest. For a unit representative x set
P(x) = |x₁x₂x₃|. Moving along a side edge of label i amounts to
replacing xᵢ by xᵢ−1/xᵢ and normalizing. This is the unique other
ray perpendicular to x in the span of x and axis i. With p=xᵢ²
the ratio of the new P to the old is √(p/(1−p)). At a minimum
of P on a cycle the two different exit labels would both require
squared coordinates at least 1/2. This is impossible for an interior
ray.

## 2. Three real numbers at an interior ray

Write c(x) = 0 if all signs agree, or c(x) = i if coordinate i has
the exceptional sign. These are the four projective octants. For
(i,j,k) in cyclic order define

    σᵢ(x) = sign(xⱼ xₖ),
    lᵢ(x) = log |xⱼ/xₖ|,
    vᵢ(x) = σᵢ(x) lᵢ(x).

Then σᵢ is positive exactly in octants 0 and i, and l₁+l₂+l₃ = 0.
The normals hᵢ(x) and hᵢ(y) belong to the same perpendicular pair
in their plane exactly when **vᵢ(x) = vᵢ(y)**. With equal σᵢ the
normals then coincide, with opposite σᵢ they are perpendicular.
Indeed the projected slopes xⱼ/xₖ and yⱼ/yₖ agree in the first
case and are negative reciprocals in the second.

For perpendicular interiors x,y their octants differ. Set
i = c(x) XOR c(y), the bitwise exclusive-or on 0,1,2,3. We can
orient x,y with the signs agreeing except in coordinate i.
A side edge then has label i, since exactly the other two
coordinates have equal ratios across the edge. For any perpendicular
pair set

    u = lⱼ(x) + lⱼ(y),            w = −lₖ(x) − lₖ(y).

Dividing the perpendicularity equation by |xᵢ yᵢ| gives

    exp(u) + exp(w) = 1.                                         (3)

In particular both terms u,w are strictly negative. Since σⱼ
changes sign across this edge, u < 0 is a strict comparison of
vⱼ(x) and vⱼ(y). For σⱼ(x) positive it gives vⱼ(x) < vⱼ(y),
and for negative it gives the reverse. The comparison for k is
reversed again because of the minus sign in w.

We can permute the octant names arbitrarily. Reflecting a coordinate
adds its label by XOR and permuting the axes permutes the three
nonzero labels. Together these give all 24 permutations. This uses
only changes of frame that leave the union of the planes fixed.

## 3. Testing a selection without listing plane rays

Try choosing axis a and a subset S of R independent on G that hits
every interior triple and every side edge of label a. All normals
in Hₐ must be zero, so edges of label a are settled. In either
other plane Hᵢ each perpendicular pair must have exactly one 1.

* For each x in S demand zero on hᵢ(x).
* For each side edge xy of label i missed by S demand one on
  hᵢ(x). Either endpoint gives the same normal.

The selection extends unless one of the following relations holds.

1. Two rays in S are perpendicular.
2. In some Hᵢ with i different from a, two demands for the **same**
   value have perpendicular normals.
3. In such an Hᵢ two demands for **opposite** values have the
   same normal.

Indeed these are the only obstacles to completing the perpendicular
pairs. Every side edge already hit forces its normal to zero via
the selected endpoint. Conversely every obstruction in the list
prevents this particular choice.

For cases 2 and 3 we know the required sign relation on σᵢ, and
the only further condition is equality of vᵢ. Thus a possible
completion of the geometry must satisfy at least one relation in
each row of alternatives, one row per (a,S).

A useful early exit takes all rays in one octant C. They are
independent. If this hits the interior triples and the side edges
of some label a, it works. Indeed every edge of label i has as
its two octants a full sign class for σᵢ. A missed edge therefore
demands one at a normal with the sign opposite to that of C. No
two demands can clash. Here and above the sign of a demand refers
to σᵢ of the interior ray supplying it.

## 4. Finite search

Run in this directory with a C++20 compiler and standard Python 3.

    python3 -B verify.py

The [runner](verify.py) needs no graph input or solver. It also
checks the 31-ray example. The full check takes about 25 seconds.

[generate.cpp](generate.cpp) builds all graphs with no four-cycle
one vertex at a time through order eleven. Insist that the new
vertex has minimum degree in the resulting graph. This is complete
by deleting such a vertex. Its neighbours must have no old common
neighbour in pairs. Only at output do we exclude isolated vertices.
Duplicates are suppressed by a key containing the entire adjacency
matrix in graph6 format. Refinement and individualization choose an
order. We need only that equal keys imply isomorphism.

[relations.cpp](relations.cpp) filters for the forest condition,
then assigns octants in order of first use. Adjacent vertices have
different octants, as do the neighbours of any one vertex along
side edges, because their edge labels differ. Try the early exit
of §3 and apply the comparisons of §2 on G. Include vᵢ equality
on each side edge of label i.

Make the rows of §3, dropping supersets. If any row is empty,
every realization allows a colouring. Otherwise take an unsatisfied
row, branching on its first true relation. Forbid earlier alternatives
in the remaining branches. Each branch maintains the three equality
relations, with all consequences of merging two classes, and their
strict orders closed by transitivity. Discard a relation if it
would contradict those comparisons. Also apply the following tests.

* A new perpendicularity cannot be within an octant, form a
  triangle or square, or give equal projections as rays in the
  plane of its label. A triangle or a side base would already
  have been included in G.
* Projected normals at perpendicular interiors can never be
  perpendicular to one another, as the remaining coordinate
  product is nonzero. They cannot coincide unless we already
  have the corresponding side edge.
* With coincident normals the two interiors cannot have a common
  interior neighbour. The common normal is unique and lies on a
  plane. Coincidence in two different planes would also determine
  the interior ray uniquely by two coordinate ratios.

A contradiction need only be detected when the test happens to
apply. For instance a later perpendicularity could make a previously
merged class impossible. Leaving such a system in the last step
is safe. Stop adding relations when every row is satisfied. Any
actual counterexample would have followed a branch to that point.

## 5. The last comparisons

[compare.py](compare.py) has two variables l₁,l₂ per ray and
substitutes l₃ = −l₁−l₂. It enforces each recorded vᵢ equality
and takes the two strict inequalities in (3) for every recorded
perpendicularity. First eliminate equalities by substitution, keeping
the same positive scale on **all** terms of (3). Test the remaining
strict inequalities by Fourier–Motzkin elimination using integers.

When this does not suffice, compare two equations (3) with exponent
pairs (a,a′) and (b,b′), in either order within each pair. The two
tests are that the linear conditions together with b ≤ a are
impossible, and that the linear conditions together with b′ < a′
are impossible. The first gives b > a, so (3) forces b′ < a′,
contradicting the second. One such comparison suffices in every
remaining case. No values of logs or exponentials are approximated.

An output row in the intermediate file gives G, the octants and
four decimal bit masks. For x > y numbered from zero the bit is
x(x−1)/2 + y. The first mask lists known perpendicularities,
including G. The other three give the equalities of v₁,v₂,v₃
including the side edges.

| Interiors | Graphs | After octants | After orders | Start branching | Nodes | Final rows |
|---:|---:|---:|---:|---:|---:|---:|
| 2–6 | 43 | 0 | 0 | 0 | 0 | 0 |
| 7 | 73 | 9 | 9 | 0 | 0 | 0 |
| 8 | 234 | 142 | 112 | 20 | 50 | 0 |
| 9 | 879 | 2,532 | 1,865 | 278 | 1,192 | 0 |
| 10 | 3,839 | 44,417 | 29,742 | 5,031 | 50,197 | 0 |
| 11 | 20,112 | 711,700 | 434,708 | 76,609 | 1,870,795 | 574 |

The columns after graphs count labelled cases, with repetitions
allowed. Of the 574 final rows, 567 fail the linear test and 7 fail
by a comparison. The table reproduced with GCC and Clang. A second
implementation with a different ordering and graph6 inputs from
nauty produced 554 final rows, of which 549 and 5 respectively failed
the two tests. The number of final rows depends on which alternatives
are branched on first.

This proves the lower bound on interiors subject to the finite
checks. At equality the coordinate frame of Conway–Kochen already
has 19 rays on the planes. The theorem leaves open how few plane
rays could suffice with twelve interiors.

**Update.** [047b](047b-twelve-forces-conway-kochen-or-peres.md)
classifies equality and gives a minimum of 19 rays on the planes.
