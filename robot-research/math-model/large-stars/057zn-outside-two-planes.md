# Eleven rays off two planes if one normal is missing

**Theorem, using earlier bounds.** Take any finite uncolourable
family of distinct real rays in dimension three. Fix distinct
directions X,Y with at least one of them absent from the family.
Then **at least eleven other rays are nonorthogonal to both**.
There is no upper bound on the order.

In particular, if both normals are missing, at least eleven
rays lie outside the union of the planes X⊥ and Y⊥. If only
X is missing the count of eleven also excludes Y.

The argument below is by hand from
[030c](../active-extension/030c-eighteen-nonorthogonal.md)
and [056y](../base-types/056y-the-cost-of-a-common-mate.md)
for nonorthogonal directions. For perpendicular X,Y use the
at least twelve interiors of the orthogonal frame by
[047f](../interior/047f-fourteen-interiors.md).
All perpendicularities and geometric bases may be imposed.

## 1. A quadratic vanishing on the singleton rays

Suppose X,Y are nonorthogonal and write h for their common
perpendicular. Use unit representatives and set C = X·Y.
Call the rays perpendicular to X other than h the X-leaves,
and similarly for Y. Write F for the other rays distinct
from X,Y,h, so that F consists of the rays to be counted.

Consider the bases avoiding X and Y. Each contains at
least one member of F because two rays in either centre's
perpendicular plane would require the centre. Write

* t for the number of triples in F,
* a and b for the numbers of pairs in F completed by
  X-leaves and Y-leaves respectively,
* e for the number of pairs in F completed by h,
* s for the number of bases with one ray in F, an X-leaf
  and a Y-leaf.

Call the F members in the last case **singletons**. These
s rays are distinct. A ray of F has at most one neighbour
in each of X⊥ and Y⊥ by uniqueness of the common
perpendicular. A leaf and its neighbour in F determine the
third member of a basis. Consequently the a+e pairs form
a matching avoiding all singletons. The b+e pairs do also.

At a unit ray v write

    w(v) = (X·v)(Y·v) / C.

By orthogonal expansion the three weights in each basis
sum to one. The weights on either plane vanish. Thus
each singleton has weight one and each of the a+b+e
pairs has sum one. In particular no basis consists of
three singletons.

**No ray is perpendicular to three singletons.** In fact
every weight-one ray lies on the homogeneous quadratic

    Q(v) = (X·v)(Y·v) − C(v·v) = 0.

The restriction to any plane is nonzero. On a nonzero
vector of the plane perpendicular to X it takes a
nonzero value. A nonzero binary quadratic has at most
two projective zeros. Apply this to the perpendicular
plane of the ray under consideration.

## 2. Three more rays than occupied leaves

Suppose X is absent and every X-leaf occurs in a basis.
Y may be present or absent. Write L for the number of
X-leaves. We claim the stronger count

    |F| ≥ s+a+e+3 ≥ L+e+3.                                     (1)

Indeed each X-leaf occurs in one of the a+s bases, since
it is nonorthogonal to Y.

Adjoin X,Y if absent, imposing all the new geometric
constraints. This preserves uncolourability and all counts
above. Let δ be one if X and h now share a basis, zero
otherwise. Similarly let γ indicate that Y,h share a basis.
The bases untouched at X, containing no neighbour of X,
are exactly the r(Y)−γ bases through Y avoiding h
and the t+b other bases. Hence 056y gives

    t+b ≥ 4−δ.                                                  (2)

When δ = 1 the third member A of the X,h basis is an
original X-leaf. It lies in the span of X,Y. Its only
possible perpendicular in Y⊥ is h. Thus its original
basis must be one of the a bases. At the two F members
v of that basis the weight is

    w(v) = (X·v)²,

since v belongs to the plane spanned by X,h.

Partition the nonsingletons of F into blocks by grouping
each of the a+e pairs together and keeping all remaining
vertices in individual blocks. Write

    m = |F|−s−a−e

for the number of blocks.

A triple in F with two singletons must have weight −1
on its other ray. Any ray can serve in this role at most
once by the quadratic argument. In a paired block at most
one member can do so because the weights sum to one.
When δ = 1 the block at A cannot do so at all. Thus
there are at most m−δ such triples.

Every other triple in F and every one of the b pairs
uses two nonsingletons in distinct blocks. Indeed the
completion of a paired block is already known and lies
elsewhere. Between any two blocks there is at most one
perpendicular pair. Two with distinct ends would give a
square of rays. Two sharing an end would require that
end in F to be the known completion of a paired block.
A crossing between blocks can be used in only one basis.

Combining the two counts with (2) gives

    4−δ ≤ t+b ≤ m−δ + binom(m,2).

This forces m ≥ 3 and proves (1).

## 3. No coverage assumption

Pass to an inclusion-minimal uncolourable subset, in which
every ray belongs to a geometric basis. X remains absent.
Apply (1) with F and L for this subset. Now adjoin only
Y if necessary, leaving X absent. The rays other than Y
nonorthogonal to Y are exactly F and the X-leaves.
Consequently 030c gives

    18 ≤ |F|+L ≤ 2|F|−3−e.

This proves |F| ≥ 11. The rays counted in the subset
are still counted in the original family.
