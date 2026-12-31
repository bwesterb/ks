# Four independent bits across a small cut of frame sites

Suppose 29 or 30 distinct real rays in dimension three form an
uncolourable family covered by exactly twelve geometric bases.
Require every geometric basis and perpendicular pair. Put one
site at every basis and every extra pair as in
[082b](082b-the-code-of-unselected-rays.md).

**Theorem, using computer-assisted type bounds.** Partition the
sites into two classes each using at most eighteen original rays,
counting common rays in both. The matrix of the parity code
across this partition has rank **at least sixteen** over every
field. Equivalently, on the common rays the parity equations
permit at least sixteen boundary words, with at least four bits
freely specifiable. This counts parity words before testing
whether local symbols are nonzero.

The assertion strengthens the cardinality bound on common rays.
Four rays can in principle carry only three independent bits,
for example the mates in two bases at the same pivot. All
such failures of independence are excluded here.

## 1. Small rank would allow the sides to agree

Let R be the common rays. Take each of the two induced families
on the rays used on the corresponding side, with all geometric
constraints. These families cover all the sites between them,
and there is no edge between their exclusive parts. The family
is ray-critical by [056x](../base-types/056x-twelve-through-thirty.md)
since deleting any ray removes at least one basis. By
[054d](../small-cuts/054d-balanced-three-ray-cuts.md), |R| ≥ 4.
If the two families allow a common boundary string their
colourings glue, which is impossible.

Suppose the rank were below sixteen. By 082b §§2,4, R would
have binary label rank at most three, and four or five rays.
We consider all possibilities.

* If R has five rays they include two full bases sharing a
  ray x, so consist of these bases. On each side one can
  select x by [051e](../connectivity/051e-integer-forced-zero.md),
  forcing the other four zeros.
* If R consists of a basis and a ray y, give y zero. On
  each side at least two of the three basis choices occur
  with this value. Otherwise one could forbid two zeros by
  prescribing zero on y and on the only possible choice,
  contrary to [051c](../connectivity/051c-sharp-two-zeros.md).
  Two subsets of size at least two in a triple intersect.
* Otherwise the four rays contain no basis. Their labels
  have a dependence and no proper subset can have one. By
  082b §4 the four rays are the mates in two bases meeting
  at some x. All four are coplanar in the plane normal to x.
  They can simultaneously be given zero on either side by
  [053](../plane-types/053-coplanar-clauses.md).

Each case gives the forbidden common boundary string.

## 2. A contribution to the Gaussian average

Choose any Euclidean positions p_F for the sites. For a fixed
vector g let lₓ,uₓ be the smallest and largest projections
g·p_F at sites of ray x. Use ascending order statistics, with
repetition, starting at index one. A threshold t puts at most
eighteen rays on each side when

    u_(n−18) ≤ t < l_(19).

Indeed at least n−18 rays then have all their sites at or below
t and at most eighteen rays have any such site. Thus the price
in [082b §3](082b-the-code-of-unselected-rays.md) satisfies

    H ≥ 4 · √(2π)/2 · E_g [l_(19) − u_(n−18)]₊.

This is only the contribution of the indicated cuts. Its right
side can be zero if the site ranges overlap too much. An order
bound from this approach would also need control of the cuts
on which one side uses many rays, or a choice of positions
creating a useful interval. The rank theorem in §1 makes no
use of the external price formula.
