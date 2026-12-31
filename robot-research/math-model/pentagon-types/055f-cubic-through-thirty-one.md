# Three cubic private rays in a base require at least 32 rays

**Theorem, computer-assisted.** In an uncolourable family of at
most 31 distinct real rays with exactly eleven geometric bases,
every basis consisting of three private rays has a member of degree
at least four. Require all perpendicular pairs and all geometric
bases. Thus the results of [055e §3](055e-separated-targets.md)
also hold through order 31.

This extends [055d](055d-three-forced-winners.md) by one ray.
The new step uses the seven-frame obstruction of
[057e](../frame-cliques/057e-seven-dense-frames.md) twice, leaving
different pairs of bases intact.

## 1. Cost of a missing contact

Assume a private base has three rays of degree at most three.
Delete it as in 055d. By that result only n = 28 covered rays
of B remain to consider, with ten bases and w = 2 centres.
The three forced winners satisfy (1) of 055d by **057e**, which
requires at least 29 covered rays to force a pair at absolute
overlap at most 1/3.

Keep the cost S of 055d §4 and write U for the number of disjoint
base pairs without a contact. Retain the term in U there. With
w = 2 the needed bound is

    Σ_centres S ≥ 338410 + 73990 U.                                (1)

Indeed the left side in (4) of 055d is unchanged and the required
amount is 826690 − 488280 + (2·44920 − 15850)U. All estimates
in that argument remain valid at w = 2, including the allowance
of 17160 per centre with k ≤ 2.

## 2. Two sharing pairs

The hypothesis on external triangles in 057e holds automatically.
Three disjoint bases contributing a ray each to another triple
would require three centres.

If the two centres share a base they both have type 10, each
costing at most 216910. Therefore U ≤ 1 by (1). Discard their
common base and one endpoint of the missing contact if necessary.
At least eight pairwise disjoint bases remain, all in mutual
contact. Even seven are impossible by 057e.

Otherwise the centres both have type 00, each costing at most
265440. Thus U ≤ 2. If U ≤ 1, discard one base through each centre
and one endpoint of the missing contact if necessary. At least
seven disjoint bases remain in mutual contact, again impossible.

Suppose U = 2. Name the centres x and y. Discard one base through
x and one endpoint of each missing contact. At least seven bases
remain and only the pair through y can share a ray. Take any seven.
They must contain this pair, and y must itself give contacts to
three of the other five bases, by the precise pattern of 057e.
Each of these contacts uses an extra neighbour of y, since its
mates are private. The three neighbours are distinct because
the five bases are disjoint. Thus m(y) ≥ 3. Interchanging x and y
in the deletion gives m(x) ≥ 3.

For type 00 with m ≥ 3, the largest S is 218540, attained at
m = 3 and q = 0. Indeed the three possible values are

    542820 − 44920·9  + 80000 = 218540,
    575300 − 44920·10 + 80000 = 206100,
    627600 − 44920·12 + 80000 = 168560.

Twice 218540 is less than 338410 + 2·73990 = 486390. This
contradicts (1) and proves the theorem.
