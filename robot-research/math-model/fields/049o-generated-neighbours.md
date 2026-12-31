# Which neighbours can reach the sole unsupported ray

Use P and its twelve colourings from
[049m](049m-dominating-nineteen.md). Consider a set of at most
31 distinct real rays containing P, with all perpendicularities
and geometric bases imposed. A support of an outside ray is
a neighbour in P. Assume exactly one outside ray x has no
support. Write F for a basis of three supported outsiders.

**Theorem, computer-assisted.** If the set is uncolourable,
then every neighbour w of x satisfies all of the following.

1. It has exactly one support.
2. It has no doubly supported neighbour.
3. If it lies in an F, then its ray is irrational, and x,w
   are in no common basis.

In particular no F can meet a basis through x. In the graph on
supported outsiders, each connected component that contains an
F meeting a neighbour of x has **no** doubly supported ray.
Indeed rationality propagates along each edge joining supported
outsiders. Each endpoint is the common perpendicular of the other
endpoint and one support of its own.

**Quantitative form.** With r outside rays and s of the twelve
P-colourings extending, if any of conditions 1–3 fails, then

    2r + 3s > 24.                                               (1)

Here a rational ray means one with a rational representative in
the coordinates of P. These coordinates are forced up to an
orthogonal map by [049k](049k-deleting-two.md). The theorem
does not impose a field hypothesis.

## 1. Generating x

If x occurs in no basis remove it and apply 049m. All colourings of
the remainder extend with x zero. Hence assume at least one basis
through x. Its other two slots must be supported outsiders.

For a violation of the theorem we can list a small set of positions
including w. For condition 1 just take w, among the 44 common
perpendiculars of 049m. For condition 2 take a doubly supported
neighbour u of w and put w at the common perpendicular of u and
its own support. For condition 3 take the whole F from the list of
150 bases in 049m. The positions in this list are rational or
belong to one real quadratic field.

* If x,w have a basis mate y, choose any support p of y. Then
  y is parallel to w × p, and x to w × y. This determines all
  positions, including when w is irrational.
* If x,w have no common basis, the violations under consideration
  all give a rational w. Choose a basis x,y,z and supports p,q
  of y,z. Use (2) of 049m with the three rational anchors w,p,q.
  They are distinct and pairwise nonperpendicular. Indeed a shared
  anchor would be the third basis ray, and perpendicular anchors
  would give a square. So the same quadratic equation works.
  Since the anchors are unordered between y and z, one order of
  p,q suffices.

Keep only unsupported x and form a prefix by adjoining this
basis through x to the listed positions. Take a least image
under quarter-turns preserving P, and remove prefixes containing
a smaller prefix up to rotation. Each retained prefix is completely
specified. Its rays are rational or lie in a known real quadratic
field ℚ(√d). Use d = 1 for the rational case. For a known x
the possible further bases through it are finite. Each mate is
x × p for some p in P, up to scale. Keep perpendicular pairs
among these mates outside P.

## 2. Completing the prefix

Search the rational and d parts together. An outsider in any other
quadratic part cannot touch these outsiders. For a rational ray in
the joint part and an irrational outsider in another field, this
follows by the latter's unique rational neighbour, its support.
For two irrational rays use linear independence as in 049m §2.
For each separate field containing an F, its contribution ℓ to
the loss of P-colourings satisfies 3ℓ ≤ 2r′ where r′ counts the
outsiders in that field. Use (3) of 049m. Removing these parts
preserves a violation of (1). Every remaining F belongs to the
joint part. We need no field restriction on the other supported
outsiders beyond this condition.

Starting from the prefix, build the known set K as in 049m, including

* P and all remaining outside bases, either F or bases through x,
* a maximal disjoint family of the double pairs G outside this set.

For each P-colouring enumerate all its extensions to K. In addition
to choosing one ray per unmet basis, allow all independent choices
at prefix rays which occur in no basis of K and avoid the chosen
rays. These rays may be needed later by the mixed bases of a
completion.

At least three rays outside P have known positions. Thus at most
nine positions remain, with at most four mutually disjoint pairs
in the terminology of 049m §3. Every remaining requirement beyond
perpendicularities involves a pole in P. Use exactly the singleton
and propagation options of that section, starting at **all**
selected rays including those of P. All options lie in the same
field as K. Charge two per distinct outsider and three per
surviving P-colouring, to test for a total of at most 24 as in
049m §5. It is enough to find no branch within the budget.
No initial option as in 049m §4 is necessary.

## 3. Verification

With assertions enabled, run `python3 -B ck_uncovered.py`
here. The [driver](ck_uncovered.py) uses the generators and
search of 049m. Its `--source` option prints the adapted C++
source. The build checks signed overflow.

| Outside positions in prefix | Rational | Quadratic |
|---:|---:|---:|
| 3 | 83 | 0 |
| 4 | 1,180 | 582 |
| 5 | 1,202 | 7,958 |
| 6 | 93 | 796 |

From these 11,894 prefixes the program tests 43,926,601 starting sets
in 113,394,298 search nodes. There are no leaves within the budget.
