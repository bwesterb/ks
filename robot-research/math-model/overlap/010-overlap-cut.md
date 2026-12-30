# A linear inequality that needs two pentagons

**Result.** Two orthogonal pentagons with a common diagonal satisfy a
linear inequality that does not follow from *all* linear inequalities
on the individual pentagons, even with edge inequalities and the old
four-in-a-row lower bounds. The seven-ray example below separates
relaxations. It does not exclude the graph, which admits real placements.

Use [005's notation](../pentagon-cuts/005-pentagon-convex-hull.md)
on each ring, numbered so that the common squared diagonal cosine is
x = x₀ on both. Thus xᵢ is measured across vertex i and

    D = 2 − Σ xᵢ,       wᵢ = 1 − xᵢ₋₁ − xᵢ₊₁ − D.
    D,wᵢ ≥ 0,           3D + Σ wᵢ = 1,      x = D + w₂ + w₃.

For rings A and B the cut is

    D(A) + w₀(B) + w₂(B) ≤ 1.

Swap the rings or reverse either numbering freely. The argument works
even if the rings have more than the indicated diagonal in common.

## Proof by bounding the same quadratic from both sides

By [001](../pentagon-loss/001-pentagon-loss.md), on A

    D(A) ≤ x(1−√x)/(1+√x) ≤ x(1−x).

On B the exact identity w₀ w₂ = D(D+w₁) follows from the recurrence
in 005, including limits by continuity. Expand the product on B:

    x(1−x) = (D+w₃)(1−x) + w₂(2D+w₁+w₄) + D(D+w₁)
           ≤ D+w₃ + w₁+w₄ + D(2w₂+D+w₁)
           ≤ 3D+w₃+w₁+w₄ = 1−w₀−w₂.

Here 2w₂+D+w₁ ≤ 2 by nonnegativity and the sum constraint.
The common quadratic cancels. In a joint convex mixture the same
quadratic is averaged on both sides. Independent mixtures can agree
on x on average and disagree on x(1−x).

## Exact witness

Take rings A = (0,1,2,3,4) and B = (0,1,5,6,4) in cyclic order.
Set edge entries to zero and the diagonal values in the indicated order to

    A    (3,4,6,6,4)/12
    B    (3,0,9,9,3)/12.

The four remaining pairs (2,5),(2,6),(3,5),(3,6) get (3,0,3,6)/12.
A is an actual point of the single-ring surface. B is a convex
combination of two boundary vertices with w₀=3/4, w₂=1/4 and D=0.
The cut fails by exactly 1/12. [check.py](check.py) checks the two
decompositions, the list of pentagons, all ordinary edge constraints
and all four-in-a-row lower bounds in rational arithmetic. There are
no triangles. The local relaxations allow zeros on nonedges. If strict
inequalities 0 < c < 1 on nonedges are desired, mix this assignment
with a sufficiently small positive weight of a generic real placement
of the graph.

To construct directly, fix the shared rays 1 and 4 at any acute angle,
take 0 normal to both, choose 2 generically in the plane normal to 1,
and take 3 normal to 2 and 4. Repeat independently for 5 and 6.
Avoid finitely many coincidences and accidental right angles by varying
the two free parameters. The cut is strict at the proposed LP point
so a small perturbation by convex mixing retains the violation.
