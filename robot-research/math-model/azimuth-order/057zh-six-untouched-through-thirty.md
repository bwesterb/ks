# Every plane misses at least six bases through order thirty

**Theorem, computer-assisted.** Let at most thirty distinct real rays
in dimension three form an uncolourable family. Count all geometric
bases. For **every** direction X, at least six bases have all three
rays nonorthogonal to X. The direction may be external to the family.

Thus a plane through the origin can meet at most T−6 of the T bases.
One can start with partial lists of perpendicularities and bases,
then impose them all for the count. The theorem concerns the
geometric bases. There is no criticality assumption.

## 1. The remaining multiplicities

Call a basis untouched at X if none of its members is perpendicular
to X. This also excludes every basis through X. The earlier
[057zg](057zg-two-ray-multiplicities.md) covers an external X and
multiplicities one and two. It gives the reduction for the present
theorem. The derivation there of the pair bound is independent of
the new cases.

Indeed, pass to an inclusion-minimal uncolourable subset, taking
all geometric constraints. Untouched bases can only be lost. In
that family X, if present, has at most eleven neighbours by
[030c](../active-extension/030c-eighteen-nonorthogonal.md).
Each of its bases uses two different ones. Thus its multiplicity
q is at most five. By
[024d](../single-centre/024d-five-untouched.md) at least five
bases are untouched. It remains to rule out exactly five with
q in {3,4,5}.

Apply 057zg §§1–5 with these q. Use the same group sizes and gaps,
including paired groups of weight zero or one, the same choices of
sides and the same compulsory paths from
[051n §4](../connectivity/051n-winding-number.md). The number p
counts repeated rays among the fifteen untouched occurrences.
As before p ≤ 2. At these multiplicities there are already at
least six paired horizontals, so the lower bound on their total
number with unpaired horizontals when p = 2 holds automatically.

At q = 3 the [first checker](more_sweep.cpp) shortens the search
by fixing compulsory contacts before constructing the selections.
Among the initial rows for the paths and the required extra
neighbours, any row with one available edge forces it. Insert the
edge, check the signs for walks of length three as during ordinary
branching and discard impossible edges. Delete hit rows, reject
an empty row of available edges and repeat to stability. Each
insertion is necessary in every completion. The subsequent
selection search can keep all those edges, skipping selections
they already block. The [last checker](more_intervals.cpp)
retains the depth-one interval test used in 057zg.

## 2. Reproduction

Run in this directory with assertions enabled.

```sh
g++ -std=c++17 -O3 -march=native more_sweep.cpp -o /tmp/ks-more
g++ -std=c++17 -O3 -march=native more_intervals.cpp -o /tmp/ks-more-iv
python3 -B more_orders.py > /tmp/ks-more.orders
for q in 3 4 5
do
    /tmp/ks-more "$q" < /tmp/ks-more.orders > /tmp/ks-more.left
    /tmp/ks-more-iv < /tmp/ks-more.left
done
```

| q | Order records | Forms with p = 0 | p = 1 | p = 2 | To last checker | Interval leaves | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 58723 | 200828818 | 77652875 | 12826332 | 47304 | 263846 | 0 |
| 4 | 89233 | 124145914 | 44725660 | 3797248 | 479 | 969 | 0 |
| 5 | 50596 | 8739237 | 2367448 | 38818 | 0 | 0 | 0 |

The counts at q = 4,5 include the correction in
[review 009](../../for-math-model/009-three-mistakes-in-the-searches.md).
During the paired choices a side with both anchors already
present can add one basis without adding a ray. Thus the bound
on t+30−n must wait until the paired choices are complete.
The later single choices cannot increase that quantity.

For q = 3 the table sums 32 parts. The command
`/tmp/ks-more 3 i 32` with integer i from 0 through 31 checks the
order records at that multiplicity whose index starting at zero
is congruent to i modulo 32. The programs read all order records
in every invocation. No remaining form survives.

## 3. Restrictions at seven disjoint bases

At a member x of the family let r(x) count its bases. Its mates are
the other rays in those bases. Its extra neighbours are the other
rays perpendicular to it. Write

    k(x) = Σ over mates y of (r(y)−1) + Σ over extra neighbours y of r(y).

The theorem says **r(x)+k(x) ≤ T−6**. Each basis missing x but
meeting its perpendicular plane contributes once since two of its
members there would force x to complete the basis. In a search
on geometric incidence patterns this improves the earlier local
limit T−5 without any multiplicity exception.

Take an orthogonal frame. Of the bases disjoint from its three
axes call a basis a side of label i when it contains a member
perpendicular to axis i. It cannot have two labels. Indeed two
non-axis rays from different coordinate planes have a single
common nonzero coordinate and cannot be perpendicular. For each
axis i, the bases untouched at it are precisely the disjoint bases
other than the sides of label i. Thus if L bases are disjoint,
each label has at most L−6 sides, also for a frame with absent
axes.

In particular, at the lower limit L = 7 of
[056e](../base-types/056e-seven-through-thirty.md), **each label
has at most one side** and at least four bases consist of three
rays with no vanishing coordinate. For an essential frame basis
every label occurs by
[056d §1](../base-types/056d-essential-basis-at-six.md). It
therefore has exactly one side of each label and four interior
triples. This applies when the frame basis has a private ray in
a ray-critical family, since deleting that ray deletes just this
basis requirement.

For example, in a ray-critical family of order at most thirty,
suppose x,y are perpendicular and r(x)+r(y) = T−6. By 056e they
lie in a basis together with a private ray z. Exactly seven bases
avoid this frame. Thus

    k(x) = r(y),        k(y) = r(x),        k(z) = T−7.

In particular z has degree three and its unique extra neighbour
occurs in exactly one basis.
