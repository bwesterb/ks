# At least twelve geometric bases through thirty rays

**Theorem, computer-assisted.** Every finite uncolourable family of
at most thirty distinct real rays in dimension three has at least
**twelve geometric bases**. One may require just some of the pairs
and bases in the original problem. The count here is of **all**
orthogonal triples that are present geometrically.

For the number of required bases alone the general bound used here
remains [eleven](../frame-average/036-ten-bases-always-colour.md).
In particular, this argument does not exclude eleven required bases
in a family that contains further geometric bases.

## Proof and programme dependencies

Impose all geometric perpendicularities and all geometric bases.
Pass to an inclusion-minimal uncolourable subset, still imposing
all geometric constraints on the subset. Each remaining ray lies
in a basis, since a ray lying in none could be restored at zero.
It suffices to find twelve bases in this subset.

By [036](../frame-average/036-ten-bases-always-colour.md), a
counterexample would have exactly eleven. The cases through 28
are excluded by [056p](056p-eleven-bases-through-twenty-eight.md).
That proof counts contacts on eleven bases without a prior lower
bound on the number of rays. The seven cases on 29 covered rays
are collected and completed in
[056j](056j-last-eleven-base-pattern.md).

This leaves 30 rays covered by eleven bases. No ray can occur in
three bases by [027c](../zero-arcs/027c-nine-required.md). In fact
one could select such a ray and meet the at most eight remaining
bases while avoiding its neighbours. Counting occurrences, exactly
three rays occur twice. Join two of these three when they share
a basis. A triangle must be a single basis by uniqueness of the
common normal. This gives the entire list.

| Shared pairs | Form | Exclusion |
|---:|---|---|
| 3 | One basis of repeated rays | [056f](056f-thirty-rays-eleven-bases.md) |
| 2 | Path | [056k](056k-thirty-ray-path.md) |
| 1 | Edge and isolated ray | [056l](056l-one-centre-pair.md) |
| 0 | Three separate pairs of bases | [056m](056m-three-separate-bowties.md) |

This proves the claim. In particular searches on 29 and 30 rays
that list all geometric bases can omit the entire eleven-base
case. The deduction does not apply to a partial list before
unlisted triples have been excluded.

## Rechecking the last three rows

The component notes give the reductions, search code, tables of
counts and earlier inputs. Run here with assertions enabled and a
C++ compiler.

    python3 -B thirty.py
    python3 -B edge.py
    python3 -B three.py

The second complete run of these three programs closed the same
37, 198 and 1,250 forms in 108,795,799, 14,919,851 and 69,560,784
nodes respectively. Each search starts by removing a suitable
basis, leaving at most eighteen interior rays in its coordinate
frame. These are counts of nodes in three different searches,
not counts of orthogonality graphs.
