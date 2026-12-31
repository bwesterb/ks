# A hexagon permits just one right angle between opposite third slots

Let r₀,…,r₅ be distinct real rays with successive rays
perpendicular, cyclically. Write hᵢ for the third slot in the
frame on rᵢ,rᵢ₊₁. The hᵢ need not belong to the system.

**At most one of the three opposite pairs hᵢ,hᵢ₊₃ can be
perpendicular.** The proof is quantitative. Use c for squared
cosine and put

    aᵢ = c(rᵢ,rᵢ₊₂),     dᵢ = c(rᵢ,rᵢ₊₃),     bᵢ = c(hᵢ,hᵢ₊₃).

Then at all six starting points

    bᵢ + bᵢ₊₁ = dᵢ + dᵢ₊₂ + aᵢ₊₁ aᵢ₊₂ + aᵢ₊₄ aᵢ₊₅.              (1)

Both d terms are strictly positive. In particular a pair of
small b values forces both indicated pairs of opposite pivots
to have small squared cosines too.

## Proof

In the transition between frames i and i+3 the table of squared
cosines has all row and column sums one. Its top left two by two
block has sum 1+bᵢ by removing the row and column of the third
slots. Therefore

    1+bᵢ = dᵢ + dᵢ₊₁ + aᵢ₊₁ + aᵢ₊₄.

Add the analogous equation at the next index. By expansion
in the two middle rays of an orthogonal path of three steps,

    dᵢ₊₁ = (1−aᵢ₊₁)(1−aᵢ₊₂) = (1−aᵢ₊₄)(1−aᵢ₊₅).

Substitute one copy of each expression to get (1). The same
path formula gives dᵢ > 0 since aᵢ < 1 by distinctness.
This proves the assertion.

## Consequences for a graph search

If the six third slots are also distinct and new, the twelve
rays have **at most one extra edge** besides the six prescribed
bases, and it must join opposite third slots.

Indeed hᵢ cannot touch rᵢ₋₁ or rᵢ₊₂ by uniqueness of the common
perpendicular with the shared pivot. A contact with either
remaining pivot gives a four-cycle. Neighbouring third slots
are in the plane of a common pivot, where perpendicularity
would make one the other's existing mate. Third slots at
distance two would give a four-cycle if perpendicular. This
leaves exactly the test of (1). The graph condition can be
used even if not all six completions have been added.

One extra edge really can occur. It gives the eight-ray
[Clifton gadget](../yu-oh/016-virtual-cliques.md) with the
two remaining pivots as terminals. To see the correspondence
for h₀ perpendicular to h₃, the two bases in the gadget are
the frames 0,3 and the terminals are r₂,r₅. Their absolute
overlap is at most 1/3. Conversely take

    r₀=(1,−1,0)   r₁=(1,1,0)     r₂=(1,−1,−1)
    r₃=(1,0,1)    r₄=(1,0,−1)    r₅=(1,1,1).

Then h₀ and h₃ are the third and second axes. The other four
completions are obtained by cross products and are distinct
from these and from all the pivots.
