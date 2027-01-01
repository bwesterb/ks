# Five horizontal rays at order 24

**Update.** [051t](051t-four-and-five-horizontal.md) completes
the order-18 input below. The conclusions now hold without
the pending computation assumption.

**Conditional result.** Assume the order-18 context enumeration
passes the tests of [051g](051g-low-degree-mates.md)
and this note. Then in a system of
24 real rays forcing u to one, **every neighbour of u has degree at
most four**, and some mate in a base through u has degree exactly
four. Every neighbour has degree at least three. In particular
the largest number of outside contacts per mate in the reduction
of 051g is two.

All checks here pass on the 57 order-17 graphs and a preliminary
list of 478 order-18 graphs. The order-18 list is incomplete, so
the result is conditional.

## Reduction

Impose all geometric constraints. By the conditional part of
051g, all proper subsystems permit every prescribed zero. Thus
each ray other than u belongs to a base. Otherwise give it zero
after deletion. It also has degree at least three, since a
degree-two ray in a base can always be restored from its two
mates. Some mate of u has degree at least four by the verified
part of 051g. It remains to rule out a degree-five neighbour v
of u, as larger degrees are already impossible by
[037](../prescribed/037-horizontal-choice.md).

Trying v = 1 gives a contradiction on the 18 active rays.
The five rays of H = N(v) have one or two perpendicular pairs
since v belongs to a base. Keep a smallest contradictory active
subset, using only pairs whose completion is in H. At size
15 the pointed example of 051e is present, impossible by
[051h](051h-five-more-rays.md). At 16 one needs five pairwise
nonorthogonal labels by
[053b](../plane-types/053b-five-coplanar-rays.md), again impossible.
Smaller sizes are excluded by 028.

For sizes 17 and 18, assign the retained pairs of the corresponding
context graphs to five horizontal labels, as in 051g. At least
three labels are required by the same two-terminal argument
there. There is no need to identify the label of u in advance.
For each graph surviving depth one, add the final active ray if
necessary by enumerating a base containing it, again as in 051g.
Apply the depth-one test once more.

## Additional edges

The [checker](five_horizontal.py) tries optional edges individually
as in 051g. This includes every possible missing edge of the
actual graph outside the fixed horizontal matching and the
incidences of the pole. Depth one suffices for this step.

At each search node add all remaining optional edges together and
test for each of the five horizontal labels whether some colouring
with v zero gives that label zero. Every such colouring survives
deletion of optional edges. When this fails, branch on whether
one of the optional edges is present or absent. In the present
branch discard options that would now create a square or a missing
triangle on the original minimum active subset. These branches
cover the possibilities even if many optional edges cannot hold
simultaneously. When there are no options left and the colour
test still fails, require the depth-34 interval filter to refute
the graph.

| Initial active count | Pairs in H | Assignments | After depth one | Extra-edge tests | Options | Nodes | Final interval exclusions |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 17 | 1 | 1,173 | 73 | 9,384 | 1,094 | 1,915 | 2 |
| 17 | 2 | 719 | 12 | 973 | 28 | 33 | 0 |
| 18, preliminary | 1 | 14,062 | 686 | 18,276 | 1,663 | 1,924 | 4 |
| 18, preliminary | 2 | 6,899 | 43 | 1,297 | 46 | 43 | 0 |

For 17 the two rows have 1,636 and 259 choices of the last base,
of which 353 and 33 reach the optional edges. Every graph either
admits the required colourings or is refuted geometrically. In
particular, among these cases even an unpaired u in H could
receive zero.

## Reproduction

After the low-degree test of 051g, use the same order-17 and
order-18 logs as there. The command also runs the tests in
`four_horizontal.py`.

    python3 -B five_horizontal.py --seventeen /tmp/ks-ctx17 \
        --eighteen /tmp/ks-ctx18-{04,5,6,7,8,9}

For an interim test the function `verify(exe,order17,order18)`
accepts the interval executable and the two lists of graph masks
after the initial depth-34 tests. An interim success cannot certify
the missing part of the list.
