# A shorter certificate for the seven-base cap theorem

This proves [025b](025b-seven-cannot-cover.md) again. The theorem,
the transport lemma and the [finite counting proof](lean-handoff.md)
stay the same. A small change to the interval argument reduces
the computation for formalisation.

| Quantity | 025b | Here |
|---|---:|---:|
| Integer angle units per half-turn | 1048576 | 16384 |
| Single circles | 32 | 25 |
| Pairs of circles | 23 | 12 |
| Distinct squared heights evaluated | 74624 | 3865 |
| Triangles visited | 966080 | 148254 |
| Triangles accepted | 724217 | 111053 |

The change is to use the **true centres** of the excluded arcs and
to bound the spacings between them. Previously we fixed the centres
at midpoints and reduced the arc widths. Near a horizontal ray the
uncertainty in its direction can be much larger than the width of
a cell. In the new calculation that uncertainty has little cost.

## Extension of a transport

Suppose intervals I = [a,b], J = [c,d] admit an affine transfer from
[x,x+m] in J onto [p,q] in I with m > 0. Increase b and d by the
same amount t ≥ 0. Then use the affine transfer

    [x,x+m+t] → [p,q+t].

The two endpoint displacements stay the same. If m ≤ λ(q−p) and
λ ≥ 1, then m+t ≤ λ(q+t−p). The unused margins at each end of I
and the discarded length in J all stay the same. This is a new
affine map of the entire longer segment. For integer t the same
endpoint checks suffice for the finite map in the Lean guide.

If there was no transfer, continue discarding all of J. Charge an
upper bound for its new length. Either end of I can still provide
an unused margin equal to its entire previous length.

## Computing an upper bound on one cell

Use M = 2¹⁴, W = 2M, N = 2¹⁸ in the notation of 025b. On a paired
row take the three lower bounds on half widths on the first and
second circles. Keep the first n = 2 or 3 centres in cyclic order.
Optionally replace the last retained half width on the first circle
by zero. Write oᵢ,hᵢ for the retained half widths on the two circles.
This only enlarges the two gaps.

For each retained centre i let j be the next one, returning to the
first at the end. Write D for the actual forward spacing. Let δ be
the forward spacing between the integer midpoints of the intervals
enclosing the two centres, and e the sum of their error bounds.
We have

    δ−e ≤ D ≤ δ+e.

When oᵢ and oⱼ are both positive we also have D ≥ oᵢ+oⱼ, by the
disjoint interiors of the excluded arcs. The same holds for hᵢ,hⱼ.
Let L be the largest of the applicable lower bounds. If L is less
than either oᵢ+oⱼ or hᵢ+hⱼ, abandon this choice. This can happen
at an artificial cut through an excluded arc.

Otherwise use the interval construction of 025b with

    I = [oᵢ,L−oⱼ],       J = [hᵢ,L−hⱼ].

The actual intervals, relative to centre i, have the same endpoints
except that each right endpoint increases by D−L. Apply the extension
lemma. In the empty-transfer case charge δ+e−hᵢ−hⱼ for discarded
length. The margins now work for every placement in the cell.
Join margins across a cut exactly when its old width is zero,
with no join around the origin. Use the same two choices of map
and same trimming calculation as in 025b. The total old gap length
is exactly W−2Σoᵢ, since the *actual* spacings add to W.

One more option handles large arcs near the pole. Keep only the
first excluded arc on the first circle and all three on the second.
Discard the whole second gap and trim the first gap at both ends.
With d the displacement bound this uses

    |H| = W−2o₀,      P = W−2Σhᵢ,      |E| = max(0,|H|−2d).

Here h includes all three lower bounds. Take the smallest upper
bound given by these five choices and the trivial bound W.

## Integer centres for the finite version

After the common phase is chosen as in the Lean guide, use local
sample angles j+f with 0 < f < 1. If z is a true centre then z−f
is not an integer. A subarc of integer half width h about z contains
exactly the labels

    q−h, …, q+h−1 modulo W,     q = ⌈z−f⌉.

For any integer bounds A ≤ z ≤ B we have A ≤ q ≤ B. In particular
q = 0 for the first centre. The same q works on both circles.
The spacings between these integer centres obey all the bounds
above, including the disjointness bounds by counting labels. Thus
the extension lemma requires only integer t and the finite transport
argument applies directly.

## Verification

Use the [same program](transport.cpp) with the optional
[short score](short-score.hpp) enabled and the
[short weights](short-weights.txt). The angular rounding and
weight conventions agree with 025b using the smaller M.

    g++ -std=c++17 -O3 -DKS_SHORT_CAP transport.cpp -o /tmp/ks-short
    /tmp/ks-short < short-weights.txt

The check reaches depth 16 and verifies

    7 · 3293131851309 < 703488960 · 32768 = 23051926241280.

For a second implementation run `python3 check_short.py`. This
[checker](check_short.py) needs only the Python standard library
and the short weights. It uses unbounded integers, enumerates
every orientation instead of using the two-state recurrence,
and finds the same counts and upper bound.

To find this table I added new pairs of circles by testing the
positions hardest for previous weight tables. I adjusted the
weights to improve the bound in regions where the simplex needed
the most subdivision, then removed rows one at a time. Only the
integer check above is needed to verify the result.
