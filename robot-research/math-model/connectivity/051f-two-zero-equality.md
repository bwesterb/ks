# Uniqueness at the two-zero threshold

**Theorem, computer-assisted.** Every system of 20 real rays forbidding 00
on two specified rays is congruent, including the marked pair, to
the example of 051c. Its full geometric constraint graph therefore
has a unique forbidden 00 pair. The common perpendicular of that
pair is perpendicular to a third ray of the system.

The 20-ray threshold is proved in
[051c](051c-sharp-two-zeros.md). The finite verification is
completed in [056bi](../base-types/056bi-two-zero-cost.md),
using the two actual terminals to restrict the order-18
context search. Every one of the eleven basis requirements
and five extra perpendicular pairs is necessary.

## An 18-variable test

Let the specified pair be h and k and let v be their common
perpendicular. Then v is absent. Indeed, the lower-bound argument
of 051c excludes a contradiction whenever the total of the active
and horizontal rays is at most 19, with or without v.

Set h = k = 0. Keep **all 18** remaining rays as variables,
including any other rays perpendicular to v. Each base consists
of three variables or two variables and a terminal h or k.
In the latter case its two variables form a pair context with
normal that terminal. Each such pair spans v. Neither endpoint
can be perpendicular to v, since then its partner would be v.
Thus the pair contexts form a matching. No variable can be
perpendicular to both members of such a pair, since their common
perpendicular is a terminal.

As in [028b](../active-audit/028b-context-search-and-rigidity.md),
retain all variable triangles, delete unnecessary pair contexts
and then delete unnecessary orthogonalities outside the retained
contexts. Each variable is still necessary by 051c. A deletion
would otherwise leave a forbidden 00 on at most 19 rays. Both
terminals must still occur as normals, since retaining just one
would force a one on at most 19 rays, contrary to
[037b](../prescribed/037b-forced-one.md).

This pattern is covered by the order-18 context search of 028b.
The detail about keeping horizontal variables matters. The search
uses strict comparisons of projections only on endpoints of the
retained pairs, all of which are nonorthogonal to v as proved
above. The graph generation and minimality tests require just
the triangle list, matching, absence of squares, and the specified
deletion properties. The interval tests require only the imposed
edges, so they also allow extra right angles with v. In particular
one must retain the raw search survivors **before** any later
filter assuming each variable has nonzero inner product with v.

Assign the pair contexts to two nonempty groups, up to swapping
the groups. For each pair xy use the union N(x) ∪ N(y) in the
variable graph. Within either group these unions must be disjoint.
Indeed they include their two endpoints. An intersection would
give an edge or a common neighbour between different pairs in the
same plane. The edge is impossible by uniqueness of the partner
in that plane. A common neighbour is impossible since the normal
is already the common perpendicular.

For each assignment add the two terminals, perpendicular to the
endpoints in their respective groups. Leave any further relations
unspecified. Test the resulting graph at interval depth one.
By 056bi the search splits at four retained pair contexts.
For at most four, 6,024 assignments give just one survivor.
For more, the two-terminal capacity test and the interval
test rule out all cases. The surviving graph agrees with
the example of 051c. The checker uses a graph isomorphism
with an extra marked vertex attached just to the terminals, so
that the unordered pair is preserved.

## Why this graph is rigid

Take the labels of 051c. Use rays 0, 2 and 4 as the coordinate
axes in that order. By rescaling and orienting the axes write

    7 = (0,1,a),        9 = (1,0,b),          a,b > 0.

The following coordinates result from taking common perpendiculars.

    6 = (0,−a,1)        8 = (−b,0,1)        14 = (b,a,−1)
    19 = (a,−b,0)       5 = (b,a,0)
    10 = (−a,b,ab)      11 = (−a,b,−ab)

Here 19 uses its contacts with 4 and 14. From 10 perpendicular
to 11 we obtain a²+b² = a²b². Also

    16 = (−ab,1+b²,a)     1 = (0,−a,1+b²)
    13 = (−b,−a(1+b²),−b²).

From 1 perpendicular to 13 we obtain (1+b²)(a²−b²) = 0.
Consequently a = b = √2. Rays 15, 3, 12, 17 and 18 are now
fixed by taking common perpendiculars of (7,14), (2,15),
(6,10), (0,1) and (2,3) respectively. This is the exact
configuration of 051c, so even omitted geometric contacts are
determined. Its common perpendicular of 17 and 18 is perpendicular
to 19. Rays 17 and 18 are its only vertices of degree two,
so a second forbidden 00 pair could not be the marked pair in
another copy of this same graph. The coordinate argument is
unconditional.

## Verification

Run the commands of [056bi §5](../base-types/056bi-two-zero-cost.md).
For the portion with at most four pairs, its checker uses the
function `two_labels` in
[four_horizontal.py](four_horizontal.py). Its input consists
of the retained order-18 graphs with a formal horizontal normal
per pair and the state last. The target graph uses the integer
coordinates from [051e](051e-integer-forced-zero.md), related
to 051c by an explicit similarity.
