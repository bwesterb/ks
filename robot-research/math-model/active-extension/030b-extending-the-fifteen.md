# A KS set needs five more active rays outside a 53-ray closure

**Theorem.** Suppose a finite real or complex KS set contains a ray v
and the fifteen active rays of [028](../active-rays/028-fifteen-active-rays.md)
with state v. Define the finite closure below. Then **at least five
active rays are outside that closure**. In particular at least twenty
other rays must be nonorthogonal to v and deg(v) ≤ n − 21.

This is conditional on containing the pointed configuration. It does
not require a particular list of bases away from it. One may impose
every orthogonal pair and every orthogonal triple, since this only
makes colouring harder. The proof uses the short finite tests in
[closure.py](closure.py) followed by cases on at most four rays. The
15-ray example is given by exact coordinates, so after identifying
it the argument requires no graph enumeration or interval arithmetic.

## Closing the old rays

Call every ray perpendicular to v horizontal. All other rays except
v itself are active. By [028b](../active-audit/028b-context-search-and-rigidity.md#geometric-rigidity)
use the real representatives of [set20](../../experiments/minimal/set20.json)
even in the complex case. It is safe to adjoin auxiliary rays, since
a colouring restricts to any subset.

Start with the fifteen active rays. For any orthogonal pair among them
adjoin its common perpendicular if active. For each active ray x adjoin
the line of the projection of v onto the perpendicular plane of x.
Repeat both operations until stable. The successive sizes are
15, 23, 25 and 26. For every active x now adjoin the horizontal
perpendicular h(x) common to x and v, and its orthogonal mate in the
horizontal plane. Together these give 26 horizontal rays. Write R for
the resulting 52 old rays other than v. Every orthogonal pair in
R ∪ {v} has its third ray there. The code checks this directly.

Consider all colourings of this 53-ray set having v = 0. For i in R let
O(i) be the subfamily selecting i. If x is active outside R, let L(x)
be the subfamily avoiding **all** old neighbours of x in R. The set B
of outside active rays having at least two such neighbours is finite.
Two distinct old rays determine a unique common perpendicular even
over ℂ, and here it has a real representative. Thus B is obtained by
the cross products of pairs in R.

## Four finite facts

Run `python3 -B closure.py` from this folder. All computations use
integer arithmetic modulo t⁴ + 2t² − 1 as in 028. The program
enumerates 848 colourings, computes the 692 rays in B and checks the
following statements by intersections of bit sets of colourings.

1. For each i in R, both O(i) and its complement are nonempty.
2. L(x) is nonempty for every x in B. Together with fact 1 this
   holds for every outside active x, including complex x with
   fewer than two old neighbours.
3. Suppose i,j are distinct old rays, x,y belong to B, and
   i ⟂ x ⟂ y ⟂ j. If x is not perpendicular to j and y is not
   perpendicular to i, at least one of L(x) ∩ O(j) and L(y) ∩ O(i)
   is nonempty.
4. There are 27 bases with one ray in R and two in B. Given two
   such bases (i,x,y) and (j,z,w), with i,j in R, one can select
   both old rays, or select i while allowing z or w, or select j
   while allowing x or y. Here allowing x means membership in L(x).

For fact 3 the code takes each i,j and forms the potential exceptions
on each side independently. No pair between the two lists is
orthogonal. This saves enumerating geometric parameters.

## What remains to colour

Adjoin any additional horizontal mates needed so that all horizontal
rays occur in orthogonal pairs. In particular include h(x) and its
mate for each new active ray x. This is a finite enlargement. Call
the active rays outside R new. Suppose there are at most four.

A base through v just requires choosing one endpoint of a horizontal
pair. A base avoiding v contains at most one horizontal ray. If it
has no new ray, it is old by closure, since its two active rays
determine the third. It cannot have exactly one new ray either.
Two old active rays would complete inside R, and an old active ray
together with a horizontal perpendicular necessarily uses its
already included h and projected mate.

It suffices below to choose at most one new ray x, use an old
colouring in L(x) if we do, and specify at most two further horizontal
choices outside R. As long as these choices are independent and
perpendicular to no selected new ray, the horizontal pairs left over
are easy. Horizontal mates of old rays are already old, so outside R
no horizontal conflicts with a chosen old ray. A single chosen x
forbids only h(x). Complete each remaining pair avoiding it.

If three new rays form a base, a fourth is perpendicular to at most
one of them. Otherwise it would equal the third. Every other base
involving new rays must use that fourth ray and one of the three,
since two members of the triple already have their unique completion.
Choose their common member if there is another such base, and any
member otherwise. Fact 2 finishes the colouring.

Without a new triple, draw an edge for each base containing two new
rays, labelled by the third ray. This label is old or is a horizontal
outside R. The graph on the new rays has no triangle or square.
If the edges have a common vertex, choose it and use fact 2.
If there are no edges, any old colouring works. There are just two
remaining shapes.

### Two disjoint edges

Write the bases as (i,x,y) and (j,z,w), where i,j are the labels.
If one label is horizontal outside R, choose both labels, using fact
1 if the other is old. The only possible conflict is when both are
horizontal outside R and perpendicular to one another. In that case
choose x and j. The only horizontal forbidden by x is i. Use fact 2.

Suppose both labels are old. Use O(i) ∩ O(j) if possible. Otherwise,
if x lies outside B, its only neighbour in R is i. Any colouring
in O(j) therefore allows x. Choose x and j. The same applies to
any endpoint outside B. With all four endpoints in B, fact 4 gives
exactly the choices needed.

### A path of length three

Write the bases as (i,a,x), (k,x,y), (j,y,b). We have x not
perpendicular to j, since otherwise x would be the common perpendicular
of y and j, namely b. Likewise y is not perpendicular to i. This
also shows i and j are distinct.

If i is horizontal outside R, choose i and y, using fact 2. Similarly
for j. Hence take i,j old. If x,y are in B, use fact 3 to choose x
and j, or y and i.

Finally suppose x is outside B. Its only old neighbour is i, so k
is horizontal outside R. If both i and j can be selected in an old
colouring, do so and also choose k. Otherwise take a colouring in
O(j) and choose x. The case of y outside B is symmetric.

In every case all bases are hit by an independent set with v = 0.
This proves the claim.
