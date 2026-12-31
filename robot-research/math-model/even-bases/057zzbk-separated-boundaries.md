# Five or six separated odd rays force a tetrahedron

Let a list of distinct orthogonal triples use at most eighteen
distinct real rays in dimension three. Its **boundary** consists
of the rays of odd multiplicity. Call it **separated** when no
listed basis contains two boundary rays and no two boundary rays
have a common mate in listed bases.

**Theorem.** A separated boundary of size at least five has
one of only two possible incidence patterns, up to relabelling.

| Boundary size | Used rays | Listed bases | Graph on bases |
|---:|---:|---:|:---|
| 5 | 16 | 9 | Subdivide five edges of the tetrahedron once |
| 6 | 18 | 10 | Subdivide all six edges once |

Both occur with integer coordinates. The five-ray case has
exactly **two free positive parameters**, with the diagonal
omitted. On its sixteen rays there is at most one extra
perpendicular pair. Its five boundary rays admit every singleton
choice, even with that extra constraint imposed.

**Reduction for a general boundary of size five.** On at most
eighteen rays the following operations always reduce a witness
to size at most four or to the sixteen-ray configuration above.

1. Delete a listed basis containing at least two boundary rays.
   This decreases the boundary size.
2. If a,b on the boundary have a common listed mate x, delete
   the bases (a,x,c) and (b,x,d). Assuming step 1 unavailable,
   this replaces a,b by c,d, their quarter-turns in the plane
   normal to x. The boundary size is unchanged and the list
   shortens.

At size four or three one can use
[057zzaz](057zzaz-the-prism.md). Thus even a relation on five
rays that are not themselves separated can be studied by
starting from the displayed patterns, geometric triples or
quartets, or the prism and reversing these operations.
Here and throughout the separation hypothesis refers to the
chosen witness. Additional right angles are permitted.

## 1. Why the graph is forced

Write r(x) for the number of listed bases at x. The counting
inequality of [057zzay §2](057zzay-binary-pair.md) gives

    n ≥ 1+6r(x)+2 Σ_{mates y of x} (r(y)−2).

Indeed the 2r(x) mates have disjoint pairs of further mates
outside this star, by uniqueness of the common normal. A boundary
ray has no private mate. Any other ray has at most one. Thus
through eighteen rays each odd multiplicity is one, and each
even positive multiplicity is two. If there are b boundary rays
we have at least 3b rays from their disjoint triples. With t
listed bases the number of used rays equals (3t+b)/2. This
forces precisely the numerical cases in the table.

Form a graph on the t bases with one edge for each twice-used
ray. The degrees are two at the b bases with a private ray and
three at the four others. The former are independent by
separation. The graph has girth at least five. A triangle of
bases would have three pairwise perpendicular intersection rays
and coincide by unique completion. A square would give two
common normals. Suppressing all degree-two vertices therefore
gives a simple cubic graph on four vertices, necessarily the
tetrahedron. Indeed a parallel pair would lift to a cycle
of length at most four. The subdivision counts follow.

## 2. All real placements with five terminals

Number the terminals 0 to 4. Take the five bases

    (i, 5+2i, 6+2i),        i = 0,1,2,3,4,

and the four core bases

    (5,7,10),   (6,11,14),   (8,12,15),   (9,13,15).

Put 8,12,15 at the coordinate axes in that order. The following
representatives are forced for nonzero r,u,t, with ray signs
arbitrary.

| Ray | Representative | Ray | Representative |
|---:|:---|---:|:---|
| 9 | (1,t,0) | 13 | (−t,1,0) |
| 7 | (0,1,r) | 10 | (−rt,r,−1) |
| 11 | (1,0,u) | 14 | (u,ut,−1) |

For example 7 is normal to 8, with both remaining coordinates
nonzero by distinctness from 12,15. Ray 10 is the common normal
to 7,9. Similarly for 11,14. Axis signs give r,u positive. Now
5 is the cross product of 7,10 and 6 that of 11,14. Their dot
product is

    −t(r²−rtu−u²),

so necessarily t = (r²−u²)/(ru) and r ≠ u. Each terminal is
then determined by its own basis. The parameters can be read
back as the two absolute coordinate ratios at 7 and 11.

Set R = r², U = u², D = R−U, S = D²+RU. Every r,u > 0
with r ≠ u gives sixteen distinct rays with the required bases.
For instance r = 2, u = 1 gives rational rays. Exactly the
following extra pairs can occur.

| Pair | Condition | Lost triples on the boundary |
|:---|:---|:---|
| 1–14 | D = −1 | 013, 123 |
| 3–10 | D = 1 | 013, 134 |
| 2–11 | S = D | 024, 124 |
| 4–7 | S = −D | 024, 234 |

The first two conditions can be realised with (R,U) equal to
(1,2) and (2,1). The third works at (2/3,1/3) and the fourth
with those values exchanged. They are mutually exclusive
since S > D².

Here are details of the [polynomial check](tetrahedron.py).
It uses short representatives for the forced rays, verifying
all prescribed edges. For each pair at least one component of
its cross product is certified nonzero. This also suffices to
confirm that every computed ray coincides with the ray obtained
by the indicated construction. Apart from the four displayed
factorisations, all unlisted dot products are certified nonzero
too. The certificate is repeated exact division down to a nonzero
constant by factors in this list.

    r, u, D, 1+R, 1+U, S, S+R, S+U, S+R+U+1,
    RS+U², US+R², R²+U, U²+R.

The same test shows that if the unique extra pair is completed,
its normal has no other neighbour among the sixteen rays.

**Consequence for a separator.** Suppose a side on at most
eighteen rays in a ray-critical KS family has exactly these
five terminals as its common rays with the other side. Every
additional ray on this side is unmarked, hence covered and of
degree at least three. There cannot be just one such ray,
since the only completion would have degree two. If there are
two they must form a basis together with an old ray. Otherwise
each must complete a different old pair. Neither can then be
the completion of an old pair, since the only old neighbours
of that completion already occur together with it in a basis.

## 3. Colourings

First ignore any extra pair. Selecting a terminal prevents
either of the two core slots incident with the subdivided edge
from being chosen. For each unselected terminal exactly one of
these slots is chosen.

If 15 is zero, all four core bases need such slots. Exactly one
terminal is selected. Removing the corresponding edge and the
unsubdivided edge from the tetrahedron gives a connected graph
with one cycle. Orient each remaining edge towards the core
choosing its slot. Each vertex needs indegree one, so all edges
off the cycle point away from it and there are two orientations.

If 15 is one, the first two core bases must each choose a slot.
Thus three terminals are selected. The two remaining edges can
be assigned to these bases in exactly one way unless a basis has
no available edge. The two forbidden triples are 012 and 034.
So there are ten singleton colourings and eight triple colourings.
In the presence of an extra pair, the triples in the table and
one of the two colourings selecting just its incident terminal
are lost. There are fifteen colourings. These counts impose all
geometric constraints.

## 4. Six separated terminals

Split the common slot at 15. Use (8,12,15), (9,13,16), and add
(15,16,17). Now the boundary consists of 0 through 4 and 17.
An explicit integer realisation in order of ray number is

    (1,8,−23)    (−5,5,−2)   (−17,−4,1)   (−1,−1,−1)
    (−17,7,28)   (−7,−2,−1)  (−1,3,1)     (−1,1,5)
    (1,1,0)      (0,1,4)     (−1,4,−1)    (1,1,−2)
    (−1,1,0)     (0,−4,1)    (7,1,4)      (0,0,1)
    (1,0,0)      (0,1,0).

It has no extra perpendicularity. With only these bases imposed,
any two terminals and no others can be selected. Again every
choice has two orientations of the remaining graph, giving
thirty colourings. Run `python3 -B tetrahedron.py` in this
directory with assertions enabled to check the coordinates and
all colour counts.
