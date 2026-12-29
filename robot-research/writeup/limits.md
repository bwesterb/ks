Limits: what no argument of a given kind can prove
==================================================

[write-up](README.md) | [results](../README.md) | [index of ideas](../IDEAS.md)

Uncertified; hand proofs unchecked unless a Lean proof is named.

The lower bound from the search is 29 (provisional).  Four kinds of argument that do
not enumerate were pushed until they stopped, and each has a ceiling
well below that.

| kind of argument | cannot prove more than | why |
|------------------|------------------------|-----|
| uses the graph only (topology, cohomology, proof complexity) | 17 to 20 | non-colourable squarefree graphs exist from 17 vertices and look like the real systems |
| works over every field | 20 | a 20-vertex graph embeds over C with the bilinear form |
| arithmetic of rational coordinates | 17 mod 4, 22 mod 8, 24 mod 16, 25 or 26 mod 32 | [arithmetic.md](arithmetic.md) |
| random rotation and one threshold | 10 bases, about 16 rays | [bases.md](bases.md) |

![The largest bound each kind of argument can give, against 29 from the search and the known 31](img/ceilings.svg)

The last row is for a rule with one threshold.  Finer rules after a random rotation can exclude at most 12 bases, because Peres's
system needs only 13 of its 16 ([round 36](../notebook/36-the-cap-rule.md)).

So a proof that 31 is the minimum has to use the ordering of the reals.

Graph-only invariants
---------------------

 * Hom and box complexes carry no obstruction: the target of a
   010-colouring folds to a point.
 * The Cech obstruction of Abramsky, Mansfield and Barbosa, for the
   cover by bases and loose edges, is exactly: is "p_a + p_b + p_c = 1
   for every base" solvable over Z?  That is a question mod 3.  It
   vanishes on Conway-Kochen 31, Peres 33 and the 37 rays with entries
   0, +-1, +-2.
 * It does not vanish on a 19-vertex squarefree non-colourable graph: 13
   bases with weights (1,2,1,2,2,1,1,2,1,2,1,2,2) that sum to 0 mod 3 at
   every vertex and to 20 in total.  So parity proofs mod 3 exist
   combinatorially in dimension 3; no known real system has one.
 * Nullstellensatz degree (base equations times monomials): the real
   systems need degree 3 to 4 mod 2 and mod 3 and more over Q; the same
   profile occurs at 19 and 20 vertices.

![The 19-vertex graph with the weights of its 13 bases](img/parity-mod-3.svg)

Other fields
------------

That F_3 has a colouring and F_5 has none is due to Ben-Zvi, Ma and Reyes
([literature](literature.md#colourings-from-arithmetic)).

Minimum size of a non-colourable set of non-isotropic points of PG(2,q)
with the form x^2 + y^2 + z^2:

| q | 3 | 5 | 7 | 9 | 11 | 13 | 17 | 19 |
|---|---|---|---|---|----|----|----|----|
| minimum | none | 20 | 22 | 21 | 20 | 23 | 24 to 31 | 23 |

![Smallest uncolourable sets over the fields with 5 to 19 elements](img/finite-fields.svg)

 * The lower bounds rest on the completeness of our lists of squarefree
   non-colourable graphs up to 23 vertices.
 * None of these sets embeds over R (sign test).  Each is specific to
   its characteristic: the ideal of the embedding equations over Z, with
   the non-degeneracy conditions inverted, contains exactly the constant
   p.
 * The exception is the graph B = `S???C@_SCOC_A_EAAa@E?gF?EGpPDAQ__`
   (20 vertices, 40 edges, 10 bases, 20 automorphisms).  It embeds in
   C^3 with the bilinear form, by non-isotropic vectors; the coordinates
   need a fifth root of unity and a root of x^4 + x^2 - 1.  Among all
   squarefree non-colourable graphs on at most 21 vertices it is the
   only one.
 * B does not embed with the Hermitian form.  On 12 of its vertices,
   after normalising and taking cross products, one remaining inner
   product is
   -(1 + 3s + 3s^2 + s^3 + ts + 3ts^2 + 2ts^3 + t^2 s^2 + t^2 s^3)
   with t = |x0|^2 and s = |x1|^2
   (`../experiments/graph-B-hermitian.py`).  Bilinearly t and s are
   squares of complex numbers and may be negative.
 * None of the 12,339 squarefree non-colourable graphs on 17 to 21
   vertices embeds in C^3 with the Hermitian form (Singular).  Li, Bright
   and Ganesh have this up to 23.  The list misses four graphs on 20
   vertices: [literature](literature.md#where-the-literature-and-our-notes-disagree).
 * Conway-Kochen 31 embeds in F_p^3 for every prime from 7 to 47; Peres
   33 exactly when 2 is a square.  The 31 candidates of order 25 do not
   embed over C.

![The 20-vertex graph B drawn with its fivefold symmetry](img/graph-b.svg)

Rigidity and saturation
-----------------------

**Collapse lemma.**  Let G be a graph that is not 010-colourable and p a
map from its vertices to rays that sends edges to orthogonal pairs (not
necessarily injective).  Then the image of p is a Kochen-Specker system.
Proof: a colouring of the image composed with p colours G.

![Two vertices of a graph sent to the same ray: a colouring of the image would colour the graph](img/collapse.svg)

**Saturation.**  There is a Kochen-Specker system of minimum size with
graph G such that every such map of G is injective and has orthogonality
graph exactly G.  It has real algebraic coordinates.

Rigidity (finitely many such maps up to rotation) does not follow: a
compact family without degenerations is not excluded.  Trandafir and
Cabello have to assume rigidity as well
([literature](literature.md#rigidity-and-families)).  The three known
systems tested are infinitesimally rigid (rank 2n - 3).  As a filter
rigidity is empty: of 100,530 sampled library-free completions at order
23, 35 are not generically rigid; none at orders 19 to 22 or among the
candidates of orders 25 and 26.

Approximate orthogonality
-------------------------

Counting nearly orthogonal pairs as orthogonal gives a lower bound for
every tolerance, but rays on a cone make it too weak to be of use: see
"Tolerance instead of residues" in [arithmetic.md](arithmetic.md).

Details for this page: [round 5](../notebook/05-more-left-field.md).
