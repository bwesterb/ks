# Active projection matrices, three rigid obstructions and two spare edges

Fix a unit vector Y in real dimension three. Active rays are the
directions other than Y nonorthogonal to Y. Active contexts are
orthogonal triples and perpendicular pairs spanning Y. A contradiction
requires that no independent selection meets every context. For
vertex minimality, after deleting each vertex we require a selection
for the remaining edges and the contexts entirely retained.

**Results.**

* The unique vertex-minimal contradiction on sixteen active rays
  from [030](../active-extension/030-seventeen-nonorthogonal.md)
  is rigid. One squared cosine with Y is
  (5√13−2)/107. A KS family containing this pointed configuration
  needs **at least 21 active rays** at Y.
* Among the 57 candidates of [030c](../active-extension/030c-eighteen-nonorthogonal.md),
  the seven without edges outside their contexts have no real
  placement. **Every vertex-minimal contradiction on seventeen
  active rays contains two disjoint perpendicular pairs** that
  neither span Y nor belong to a triple of the seventeen.
* Two more labelled contradictions on seventeen active rays
  are rigid, with normalized projection Gram fields ℚ(√3) and ℚ.
  A KS family containing either pointed configuration needs
  **at least 22 active rays** at Y.
* For rays with representatives in a common totally real number
  field, including Y, the smallest active contradiction has
  **exactly seventeen rays**. An example already has integer
  representatives. Fifteen is the unrestricted minimum.

Here a pointed configuration includes the state ray Y. Extra
perpendicularities and bases are allowed in the ambient family.
The first and third bounds for KS families count active rays
outside a finite geometric closure. The intermediate closure
rays need not themselves belong to the family.

## 1. Linear reduction before applying the dimension

For each active line i let aᵢ be the orthogonal projection of Y
onto i. The correctly scaled vector on this line is determined
without any sign choices. Write a₋₁ = Y. Then

    Σ aᵢ = Y             over any context,
    aᵢ·aᵢ = aᵢ·Y,
    aᵢ·aⱼ = 0            on every required perpendicular pair.

Take a rational basis of the kernel of the first system with
one scalar per label. If its matrix of basis columns is U, the
full Gram matrix must have the form

    B = U G Uᵀ

for a symmetric G whose size is the dimension of this kernel.
Indeed each Cartesian coordinate of the aᵢ is a column in the
kernel. The last two systems are linear in G. The scale is free
until we normalize B₋₁,₋₁ to one. In particular a zero entry
here is fatal.

Since G is the Gram matrix of vectors in three dimensions,
all its 4 by 4 minors vanish. In the remaining parameters these
are homogeneous quartics. **Row reduction on their monomials**
alone suffices below. This gives necessary equations without
fitting angles or choosing square-root branches. For existence
we subsequently verify each proposed Gram matrix exactly.

## 2. Three rigid patterns

Use zero-based labels. Pattern 0 is the sixteen-ray case.
Numbers 43 and 45 are one-based indices in the 57 representatives
of 030c with the split log order specified there. The pairs are
(0,1), (2,3) and so on through (8,9) for 0 and through (10,11)
for 43 and 45. The remaining data are

    0    (0,2,4) (0,6,10) (3,8,11) (5,12,13)
         (7,14,15) (9,13,14) (10,11,12)
         extra edge (1,15)

    43   (0,2,4) (1,6,12) (2,9,13) (3,12,14)
         (6,8,10) (7,13,15) (11,14,16)
         extra edges (5,15) (7,16)

    45   (0,2,4) (1,7,12) (3,12,13) (5,13,15)
         (6,8,10) (9,12,14) (11,14,16)
         extra edges (0,16) (6,15).

All three kernels have dimension five with free labels
Y, 0, 2, 6, 8. For ease of checking, take the normalized
Gram matrix of these five vectors in that order. In each
array only the upper triangle is given.

    0, multiply the array by 1/10

       10   10t   10u   6−24t     4−6t
            10t     0       0     −1−t
                  10u  10u−3−3t   4−6t
                         6−24t     2−8t
                                   4−6t

    43, multiply by 1/2

        2    2t   1−t     1−t      2t
             2t     0     1−t    2−4t
                  1−t    1−3t     1−t
                          1−t       0
                                   2t

    45, multiply by 1/11

       11     6     2       6       2
              6     0       1       3
                    2       3     11t
                            6       0
                                    2

After dividing by powers of the positive scale, row reduction of
the quartics gives the following identities.

| Pattern | Rank on quartic monomials | Necessary equations |
|---|---:|---|
| 0 | 10 | 5u = 3+3t, 107t²+4t−3 = 0 |
| 43 | 3 | 11t²−2t−1 = 0 |
| 45 | 2 | 55t = 1 |

In 0 and 43, t is the squared cosine of ray 0 with Y, so it
is positive. The respective solutions are

    0     t = (5√13−2)/107,     u = (63+3√13)/107,
    43    t = (1+2√3)/11,
    45    t = 1/55.

This determines every labelled line up to an orthogonal
transformation since the full Gram matrix is fixed and its
vectors are nonzero. The fields claimed above refer to the
entries of the normalized B.

For an exact realization let D₁,D₂,D₃ be the diagonal entries
on the first triple, labels 0,2,4. Use each vector's three
inner products with this triple as coordinates. In these
coordinates use the diagonal metric

    diag(D₂D₃, D₃D₁, D₁D₂).

The [realization checker](projection_closure.py) verifies
positivity, distinctness, the full Gram matrix up to the
common factor D₁D₂D₃, all context sums and absence of further
edges or pairs spanning Y. It works in each stated field with
this metric. The [matrix checker](projection_gram.py) also
checks vertex-minimal contradiction directly.

For 45 there is an ordinary Euclidean realization over ℚ.
The first triple's projected lengths squared are proportional
to 6, 2, 3. Use the orthogonal vectors

    (1,1,2),   (1,−1,0),   (1,1,−1)

of these squared lengths and take Y along their sum (3,1,1).
Each projection is a rational combination of the three vectors,
with coefficients Bᵢⱼ/Bⱼⱼ for j in the triple. Clearing denominators
on each ray gives integer representatives. The six horizontal
completions can be chosen integral by cross products.

Conversely, in a totally real field every squared cosine between
nonzero vectors has nonnegative images under every embedding.
The squared cosine t in 0 has a negative conjugate. For fifteen
active rays, [028b](../active-audit/028b-context-search-and-rigidity.md#geometric-rigidity)
gives the same obstruction. In its labels the squared cosine of
3 with 1 is 1/(1+a²) = 1/√2. Every embedding of the subfield
generated by a squared cosine extends to one of the coordinate
field. Taking a smallest contradiction, [028](../active-rays/028-fifteen-active-rays.md)
and 030 now exclude all sizes through sixteen. This proves the
field-dependent minimum.

## 3. Two disjoint spare edges at seventeen

Use the full active problem on seventeen vertices, assuming
vertex minimality. By 030c we may retain all active triples,
minimize the required pairs and then the extra edges. This
gives one of the 57 graphs. Call an edge spare if it has no
active completion among the seventeen and does not span Y.

The following seven representatives have no retained extra
edge. Each has five pairs and eight triples, with every ray
in two contexts. Exact linear reduction gives a five-dimensional
kernel and three homogeneous Gram parameters in every row.
Their full context lists are in [the checker](projection_gram.py).
Write Z = B₋₁,₋₁.

| Index | Quartic rank | Consequence |
|---:|---:|---|
| 24 | 9 | Z = 0 by the linear constraints |
| 26 | 9 | Z⁴ = 0 |
| 27 | 6 | Z = 0 by the linear constraints |
| 28 | 12 | Z⁴ = 0 |
| 30 | 9 | Z = 0 by the linear constraints |
| 31 | 12 | Z⁴ = 0 |
| 32 | 9 | Z⁴ = 0 |

In each of the other 50 graphs every retained extra edge
avoids all active triples, including in the original problem,
since all active triples were kept. Any such edge incident to
an already paired vertex is spare, by uniqueness of the mate
in a pair spanning Y. This gives two disjoint spare edges
immediately in 49 graphs.

Of the 13 remaining edge tests across all graphs, four pass
the depth-one squared-cosine test after imposing a horizontal
completion. The only graph needing a test for this conclusion
is 13. Its edges (1,14) and (1,16) are already spare. The
test rules out pairing (10,15), proving that this edge too is
spare. Either of the first two is disjoint from it.

## 4. Five additional rays outside each closure

Use the proof of [030b](../active-extension/030b-extending-the-fifteen.md).
Close the active configuration under active completions of
perpendicular pairs and under the mate spanning Y of each active
ray. Include every resulting horizontal normal and its mate in
Y⊥. Call the active and horizontal rays together R. The checker
verifies that all perpendicular pairs in R together with Y have
their completions there.

For each old ray i in R let O(i) be the old colourings with
Y zero and i selected. For any active x outside R, let L(x)
be the old colourings selecting no old neighbour of x. Let B
here denote the finite set of such active x with at least two
old neighbours, generated by taking common perpendiculars.

| Pattern | Active sizes | Horizontal | Colourings | Size of B | Bases with one old and two in B |
|---|---|---:|---:|---:|---:|
| 0 | 16, 23, 26, 28 | 28 | 1200 | 859 | 16 |
| 43 | 17, 24, 27, 28 | 24 | 404 | 660 | 38 |
| 45 | 17, 24, 28, 32, 38 | 38 | 736 | 1302 | 56 |

In all three cases O(i) is nonempty and proper for each i,
L(x) is nonempty for each x in B, and the disjoint-edge test
of 030b passes. For its path test we use the following small
refinement.

In the case with at most four new active rays and no new
active triple, each base involving new rays has exactly two
of them. Its third ray is old or horizontal. For a path of
three such bases with old outer labels i,j and inner new
vertices x,y in B, the proof uses

    L(x) ∩ O(j) ≠ ∅    or    L(y) ∩ O(i) ≠ ∅.

As in 030b we have i ⟂ x ⟂ y ⟂ j, with x nonorthogonal
to j and y nonorthogonal to i. Among pairs with these relations
there are respectively 0, 4 and 32 exceptions to the displayed
disjunction. In **every exception** the common perpendicular of
x,y is active outside R. This cannot be the label of the middle
base. Thus the disjunction holds in every actual path case.
The complete case argument of 030b applies unchanged, giving a
colouring whenever there are at most four additional active rays
outside R. This proves the claimed lower bounds in KS systems.

## Reproduction

Run with Python 3.10 or later and assertions enabled.

    python3 -B projection_gram.py
    python3 -B projection_closure.py

These suffice for the exact results on all ten listed patterns.
For the application to every seventeen-vertex minimal contradiction,
first generate the order-17 log of 030c in the specified order.
Then run

    python3 -B projection_gram.py /tmp/ks-ctx17

or pass the five separate logs in their original order. This final
comparison and the applications of 028 and 030 rely on their
respective finite enumerations.
