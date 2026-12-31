# The linear code of unselected rays

Let X be n distinct real rays in dimension three. Use T geometric
bases and E extra perpendicular pairs outside them. Assume every
ray occurs in at least one of these **frames**. Use one site per
frame, with a separate dummy slot on each extra pair. This is
the incidence convention of [080](../turn-fields/080-integral-turns-in-every-ring.md).

**Takeaway.** Each site carries two bits. The KS question is
whether a particular linear space of words has a word avoiding
00 at every site. The matrix rank across any cut of the sites
is exactly a power of two. Its exponent counts independent
boundary rays, where the dependence relations have an especially
simple form at twelve bases. This gives a way to use the geometry
of shared bits in [082](082-which-openai-results-help.md).

## 1. The zero state

Over the two-element field let B be the basis-by-ray incidence
matrix, C = ker B, d = n−rank B. Set bₓ = 1 for an **unselected**
ray and bₓ = 0 for a selected ray. The allowed triples are
011, 101, 110. Even parity adds just the triple 000. On an
extra pair append the XOR of its two bits as the dummy bit.
The same three nonzero triples now describe precisely the
allowed choices on the pair.

At each frame F read the first two bits as a symbol φ_F(b).
They determine all three bits. Denote the resulting linear
code on the frames by L. We can recover b from L since each
ray is read somewhere, so dim L = d. Put λₓ in the dual of C
for evaluation at x, and label a dummy at xy by λₓ+λᵧ.
Each frame has three labels summing to zero. Write V_F for
their span.

* The system is KS iff the kernels of the φ_F cover C.
  Each such kernel is the annihilator of V_F, of codimension
  at most two.
* A proper three-colouring exists iff there is a two-dimensional
  subspace of C projecting onto two dimensions **at every site**.
  Indeed label each ray by its two evaluations on a basis of
  this subspace. Being nonzero and distinct on perpendicular
  pairs is equivalent to independent labels at each frame.
  Conversely the three distinct nonzero vectors sum to zero.
* Let A be a family of sites and write V_A for the sum of
  their V_F. A subset U of real ray labels has sum zero iff
  U is the symmetric difference of a collection of bases.
  Indeed the orthogonal complement of C is the row space of B.
  Thus ranks here are computable from incidence alone.

For example, the dimension d for the
[dodecahedral system](../even-bases/057zzal-dodecahedral-frames.md)
is 30−19 = 11. One cannot generally substitute the count of
bases for their binary rank.

## 2. Boundary rank exactly

Let the sites be partitioned into A and D. Write X_A and X_D
for their sets of real rays, R = X_A ∩ X_D. Form the tensor
of the code by putting coefficient one on each word of L and
zero elsewhere. Regard it as a matrix with the symbols in A
as row index and those in D as column index. Its rank over
**any coefficient field** is

    2^h,       h = dim span {λₓ : x ∈ R}
                 = dim V_A + dim V_D − d.                     (1)

Indeed a row seen in the code and a column seen in the code fit
together exactly when the bits on R agree. Any such gluing
respects all parities, because each basis has a site on one
side. Grouping by the attainable boundary strings gives 2^h
disjoint nonempty all-ones rectangles. For the second equality
count words by their common boundary value. Each of the 2^h
values has equally many extensions on a given side by linearity.
In particular **V_A ∩ V_D is spanned by the common ray labels**.

For actual KS choices one must also require each local symbol
nonzero. On each side keep just its legal boundary strings,
without imposing the opposite side's constraints. The two
types must be disjoint for uncolourability. If one first
restricts both sides to parity strings attainable on all of X,
their intersection is unchanged. This distinction matters
when counting how many strings each side supplies individually.

## 3. A geometric average of the boundary rank

Give the sites arbitrary positions p_F in a finite-dimensional
Euclidean space. For any cut A = {F : g·p_F > t} define h(g,t)
as in (1). The Gaussian cut formula in the appendix
*The Gaussian cut formula for abelian codes* of
[Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
then gives the price of this tensor,

    H = √(2π)/2 · E_g ∫ h(g,t) dt,

where g is standard Gaussian. That external result concerns the
price. The rank identity (1) and the following elementary account
of the integral stand independently. The [Lean scope](https://github.com/openai/math/blob/main/lean/docs/382.md)
does not list a formal verification of the full code formula.

Let Wₓ be the normalised mean width of the sites containing x.
For a fixed g the thresholds with x in R have total length
equal to the range of g·p_F over those sites. Consequently

    Σₓ Wₓ − H = √(2π)/2 · E_g ∫ (|R|−h) dt.                 (2)

The saving is exactly the average dimension of the space of
binary basis sums supported in R. This accounts for sharing
a bit at many sites and for relations between **different** bits.
No Euclidean positions enter the local KS test. One can try
positions recording frame geometry, for instance the symmetric
fourth-power tensors Σ_{x in F} x^⊗4 on unit axes, including
the geometric completion of each extra pair.

## 4. In a flat system

Assume every ray belongs to one or two bases. Make a multigraph
K on the T bases and a ground vertex *. Each shared ray joins
the two bases using it. A private ray joins its base to *.
The graph H obtained by removing * is the graph of
[041](../matching/041-shared-rays.md), simple with girth at
least five. C is precisely the binary cycle space of K. The
parity at * follows by summing those at the other vertices.

For any set U of rays the rank of their labels is

    |U| − components(K−U) + components(K),                      (3)

where U denotes edges to delete and isolated vertices count.
Indeed the relations supported in U are cuts of K. They
are specified by one bit per component of K−U, modulo the
choices constant on each original component. In particular
this evaluates (2) by connectivity alone.

At **twelve bases on 29 or 30 covered rays** in a KS family
flatness follows from
[056ay](../base-types/056ay-ten-bases-away-from-every-ray.md).
H has seven or six edges. Then K is connected and d = n−12.
The only nonempty relations on at most four rays are

* the three rays of a basis,
* the four other rays in two bases sharing a ray.

For a proof take a nonempty collection of s basis vertices,
excluding *. With e edges of H internal to it, its boundary
has size 3s−2e. For s ≥ 7 this is at least seven. For s = 6,
seven edges are impossible. A cycle has length at least five.
A six-cycle allows no chord, while an extra vertex on a
five-cycle can touch at most one member. Thus for s = 6 the
boundary has size at least six. For s = 5 it is at least five,
and at s = 3,4 the subgraph is a forest. The cases s = 2,1
give just the displayed relations. This also proves connectivity
since no nonempty set has empty boundary.

Thus a cut of rank at most eight in (1) has at most five
boundary rays. To see the possibilities, the labels are
distinct and nonzero. Any five points in the seven nonzero
vectors of a binary three-space contain two lines meeting in
one point. Indeed the two omitted points lie on one line
and each belongs to three of the seven lines. Six points are
impossible here. The four lines on six points intersect in
pairs with no triple intersection, which would give a triangle
of bases in H. Each line on our labels is a geometric basis
by the short relation result.

## 5. Checks on three exact systems

A hole in a word means a site with symbol 00. An extra pair
can be the unique hole exactly when dropping just that prohibition
allows a colouring. At a basis the meaning is different. A
unique hole there means all three rays were selected, with
everywhere else legal. Dropping the requirement to hit a basis
while keeping its pair exclusions instead permits all three
rays to be **unselected**, outside this code.

| Example | d | Extra sites with a unique-hole witness | Such words | Basis sites with a unique-hole witness | Such words |
|:---|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | 14 | 20 of 20 | 48 | 4 of 17 | 40 |
| Peres 33 | 17 | 24 of 24 | 192 | 4 of 16 | 256 |
| Cubic 39 | 23 | 39 of 39 | 1002 | 1 of 16 | 216 |

In all three examples the ray labels are nonzero and distinct.
Across the cut separating basis sites from extra sites h is
the full d, although the numbers of common rays are respectively
26, 24 and 39. Run `python3 -B code_counts.py`
here. The [script](code_counts.py) forms the exact frames,
eliminates the parity constraints, then visits every word by
changing one free bit at a time.
