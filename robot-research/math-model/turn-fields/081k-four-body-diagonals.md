# At least four rays of class three

Take a ray-critical uncolourable family of distinct real rays with
rational squared cosines and turn rank four over ℚ modulo π. Use
all geometric bases and pairs. As in
[081h](081h-two-forests.md), work with rational representatives
of squared lengths

    A = 1,     B = a,     C = 2,     D = 6,     W = 3,

where a is squarefree and 5 modulo 24.

**Theorem, by hand.** If the perpendicularity graph on A is
connected, at least **four W rays** are necessary, at any
order. This is sharp on Conway–Kochen. At least two components
on D and W are needed, and if there are two, each contains
at least two W rays. The proof gives two
colouring tests before using the geometry of the equality case
with three W rays.

## 1. Signs and rows

Use the indices and signs of [081 §3](081-five-norm-classes.md).
Representatives have odd denominators. A and B have one odd
coordinate, C and D have one even coordinate. Its position is
the index in each case. The sign of C or D is the product of
the two odd coordinates modulo four, interpreted as ±1.
For w in W let

    σᵢ(w) = wⱼ wₖ mod 4,       {i,j,k} = {1,2,3}.

These sign triples have product +1. A C neighbour of w of
index i has sign −σᵢ(w), and a D neighbour has sign σᵢ(w).
Indeed the even coordinate is divisible by four on C and
is two modulo four on D. Reduce the dot product modulo four.
By [081f §1](081f-three-pentagon-shapes.md) there is at most
one neighbour of each of these labels at each index, and
two at one index form a WCD basis.

The only basis types are AAA, ABB, ACC and WCD. Each ray
belongs to a basis. By 081h and connectivity of A, the B
columns are disjoint pairs, each belonging to just one ABB.
There are no other AB or BB contacts. Only BD pairs can
further restrict these choices. **A single D,W row meets
a given B column at most once.** A row here means a component
of the graph on D and W. Each contains W because every D
belongs to WCD.

Fix i. Select all A of index i, no C of index i, and for
each other index occurring at ACC select the C rays of
one sign, independently by index. Set any remaining C to
zero. This meets AAA and ACC and respects the pairs within
A and C and between them, by [081c](081c-equality-at-five-classes.md).

Declare some D,W rows active, including any row with a W
adjacent to a selected C. Elsewhere select W and put D at
zero. In active rows put W at zero and select a D exactly
when its C mate in WCD is unselected. This is consistent
even for several mates or extra CD pairs, because all C
neighbours of that D have the same index and sign. There
are no DD edges. Each ABB with unselected A can now be
filled unless **both** B rays touch selected D rays. Those
two contacts would have to be in **different active rows**.

In particular, after setting aside any one row, at least
two indices occurring at ACC must each show both signs on
C neighbours of W outside that row. Otherwise choose i to
cover the only such index, if any, and at every other ACC
index choose a sign absent outside the row. Just one active
row suffices, giving a colouring.

## 2. Three W rays would force six D rays in prescribed positions

Suppose there are at most three W rays. The preceding test
leaves exactly three, in separate rows. Every pair of W
sign triples differs in two positions, since both signs must
occur at two indices and the triples have product +1.
Consequently all three indices occur at ACC. Write σ* for
the missing sign triple of product +1, and wᵢ for the W ray
agreeing with σ* at i alone.

Each wᵢ has all three C neighbours. Indeed it must display
a C at every position where it differs from either other
W ray. Moreover **each of these C neighbours is in ACC or
touches a second W**. To see this, suppose c fails both
conditions. Take w and w′ outside the active row, with w
touching c and with w′ differing from w at its index.
Use the other differing index for the selected A. At the
index of c choose its sign but omit c itself. At the common
index choose the absent sign. This meets ACC and avoids all
contacts with w and w′. Dropping c does not change any WCD
in the active row since c touches only w. The selected D
still cause no conflict and the ABB completion works as
before. In particular the C neighbour of wᵢ of index i
**must lie in ACC**, since its sign occurs at no other W at
that index.

For distinct i,j,k select A of index i and choose C signs
σⱼ(wⱼ), σₖ(wⱼ). Leave wⱼ on and use the other two rows as
active. At wᵢ the only possible selected D indices are i,k.
At wₖ the only possible one is i. This follows by comparing
the signs with those at wⱼ. Every D in either row belongs
to a WCD at its sole W.

A blocked ABB needs two different B indices, and a BD
contact preserves index. Thus **for every pair wᵢ,wₖ**
there must be an ABB with A of index j whose two B rays
touch respectively

    dᵢ(wₖ)     and     dₖ(wᵢ),                              (1)

where the subscript denotes the D index and the argument
its W neighbour. In particular all six off-diagonal D rays
exist.

## 3. The W rays share C neighbours

Here is a second test with more freedom on C. Select A of
index i, and allow **only D of index i** to be selected.
This always leaves a B choice in every ABB with unselected
A. Put C of index i at zero and in each C column of either
other index choose one sign independently. A C column is a
connected component of perpendicularities within C, with
isolates included. It has a single index. These selections
again meet ACC and respect every CC and AC pair.

For each w require that its C neighbours of indices j,k
have equal values, and give w the opposite value. Take D
of index i complementary to its sole W. This would meet
all WCD and respect all remaining pairs. Hence the equations
on C cannot be solved.

Make a bipartite graph on the C columns of index j and
those of index k. Each w contributes an edge between the
columns of its two neighbours. It prescribes the product
of the two chosen signs to be σⱼ(w)σₖ(w) = σᵢ(w). With
three edges inconsistency requires two parallel edges with
opposite prescriptions. Indeed after merging consistent
parallel edges the graph would be a forest. Thus wᵢ and
some other W, say wⱼ, use the same columns at both indices.

At index k the C neighbours of wᵢ,wⱼ have the **same sign**.
If distinct, each touches only one W, since the third W
has the opposite sign there. By §2 both would be in ACC.
Their common column meets the A row in at most one frame
by 081h, and the two C rays of that ACC have opposite signs.
So wᵢ and wⱼ share the very same C ray.

This works for each i. On three W rays, having no isolated
vertex in the graph of sharing a C neighbour gives
connectivity. All three W and all their C neighbours
therefore lie in one C,W component.

## 4. A single coordinate frame

By [081j](081j-components-at-three.md) use the orthonormal
coordinates of this C,W component. Its C and W representatives
belong to ℤ[1/3]³. The three ACC contacts forced in §2 at
the respective indices give three different A rays. All
three are coordinate axes by 081j. The change of frame
is rational. We can apply §§1–3 afresh in these coordinates,
so the indices below refer to this frame.

At three every A and B is integral. Indeed starting at a
coordinate axis this propagates along the connected A graph
and then to B. The plane normal to an integral unit vector
over 𝔽₃ contains no isotropic line, whereas a nonintegral
perpendicular vector of integral squared length would give
one by clearing its denominator. Equivalently use
[110e](../arithmetic-cells/110e-intrinsic-primes.md).

Reduce each W and D at three using a primitive representative
locally, multiplying by a power of three if necessary.
The resulting lines are isotropic. Perpendicular isotropic
lines agree since a totally isotropic plane is impossible.
In particular each D gives the same line as its W.

The lines of wᵢ and wₖ **must differ**. Otherwise (1) gives
an isotropic line perpendicular to both B rays of one ABB.
These are orthogonal with nonzero squared lengths modulo
three and their common perpendicular has nonzero norm.
This also shows that any C shared by two W rays is integral
at three. A denominator would give an isotropic line
coinciding with both W reductions.

Every C touching W is now integral at three, by §2 and the
same propagation from A for those in ACC. Thus these C
are integer vectors of squared length two. At each W take
two of them. Their dot product is ±1 by 081f, so their
cross product has squared length three and gives the W
representative up to sign. All three W are body diagonals.
In particular each has two C neighbours touching the A axes.
The local conclusion of [081i](081i-connected-unit-rays.md)
now gives **a = 5**, using any of the B contacts of (1).

## 5. The final dot product

By coordinate sign changes take σ* = (+,+,+), and choose
wᵢ to have +1 at i and −1 elsewhere. For clarity take
i = 1, k = 3. Up to signs the two D rays in (1) are

    d₁(w₃) = (2,−1,1),     d₃(w₁) = (1,−1,2).

Indeed they are perpendicular to their W and the corresponding
face diagonal at the indicated index. Their dot product is 5.

Write y for the unit A of the blocking ABB. The two D rays
are perpendicular to different B rays of that basis, hence
their dot product is the product of their components along
y. But for either component u one has

    6 − u² = 5v²

with rational v by expansion on y and the remaining B ray.
This forces u to be a unit at five. A negative valuation
would make the left side have even valuation, and a positive
valuation or zero component gives valuation zero. Neither
agrees with the odd valuation on the right. Thus the product
cannot be 5. This proves the theorem.
