# A deletion colouring and the deleted ray generate at least twelve

Let X be a ray-critical uncolourable family of distinct real rays
in dimension three. Impose all orthogonal pairs and all geometric
bases. Delete **any** v and let S be the rays selected in **any**
colouring of what remains. Write R for the closure of S ∪ {v}
under common perpendiculars present in X.

**Theorem, by hand.** If R is proper then **|R| ≥ 12**. No order
bound or assumption on the number of missed bases is needed.

In particular through order 30 every such S together with v
generates X, using the computer-assisted
[059c](../pair-components/059c-nine-pairs.md). At order 31 a
proper R would have to consist of exactly thirteen rays, leaving
nine matched pairs, by
[059d](../pair-components/059d-eighteen-through-thirty-one.md)
and parity. This improves the deletion hypothesis in
[064h](064h-a-small-field-without-a-cap.md).

## 1. Inside and outside

All bases meet S ∪ {v}. Every ray of X is in a basis. Each ray
outside R therefore has exactly one neighbour in R. Its basis
consists of an outside pair with a normal in S ∪ {v}, and this
is its only basis. We will use the following observation repeatedly.

**A colouring of R must leave at least three different outside
normals unselected.** Otherwise the outside pairs at the unselected
normals can be filled independently of R. At a single normal take
an arbitrary endpoint per pair. For two normals this follows from
[056br §1](../base-types/056br-two-stars.md). On the graph of
pairs, contacts between endpoints give paths and cycles, with
different contacts using different endpoints at a pair. Orient
a path or cycle consistently to choose endpoints avoiding all
contacts.

Extend S to a maximal independent set T inside R avoiding v.
All outside normals still belong to T ∪ {v}. Call a member of T
perpendicular to x a blocker of x. The bases of R missed by T
all contain v. There is at least one, or T itself would be a
colouring leaving at most one outside normal unselected. All
their axes have blockers. For v this holds already in S, since
otherwise v could be restored at one. For the other axes use
maximality.

If m bases of R are missed, they involve 2m+1 axes and require
at least 2m+1 different blockers. Indeed a ray perpendicular to
two different mates of v would equal v, and one perpendicular
to v and a mate would equal its partner in a missed basis.

## 2. Selecting v

Select v and drop its blockers. The only bases of R still unhit
are at those blockers and avoid v. Some such basis must exist.
Otherwise among the outside pairs the only ones needing choices
have normals perpendicular to v. In each choose a member with
maximal absolute overlap with the unit v. The choices are
compatible as in [064 §1](064-one-failure-generators.md).
Each overlap is at least 1/√2. Two perpendicular choices would
force equality and v in their span, so their normals coincide
and the two choices would be from the same pair. None is blocked
by a retained selection since its only neighbour in R is its
dropped normal.

Take one still unhit basis in R. Its two rays besides the blocker
are outside T, distinct from v and not perpendicular to v.
Indeed a blocker and a second ray perpendicular to v in that
basis would force v to be the third. We have therefore counted

    |R| ≥ (2m+1) + (2m+1) + 2.

This proves the claim when m ≥ 2.

## 3. One missed basis F inside R

Repeat the attempt with **each** f in F, dropping the set C of
its blockers from T. This time the unhit outside pairs can also
be at v when f differs from v. All their normals are again
perpendicular to f. Every unhit basis inside R is disjoint from F
and has a centre in C with two leaves interior to F, meaning all
three coordinates are nonzero. To see disjointness, a centre
perpendicular to f cannot be perpendicular to another axis of F.
If a leaf lay in the same coordinate plane as the centre their
common normal would be f. A non-axis ray in a different coordinate
plane cannot be perpendicular to the centre.

The same maximum-overlap choice shows that some such internal
basis exists at each f. Indeed this choice works for all unhit
outside pairs if there is no internal obstruction. The three
internal pairs are distinct. Their leaves use at least four
rays outside T and F, since three would form another missed
basis inside R.

Also **|T| ≥ 4**. At size three each f has exactly one blocker
s. If every unhit basis inside R has a leaf compatible with
T minus s, choose such a leaf in each. All these pairs are at
the same normal s, so the choices are compatible. We would
have a colouring of R losing at most the two normals s and v.
Consequently some pair at s has both leaves blocked by the
other two members a,b of T. In the frame of that pair with s,
for unit representatives,

    a·b = (a·s)(s·b).

Thus |a·b| is strictly smaller than both other absolute overlaps.
The three different s cannot all have this property. This is
the product argument of 064 §2 with the two outside stars allowed.

## 4. Why eleven cannot work

At eleven there are exactly four members of T, three axes of F
and four remaining rays, all interior. The latter four induce a
tree with three edges. Indeed they have at least the three pairs
of §3, no triangle since T misses just F, and no four-cycle.
Each edge has as its unique normal one of three different centres
in T, one blocking each axis. Write D for the fourth member of T.
These three bases and F are all the bases of R. A further basis
would have a selected centre and would either use a fourth
interior edge or have to contain an axis of F together with an
interior, which is impossible.

Each leaf of the tree is perpendicular to D. In fact it already
has two neighbours, its tree neighbour and their centre. It has
no neighbour outside R, and needs degree at least three in X
by criticality. No axis can be a neighbour. For each of the
other two tree edges, some endpoint is at tree distance one or
two from the leaf. At distance one their unique common normal
is the first centre. At distance two their unique common normal
is the intermediate interior. Neither can be the other centre.

A three-leaf star is impossible since two leaves would then
share both D and the middle vertex as neighbours. Write the
path as x₁,x₂,x₃,x₄ with centres s₁,s₂,s₃ in order. Write fᵢ
for the axis blocked by sᵢ. Then D cannot block f₁ or f₃
since D and the corresponding centre already have their
common perpendicular at the end of the path.

Nor can D block f₂. Use the orthonormal frame x₂,x₃,s₂ and
rescale s₁,s₃ to have dot product one with s₂. In that frame

    s₁ = s₂ + a x₃,       s₃ = s₂ + b x₂,       D ∼ s₁+s₃−s₂.

The formula for D follows by taking dot products with x₁
and x₄. We have s₁·s₃ = 1. In the frame F this dot product
is just the product of their two f₂ coordinates. These have
the same sign, so their sum is nonzero and D is not
perpendicular to f₂.

Finally select v. If v is f₁ or f₃, select the corresponding
end of the path and the other two centres. If v is f₂, select
x₂, s₃ and D as well. In the latter case D is not perpendicular
to x₂ since it is perpendicular to x₁ and the common normal of
x₁,x₂ is s₁. In each case all bases of R are met independently
and at most two outside normals are lost. This contradicts §1
and proves the theorem.
