# Acyclic colouring of the contact graph

Take T distinct orthonormal bases in real dimension three and
only the rays they cover. A **contact** is a pair of disjoint
bases with a perpendicular ray pair across them. Two distinct
rays have a unique common normal, so disjoint bases have at
most one such pair. Write J for the number of contacts and E
for the number of different perpendicular pairs witnessing
them. A single right angle can witness many contacts.

## 1. The graph theorem

Use the T bases as vertices. For each of the E witnesses
choose **any one** of its contacts as an edge. Independently,
mark **any one ray** in each basis, using it as a vertex
colour. Both choices may be adversarial.

**Theorem.** This is an acyclic vertex colouring. In particular,
if τ is the minimum number of rays hitting every basis, then

    E ≤ (τ−1)T − C(τ,2) = C(T,2) − C(T−τ+1,2).               (1)

Here acyclic means proper with every two colours inducing a
forest, in the sense of Grünbaum. See
[MathWorld, Acyclic Coloring](https://mathworld.wolfram.com/AcyclicColoring.html).
Colours are ray identities, entirely separate from a KS
assignment of zeroes and ones. The geometry below adapts
[057e §6](../frame-cliques/057e-seven-dense-frames.md),
[056bs §2](056bs-three-centres.md) and especially the path
argument of [056by4 §2](056by4-five-pairs-on-two-labels.md).
The new step is the arbitrary representative graph and the
resulting bounds even with overlapping stars.

The colouring is proper since every edge joins disjoint
bases. Section 2 proves the two-colour assertion. For (1),
mark from a minimum hitting set. Each of the τ colours must
occur. Between classes of sizes r,s use r+s−1 as the forest
bound and sum. The same proof applies to any sublist, with
representatives chosen within that sublist.

Write rᵤ for the number of listed bases containing u. If e
counts perpendicular pairs outside the list of bases, then

    E = e + ∑_B C(|{u ∈ B : rᵤ ≥ 2}|,2).

Indeed if u,v are perpendicular, a basis on u alone and one
on v alone cannot intersect. Their only possible common
ray is the normal to u,v, forcing both to be the basis on
u,v. Thus uv witnesses a contact exactly when both have a
basis avoiding the other.

## 2. Two marks and sharp capacities

Take two classes with marks x,y and sizes r,s. Write Jₓᵧ for
their contacts and Eₓᵧ for their distinct witnesses. There
are at most Eₓᵧ representative edges here, since a witness
can have its chosen contact elsewhere.

If x ⟂ y, every disjoint cross pair contacts by xy, so
Eₓᵧ ≤ 1. Otherwise let H be the common normal. Set εₓ = 1
if one of the r bases contains H, and zero otherwise. Use
εᵧ similarly. These exceptional bases, if both present,
intersect. Each contacts all ordinary bases on the other
side by a single witness, yH or xH respectively. Therefore
each has degree at most one between these two colours.

Choose unit representatives and horizontal unit vectors u,v
in H⊥ normal to x,y respectively, with u·v = p = |x·y|.
The two other slots of an ordinary basis on x are

    u + t H,     u − H/t,        t > 0.

Likewise use v and b > 0 at y. These two bases are disjoint
and only leaf contacts are possible, i.e. those between the
slots besides x,y. Such a contact occurs exactly when

    b = p t   or   b = t/p.

Hence in coordinates log(t)/log(1/p), log(b)/log(1/p) a
contact is distance one. Positions on each side are distinct.
There is at most one neighbour in either direction, and a
simple path continues strictly in its initial direction.
This gives a disjoint union of paths. Adding the exceptional
vertices of degree at most one preserves acyclicity.

For a,b positive integers let P(a,b) = min(2a,2b,a+b−1),
and let P be zero if either argument is zero. Write
A = r−εₓ, B = s−εᵧ. We have the sharp bounds

    Jₓᵧ ≤ P(A,B) + εₓ B + εᵧ A,
    Eₓᵧ ≤ P(A,B) + εₓ [B>0] + εᵧ [A>0]
         ≤ min(r+s−1, 2 min(r,s)+1).

The last bound uses degree two on the smaller ordinary side.
For sharpness take one alternating path through all of the
smaller side with as many opposite vertices as possible.
Place any isolates well away in the log coordinate. Ordinary
contacts all use different witnesses since each noncentral
slot occurs just once within its class and is absent on the
opposite side. Add the indicated exceptional bases.

For example, if r ≥ s ≥ 2 and the classes are disjoint
across every pair, then εₓ εᵧ = 0 and Jₓᵧ ≤ r+2s−2 for
nonorthogonal marks. Thus a complete r by s rectangle with
r ≥ 3 requires perpendicular marks. At r = s = 2 a complete
rectangle with nonorthogonal marks needs an exceptional basis.

## 3. Summing over overlapping stars

A stronger weighted inequality uses **all** the bases on each
of a selected set C of s rays with rₓ ≥ 2. Bases can now
occur in several stars. Use indicators cᵤ = [u ∈ C] and put

    q_B = |B ∩ C|,
    zᵤ = ∑_{B containing u} (q_B − cᵤ),
    wᵤ = zᵤ + cᵤ.

Thus zᵤ counts the selected rays sharing a listed basis with u.
Call a perpendicular pair listed if some listed basis contains
it, and extra otherwise. All sums over pairs are unordered.

**Weighted bound.**

    ∑_{extra uv} [wᵤ wᵥ + (rᵤ+rᵥ−2)cᵤ cᵥ]
    ≤ (s−1)∑_{x ∈ C} rₓ − C(s,2)
      − ∑_{listed xy in C} (rₓ+rᵧ−3)
      − ∑_h zₕ(zₕ−1)
      − ∑_B ∑_{uv in B} (wᵤ−q_B)(wᵥ−q_B).                     (2)

To prove it, count ordinary leaf contacts between the stars
of every nonorthogonal x,y in C. By §2 their number is at
most rₓ+rᵧ−1−εₓ−εᵧ for each pair, since at least one ordinary
basis remains on each side.

For an extra uv there are zᵤ zᵥ ways to choose x,y for such
a contact, taking another selected ray in each witnessing
basis. These are automatically nonorthogonal and both bases
are ordinary, since otherwise the unique witness would use
x or y. For a listed uv in B one must avoid B on both sides,
so the count becomes (wᵤ−q_B)(wᵥ−q_B).

To sum εₓ+εᵧ, take the common normal h. Choose a selected x
sharing a basis with h, and another selected neighbour y of h.
If dₕ is the number of selected neighbours of h, this gives
zₕ(dₕ−1) choices. Exclude x ⟂ y, which would mean the basis
on x,h also contains y. This subtracts twice the number of
listed pairs inside C from the summed count. Hence the total
exceptional cost is

    ∑_h zₕ(zₕ−1) + ∑_{extra uv}(zᵤ cᵥ+zᵥ cᵤ)
      − 2 #{listed pairs inside C}.

Finally omit perpendicular x,y from the initial sum of
rₓ+rᵧ−1. Collecting extra terms on the left gives (2).

The slack is exactly the sum, over nonorthogonal x,y in C,
of the number of ordinary path components minus one per
pair, counting isolates as components. Equality forces
one alternating path for every such pair. In particular
opposite ordinary class sizes differ by at most one there.

For a sharp example take all 17 bases in
[CK31](../../experiments/local-minimality/ck31.txt) and
select the five rays of multiplicity at least three, with
zero-based indices 0,3,10,15,20. Their multiplicities sum
to 17. The right side is 68−10−22−20−4 = 12. Twelve of
the twenty extra pairs have weight one and the rest zero.
Four other leaf contacts are already listed, accounting
for the last subtraction of four. The four nonorthogonal
pairs of centres all realise paths of sizes three by two.
