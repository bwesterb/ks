# Sparse integral frame identities through 31 rays

**Theorem.** Take any family of distinct orthogonal triples
on n ≤ 31 distinct real rays in dimension three, with every
ray used at least twice. Call a ray **high** if used at least
three times. Let v be an integer vector supported on the high
rays, satisfying

    Σ v(x) Pₓ = a I,            a an integer,             (1)

where Pₓ denotes the orthogonal projector onto x. If
Σ |v(x)| ≤ 5, then v is a signed sum of at most three
incidence vectors of geometric bases on those n rays.
These bases can include unlisted triples.

The argument is by hand. The application in §4 to a
hypothetical rank drop modulo a prime p ≥ 5 uses the
earlier computer-assisted real dependence theorem
[057zzau](057zzau-all-even-patterns.md).

## 1. A missing normal to two perpendicular pairs

Suppose four of the rays form two distinct orthogonal pairs
in a common plane, with at least three of the rays high.
Their common normal must be among the n rays.

Indeed, otherwise none of the four rays can have a mate
in the plane, because their selected bases would require
the normal. For each of the four rays x let Mₓ be its
set of mates. These four sets are disjoint, since any
common mate would be the missing normal. Together they
have size L ≥ 6+6+6+4 = 22.

No further basis can meet any Mₓ twice, since its third
ray would have to be x. It also cannot meet both Mₓ
and Mᵧ if x,y are an orthogonal pair. Indeed for rays
u,v respectively in the two sets, the in-plane components
are perpendicular and both normal components are nonzero.
Thus u·v ≠ 0.

Each of the L mates belongs to a further basis and so is
perpendicular to at least one of the remaining n−4−L rays,
since a further basis contains at most two mates. Each
remaining ray is perpendicular to at most one member of
each Mₓ by uniqueness of the common normal. Consequently

    L ≤ 4(n−4−L),

which is impossible for n ≤ 31 and L ≥ 22.

## 2. At most four terms

Count terms of v with multiplicity and let its positive
and negative supports be disjoint. By the trace of (1)
the signed number of terms is divisible by three.
Two terms of opposite signs cannot cancel for distinct
rays. Three terms of the same sign satisfying (1) form
an orthogonal triple by the frame identity.

Four terms must split two to two, with

    Pₐ + P_b = P_c + P_d.

Neither pair can consist of repeated rays, by rank.
All four rays lie in a common plane. If a and b are
not perpendicular, the two nonzero eigenvalues 1±|a·b|
are distinct and determine the unordered pair from
this operator. Indeed the eigenvectors along the sum
and difference of suitably oriented representatives
recover both directions, since the lengths of those
sum and difference vectors are known. This contradicts
disjointness. Hence both pairs are orthogonal. Their
normal is present by §1, and subtracting the two
completed bases gives v.

## 3. Five terms

After reversing signs if necessary the only possibility is

    Σ Pᵤ = I + Pᵧ                                           (2)

with four terms on the left. They are distinct since any
repetition gives a value at least two on its ray, while
the right hand side is strictly smaller there.

First the four rays split into perpendicular pairs A₁,A₂
and B₁,B₂. Both planes contain y and their normals are
orthogonal. To see this, put the four unit columns in a
matrix X. By (2), XᵀX has eigenvalues 2,1,1,0, so

    XᵀX = I + g gᵀ − w wᵀ,

where g = Xᵀy/√2 and w are orthogonal unit vectors.
The diagonal gives |gᵢ| = |wᵢ|. Assign each index
with gᵢ = wᵢ = 0 to either group below.

Group the indices according to wᵢ = gᵢ or wᵢ = −gᵢ.
Each group gives mutually perpendicular columns with
Σ gᵢ² = 1/2 by orthogonality of g and w. A group of
one would therefore give a column parallel to y,
impossible. Thus both groups have two members, neither
containing a zero entry for the same reason. Since the
squared projections of y on each pair sum to one, both
planes contain y. If z and z′ are their normals,
subtracting the pair projector sums from 2I gives

    P_z + P_z′ = I − Pᵧ.

Thus y,z,z′ form a basis. If both normals occur among
the n rays, (2) gives the desired relation by adding the
two completed pairs and subtracting that basis. If z′ is
present, §1 applied to A₁,A₂,y,z′ gives z as well, and
likewise with the pairs exchanged.

It remains to exclude **both normals missing**. In the
mate sets of A₁,A₂,B₁,B₂,y, the only possible overlaps
are a common mate of Aᵢ and Bⱼ, at most one for each of
the four choices. This follows since any other overlap
would be z or z′. None of the five rays belongs to these
sets. Indeed Aᵢ and Bⱼ have dot product

    (Aᵢ·y)(Bⱼ·y) ≠ 0

using unit representatives. The ray count gives

    n ≥ 5 + 5·6 − 4 = 31.

Equality forces every cross pair Aᵢ,Bⱼ to have a common
mate and all remaining rays to lie in the five mate sets.

Take A = A₁, B = B₁, and let u be their common mate.
The other member of the basis through A,u is proportional
to the projection

    p = B − ab A,          a = A·y,        b = B·y.

Here p·y = b(1−a²), p·B = p·p and p·B₂ = −a² b(B₂·y).
All three are nonzero. Thus p belongs only to M_A and
needs a further basis avoiding all five original rays.
In such a basis at most one ray can come from the union
of the two A groups, by the argument of §1, and likewise
at most one from the two B groups and one from Mᵧ. So
the other two rays must meet Mᵧ and M_C for C = B or B₂.
They are proportional to p×y and p×C. Their required
orthogonality gives

    (C·y)(p·p) = (p·y)(p·C).

For B this says b = b(1−a²), impossible. For B₂ the
sides have opposite signs. This proves the theorem.

## 4. Centered lifts modulo an odd prime

Suppose a list of bases on at most 31 real rays is row
independent over ℝ but dependent modulo a prime p ≥ 5.
Restrict to the nonzero terms of a dependence. The used
rays have multiplicities two through five by
[057zzav §1](057zzav-ternary-rank.md). Let h,k,l count
the threefold, fourfold and fivefold rays respectively.

For **each** nonzero scalar multiple of the dependence,
lift its coefficients to integers in [−N,N] with
N = (p−1)/2. Write the integer weighted sum of the basis
rows as p u. At twofold rays the lifts cancel. Also

    Σ u(x) Pₓ = a I,            3a = Σ u(x),

and a is an integer because the total incidence sum
is three times the sum of the lifts and p ≠ 3.
We conclude

    Σ |u(x)| ≥ 6.                                         (3)

Otherwise apply the theorem and subtract p times the
resulting integral combination of geometric bases. This
gives a real dependence involving all original basis
rows, with coefficients nonzero modulo p. If there are
no further rows this contradicts real independence. If
there is an additional row its nonzero coefficient is
divisible by p, contradicting the equal absolute values
in [057zzau §1](057zzau-all-even-patterns.md).

Average over the p−1 scalars. At a fourfold ray one
always has |u(x)| ≤ 1 and at a fivefold ray

    average |u(x)| ≤ 5(p+1)/(4p) ≤ 3/2

by averaging the five absolute lift values separately.

At a threefold ray, |u(x)| = 1 exactly when all three
lifts have the same sign. Scale one coefficient to one
and consider the scalars in {1,…,N}. The set S giving
three positive lifts is sum-free. Indeed if i,j belong
to S, their two triples of lifts have total 2p, and
the entrywise sums are all below p. Thus positive lifts
at i+j would have total 2p, impossible. Taking the
positive differences from the smallest member of S
gives |S|−1 distinct elements of {1,…,N} outside S if
S is nonempty. Hence the average, using sign symmetry,
is at most

    ceil(N/2)/N ≤ 2/3,

with equality possible only at p = 7. It follows that

    4h + 6k + 9l ≥ 36.                                    (4)

When equality in (4) holds, h and k cannot both be
positive. Indeed at p = 7 a fourfold ray has average
at most 2/3. To verify this, up to sign and permutation
the positive absolute values available are 1,2,3.
If a pair cancels, all scalar multiples have zero sum.
Otherwise among four terms two coincide, and scaling
them to 1,1 leaves two nonzero residues summing to
−2 modulo seven. The possibilities up to order are
(1,−3), (2,3), (−1,−1). In each case at least one of
the scalars 1,2,3 gives zero sum of the centered lifts.
