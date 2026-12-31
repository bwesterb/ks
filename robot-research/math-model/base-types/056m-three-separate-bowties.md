# Three separate bowties on thirty rays at eleven bases

**Theorem, computer-assisted.** Suppose thirty distinct real rays
in dimension three have exactly eleven geometric bases. Require every perpendicular pair and every
basis, and suppose every ray belongs to a basis. Consider three
separate **bowties**, each consisting of two bases meeting at
their centre, together with five loose bases. The three bowties
and the five loose bases are disjoint from one another. Call each
basis of a bowtie a wing. **This system is colourable.**

**Reduction by hand from earlier results.** Assuming uncolourability,
there is a wing B with a contact to at least eight of the nine
bases disjoint from B. If it has just eight contacts, one can
choose B so that at least one other centre has **all three coordinates
nonzero** in B. This puts the projection argument of
[056j](056j-last-eleven-base-pattern.md) in range even with nine
bases outside the frame.

## 1. Counting contacts

Use the notation of
[031c](../flat-continuation/031c-bases-and-ends.md). At a ray let
m count extra neighbours, those perpendicular to the ray outside
any common basis. Let q count the centres among the extra neighbours,
z the centre mates in its bases and k = m+q+z. Then k ≤ 5 at private
rays, k ≤ 4 at centres, and k values sum to at most seven on each
extra pair. Every private ray has m ≥ 1, by colouring the other
ten bases as in
[036](../frame-average/036-ten-bases-always-colour.md) and selecting
the private ray if needed. Every centre has m ≥ 2. Otherwise omit
its two bases and give its only extra neighbour zero on the nine
remaining bases, by
[057c](../type-costs/057c-one-and-two-terminal-table.md). Give its
four private mates zero and select the centre.

Write U for the number of disjoint basis pairs **missing** a contact,
a perpendicular pair between the bases. Each disjoint pair supplies
at most one contact. Two sharing an endpoint would identify the
bases at a ray. Two with distinct endpoints give a square, impossible
by uniqueness of the common perpendicular of two rays. Write e for
the number of extra pairs between centres, at most two since a
triangle would form one more basis.

With E extra pairs and M the sum of m at the centres,

    U = 52 − E − M − e.

Indeed each extra pair gives 1, 2 or 4 contacts according as
zero, one or two of its ends are centres. A perpendicular pair in
a common basis gives none because every basis has at most one
centre. Substitute this identity into
[040d §3](../turn-count/040d-multiple-centre-mates.md), dropping
the nonpositive term for private rays with m = 1. This gives

    73990 U ≤ 137245 + Σ_centres S(m,q) + 5720 binom(ℓ,2),

where ℓ counts centres with k ≤ 2. Here 137245 equals
289060·27 + 44920·(104−54) + 3000·231/8 − 10⁷, and S equals
T − 134760 m − 44920 q using the centre prices of 040d and
[042c §3](../three-bowties/042c-marked-comparisons.md).

| (m,q) | (2,0) | (2,1) | (2,2) | (3,0) | (3,1) | (4,0) |
|---|---:|---:|---:|---:|---:|---:|
| S | 168280 | 134960 | 108140 | 138540 | 126100 | 88560 |

In particular **U ≤ 8**. For e ≥ 1 two centres cost at most
134960 each and ℓ ≤ 1, giving U ≤ 7. At e = 2 one centre has
q = 2 and hence **U ≤ 6**.

## 2. A wing with at most one missing contact

Split U = P+H+L according as both, one or neither of the bases
are wings. Choose independently one wing per bowtie and keep all
five loose bases. The eight disjoint bases cannot supply an
orthogonal triple across three of them. Such a triple would have
to consist of centres. Thus
[057k](../frame-cliques/057k-eight-frames-and-four-more.md)
requires at least four missing contacts among the eight. Averaging,

    P + 2H + 4L ≥ 16,           3P + 2H ≤ 4U − 16.

For a wing B write g(B) for its number of missing contacts. Then

    Σ_wings g(B) = 2P+H ≤ (8U−32)/3 ≤ 32/3.

Choose B with g(B) = 0 if possible. In the remaining case all
six terms are positive. Thus U ≥ 7. At U = 7 at least four terms
are one. At U = 8 at least two are one.

Count incidences of a wing with an **outside centre** perpendicular
to one of its members. A pair of perpendicular centres supplies four
incidences. A pair of nonperpendicular centres supplies at most
one, since any such incidence requires a private common neighbour
in one of the four wings. Hence there are at most 4e+(3−e) such
incidences. At U = 7 this is at most six and at U = 8 at most
three. In either case some wing with g(B) = 1 has at most one
incidence. This proves the claimed choice of B.

## 3. Signs and repeated rays

Label the axes of B with its centre first. The other wing D at
this centre consists of axis 1 and two private rays in its normal
plane H₁. The nine remaining bases have g = g(B) interior triples,
where an interior has all coordinates nonzero. Each other basis
has one non-axis ray h in a coordinate plane Hᵢ and two interiors.
Call h a side normal of label i. Let sᵢ count the bases of this
label, counting twice a normal occurring in two bases. Then

    Σsᵢ = 9−g,           k(axis i) = sᵢ + [i ≠ 1].

We have 2 ≤ sᵢ ≤ 4. The upper bound follows from the k bounds.
For the lower bound,
[056 §3](056-six-after-deleting-a-basis.md) requires both octant
words at every label since g ≤ 1. Two sides with the same normal
have the same word. Consequently sᵢ exceeds the number of repeated
normals of that label by at least two.

Each of the two remaining bowties has one of the following forms.

* Its centre is a side normal. Use two copies of a common side
  word with four distinct endpoints.
* Its centre is an interior. Take two words with a common octant
  and identify only the occurrence of that octant as centre.
  The two words cannot be sides with the same label. The normal
  in that plane is unique and the two perpendicular rays would
  then lie together in both wings.

Let p count the interior centres. There are exactly 18+g−p
distinct interiors and p ≥ g by §2.

Every side normal has an extra interior neighbour outside its
own side or sides, with **at most one exception**. Indeed its
only other possible extra neighbour is axis i. In a different
coordinate plane two non-axis plane rays have exactly one common
nonzero coordinate and cannot be perpendicular. In its own plane
a mate would give another basis through the axis. Thus the
exception would be a private cubic ray pointing to axis i in
the terminology of
[055e](../pentagon-types/055e-separated-targets.md). Its target
can have only private neighbours. Thus i = 1 and there is no
extra pair of centres involving axis 1. Targets are distinct,
proving uniqueness of the possible exception.

Exactly uᵢ = 9−sᵢ bases are untouched at axis i, meaning that they
contain neither the axis nor a neighbour. Apply
[051l](../connectivity/051l-quadrant-switches.md). Each side
normal is unpaired in Hᵢ. Thus at most uᵢ−4 untouched bases
contain a neighbour of this normal. An interior centre on a side
of that label contributes one already, from its other wing.
At sᵢ = 4 this exhausts the allowance, so the normal must be the
exception just described. This gives two filters.

1. For s₁ = 4 at most one side of label 1 contains an interior
   centre. Even one requires no repeated normal of label 1.
2. For i ≠ 1 with sᵢ = 4, we have p = 0. No interior centre
   lies on a side of that label. Nor can it occur twice among
   five untouched bases. By 051l this would require a pair of
   perpendicular rays in Hᵢ with the centre adjacent to one of
   them. The only such pair consists of axes of B.

## 4. Checking projection relations

Use the blocking rows of
[056e](056e-seven-through-thirty.md), with the geometric triangle,
square and log tests of
[056f](056f-thirty-rays-eleven-bases.md). For clarity, Rᵢ classes
join interiors having present normals in Hᵢ which are equal or
perpendicular. Give an interior weight one or two according to
its number of bases. Two members of a class have the same normal
when their signs of xⱼxₖ agree, where j and k are the other two
coordinates. Opposite signs require a pair of perpendicular normals.

* Start with each side's endpoints together. For a repeated normal
  join its two sides. No other two sides of the same label can join.
  Only one sign is allowed at a side normal. Require the extra
  interior neighbour from §3 as a disjunction over possible
  members of the class. Where an exception is allowed, require at
  least one such neighbour for each pair of side normals of label 1.
* At a side normal h write a for its number of centre mates and
  b for its number of bases. The weight w of the additional interiors
  of its class satisfies

      w + a ≤ 5−sᵢ,
      w + a + 1 + [i=1] ≤ min(6−b, 7−sᵢ−[i≠1]).

  The first is the unpaired bound in §3. Every additional
  interior contributes all its occurrences, since it is in no
  side of that label. The second follows from the k bound at h
  and the k sum on its extra pair with the axis. Tests of these
  upper bounds can use any subset of the additional interiors.
* Away from side endpoints, a class of label 2 or 3 can still
  only use a single sign and weight at most 5−sᵢ. For label 1
  there is also the paired group of D. Both members of the pair
  have extra interior neighbours by §1, so a mixed-sign class is
  required. Any class with both signs or weight greater than
  5−s₁ must use this group. At s₁ = 4 this includes every class
  containing an interior centre outside sides of this label.
  Merge the compulsory classes and allow a new mixed-sign relation
  only if both classes can still join the compulsory one.
* In a class of label 1 outside the sides of that label, bound
  the weight by u₁. In each octant it is at most u₁−3, and at
  most one octant attains this bound. These follow from the
  range bound u₁−4 of 051l and the fact that a group meets
  each untouched basis in at most one ray. For the paired group
  the four projected directions correspond to the four octants,
  as in 056f. Each sign has weight at most four by the k bounds
  on the private rays of D. These bounds also hold on unpaired
  groups, whose total weight is at most u₁−4.

Enforce at most one contact per disjoint pair among the nine
bases and D. Reserve the two pairs sharing a centre and the
contacts of D with sides of label 1 initially. Each new interior
perpendicularity uses a contact for every pair of bases of the
two rays. An additional neighbour of a side normal uses all
contacts between their bases in the same way. An interior
entering the compulsory paired group uses one contact with D
for each of its bases. In particular a repeated interior entering
that group uses **two** contacts.

## 5. Reproduction

Run in this directory with Python 3 and a C++20 compiler using
libstdc++.

    python3 -B three.py

[three.py](three.py) generates the two bowties as in §3 and the
five remaining words in all possible multisets. It identifies
orderings of the two bowties, the wings in each and the loose
bases, together with coordinate sign changes and the swap of
axes 2 and 3. Coordinate sign changes act by simultaneous xor on
the octants. The checker uses the build of [thirty.py](thirty.py)
with [three_star.hpp](three_star.hpp) and
[three_star_search.hpp](three_star_search.hpp) implementing §4.
The code retains one bit per basis of an interior to implement
the contact tests even when its bases have different labels.

| Interior triples g | Interior centres p | Interiors | Forms | Nodes | Unresolved leaves |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 18 | 13 | 4,312,605 | 0 |
| 0 | 1 | 17 | 46 | 2,872,909 | 0 |
| 0 | 2 | 16 | 91 | 621,172 | 0 |
| 1 | 1 | 18 | 210 | 43,803,333 | 0 |
| 1 | 2 | 17 | 890 | 17,950,765 | 0 |

All 1,250 forms close in 69,560,784 nodes. The run took about
nineteen minutes on one CPU.
