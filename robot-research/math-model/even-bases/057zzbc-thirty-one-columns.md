# Binary incidence rank after puncturing through 31 rays

**Theorem, computer-assisted.** The binary incidence matrix of
all bases of any real three-dimensional KS system on at most
31 rays retains full row rank after deleting any one column.
An arbitrary sublist of the bases has the same property.

**Corollary.** Through 30 rays one may delete **both columns
of any perpendicular pair** without losing row rank, including
a pair with no listed completion. In particular every choice
of basis parities extends with the two bits of a perpendicular
pair prescribed independently. Through 31 rays the same holds
for pairs having a completion in the set.

Indeed, if both columns are deleted and a dependence appears,
the corresponding old row sum is supported on that pair. By
the theorem and [057zzaq](057zzaq-full-binary-rank.md) both
entries must be one. Complete the pair to an orthogonal triple,
adjoining its third ray if necessary. This still gives a KS
system on at most 31 rays, since any colouring would restrict
to the original one. Add the row of this triple to the sum,
obtaining the unit vector at the third ray, a contradiction.

The same argument iterates. In a KS system on at most 29
rays a binary sum of basis rows cannot have support consisting
of three distinct coplanar rays including a perpendicular pair.
Complete that pair, if necessary, with one new ray. Add the
completion row to the sum. The two remaining rays are
perpendicular, now excluded through 30 rays by the corollary.

In terms of the binary kernel of the incidence matrix, choose
any basis of the kernel and label each ray by its column of
kernel values. Through 30 rays these labels are nonzero,
differ on every perpendicular pair and sum to zero in every
orthogonal triple. The no-loss result concerns the linear
parity equations alone. It does not assert that a KS colouring
exists.

## 1. Required supports

By [057zzbb](057zzbb-deleting-one-column.md) we need only
consider a KS system with 31 rays. A dependence after deleting
a column at x gives an incidence sum supported at x. Take
such a sublist of minimum size. Its rows are independent, and
[057zzba](057zzba-single-bit.md) leaves two possibilities.

* It covers 31 rays. The counting argument of 057zzba still
  gives odd t ≤ 25 for its number of bases. In the generation
  allow x to occur five times as well as once or three times.
* It covers 29 rays and consists of nineteen bases, using x
  once and each other covered ray twice. Call the two other
  rays y,z and the 29 covered ones old.

Use the [profile generator](singleton.cpp), the
[affine search](singleton_extensions.cpp) and the
[obstruction search](singleton_obstructions.py) of 057zzbb.
For a sign assignment let U contain the unlisted covered pairs
which might still be perpendicular. For any proposed colouring
of the listed bases, a selected pair or an all-zero triangle
is an obstruction. Branch on every way to produce one such
obstruction to one still viable colouring. Continue until all
colourings are obstructed. Reject a branch that creates a
four-cycle. As in 057zzbb, if an uncolourable realisation
existed, some emitted partial graph would be realisable.

For full support all obstructions come from U. The actual
profile counts are

| Bases | Occurrences of x | Fourfold rays | Lists |
|---:|---:|---:|---:|
| 21 | 1 | 1 | 517,395 |
| 23 | 1 | 4 | 23,243 |
| 21 | 3 | 0 | 480,543 |
| 23 | 3 | 3 | 465,182 |

Among these 1,486,363 lists, 577,795 pass the path equations.
The affine search tries 23,249 assignments, keeping 16,961.
The obstruction search visits 22,823 states and emits 2,583
distinct labelled graphs.

## 2. Two added rays without a common basis

Use the 5,091 sign assignments of 057zzbb on the nineteen-base
profile. Set both y,z to zero. Any perpendicularity between
them is then harmless. Through each added ray its bases give
a matching of old pairs in U. No pair can occur in both
matchings by unique completion. If one matching is empty,
[057zzbb](057zzbb-deleting-one-column.md) gives a colouring
with both added rays zero, since there is no basis through
both.

Enumerate all two nonempty matchings. Assign the first used
pair to y by symmetry. Insert their edges and the two edges
from each pair to the corresponding added ray. Retain the old
colourings meeting each matched pair exactly once. Now branch
only on old obstructions, as in 057zzbb. The two matchings
are recorded separately in the state key. The search visits
510,629 states and emits 151,012 distinct labelled graphs.

## 3. Two added rays with a common basis

There is now a unique basis (a,y,z) using both added rays.
The [joint search](singleton_joint.cpp) branches on a among
the 29 old rays. Extend every old colouring in all ways on
this basis. If a has bit one both y,z have bit zero. If a
has bit zero one of y,z must be chosen.

An additional neighbour i of y or z must be an old ray
other than a. It cannot be adjacent to a in the listed old
graph or have a common listed neighbour with a. The former
would give two completions of the pair at a and the added
ray. The latter creates a four-cycle. Call the remaining i
eligible. For two distinct eligible i,j test the following
necessary conditions, using D for the oriented dot products.

* If both meet y, or both meet z, their projections onto the
  plane perpendicular to a are collinear. They have no common
  old neighbour and cannot form a listed old edge, which
  already has a completion. In any old basis (a,u,v) require

      D_ui D_vj = D_uj D_vi.

* If they meet different added rays, the two projections
  are perpendicular. The two components along a are both
  nonzero by distinctness from y,z. Require

      D_ij = D_ai D_aj ≠ 0,       D_ui D_uj = −D_vi D_vj.

Only known signs and zeros enter these tests. They are
necessary even when the unspecified pairs acquire additional
perpendicularities.

Record the following ways to obstruct each extended colouring.

1. An old pair or triangle as in §1.
2. A selected added ray and a selected eligible old neighbour.
3. An all-zero triangle of one added ray and two eligible
   neighbours. Their old pair must be in U.

This is exhaustive. A new basis containing both added rays
or containing a and one added ray would duplicate a completion.
The search branches on an entire obstruction at once, checking
compatibility of all added edges by the preceding rules.
Interchanging y,z preserves the initial set of colourings, so
symmetric states are identified. If a partial graph already
obstructs every colouring while one added ray, say z, still
has only its neighbours a,y, this branch is impossible by
057zzbb. Indeed take an old colouring extended with y zero
and set z to the complement of the bit of a. This colours the
partial graph. All other fully obstructed branches are emitted.

With all 5,091 sign assignments and 29 choices of a this
visits 4,628,668 states. It excludes 387,298 terminal states
by 057zzbb and emits 1,637,587 partial graphs, retaining any
repetitions between separate searches.

## 4. Final checks

The [sign verifier](singleton_signs.cpp) checks each emitted
graph by the path, expansion, order and integer log tests of
057zzba. Its array size now permits 31 rays. The joint case
uses up to 17 free signs, so the verifier's assertion on this
quantity is relaxed to 20. The degree-two orientation argument
still applies. In the case of two separate matchings, y,z are
nonadjacent in the partial graph. In the joint case both have
at least three neighbours in every emitted graph. In all cases
the neighbours of each degree-two ray have degree at least
three, also checked directly.

| Search | Path signs | Basis signs | Order | Log rows | Left |
|---|---:|---:|---:|---:|---:|
| Full support | 1,858 | 226 | 13 | 486 | 0 |
| Two matchings | 90,442 | 10,978 | 165 | 49,427 | 0 |
| Common basis | 1,603,803 | 20,680 | 275 | 12,829 | 0 |

This completes the proof. It also shows that any realization
of the bare nineteen-base profile remains colourable on adding
any two rays. In the absence of a joint basis both new rays
can simultaneously be set to zero.

Run from this folder, with assertions enabled and a C++20
compiler supporting unsigned 128-bit integers.

```sh
for name in singleton singleton_signs singleton_extensions singleton_joint
do
  g++ -std=c++20 -O3 "$name.cpp" -o "/tmp/$name"
done
/tmp/singleton support31 | /tmp/singleton_extensions | \
  python3 -B singleton_obstructions.py | /tmp/singleton_signs
/tmp/singleton exception > /tmp/nineteen.g6
/tmp/singleton_extensions < /tmp/nineteen.g6 | \
  python3 -B singleton_obstructions.py dual | /tmp/singleton_signs
/tmp/singleton_extensions signed < /tmp/nineteen.g6 | \
  /tmp/singleton_joint | /tmp/singleton_signs
```

All three checks should have empty standard output and the
counts above on standard error.
