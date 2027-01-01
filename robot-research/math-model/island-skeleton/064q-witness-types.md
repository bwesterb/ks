# Three witness bases for a five-ray selection

Throughout, take real rays in dimension three with all
perpendicularities and a list of orthogonal triples.

Suppose an independent selection of five meets all but one
listed basis F in an uncolourable system. By
[064p](064p-blockers-by-octants.md) and
[064v](064v-no-double-blocker.md), exactly one selected
ray blocks each axis and the other two selected rays are
interior. Write A,B,C for the blockers and D,E for the
interiors. A blocker is perpendicular to its axis. An
interior is nonorthogonal to all three axes.

**Hand reduction.** We can mark three more listed bases,
one at each blocker, disjoint from F. Their intersection
graph is a forest. If it has t edges then the five selections,
F and the three marked bases use exactly **14−t distinct rays**.
There are 19 formal types in the table below. One is impossible
by strict descent and one is excluded by
[064o](064o-three-points-on-one-conic.md).

Types [0](064ze-one-common-interior.md),
[1](064zc-two-intersecting-witnesses.md),
[2](064zg-the-third-witness-points-back.md),
[3](064zi-the-last-blocker-uses-b.md),
[4](064zk-the-third-witness-uses-both.md),
[5](064x-two-reciprocal-blockers.md),
[6](064z-a-chain-of-three-witnesses.md) and
[7](064za-two-witnesses-using-the-interiors.md) are excluded.
All these exclusions are by hand, using
[064zzk](064zzk-two-tests-for-the-third-witness.md) for type 4. In particular **t ≤ 1 and at least 13 different
rays occur**. Moreover **no projected right angle among
A,B,C is possible**, even without requiring a listed basis
for it. Such an angle and witnesses at the other two blockers
would suffice for one of these eight exclusions.

Type 8 is excluded in [064zl](064zl-a-return-to-the-first-interior.md).
Type 9 is excluded in [064zn](064zn-a-return-to-the-second-interior.md).
Thus any intersection of the marked bases requires type 10.
By [064zp](064zp-intersecting-witnesses-force-positive-signs.md)
such an intersection requires **(A·B)(B·C)(C·A) > 0**.
After orienting for positive inner products, the projected
angles at both meeting blockers are acute by
[064zr](064zr-the-two-meeting-blockers.md).
[064zt](064zt-no-intersecting-witnesses.md) excludes this
last case. Thus **the three witnesses are pairwise disjoint**,
and the five choices, F and the witnesses require **fourteen
distinct rays**. Only the six formal types 12 through 17 remain
at this step.

By [064zj](064zj-axes-are-free.md), dropping any nonempty
subset of A,B,C must already fail on their stars with
the other selections kept and no axis prescribed.

For type 17, [064zm](064zm-one-arrow-on-a-conic.md) rules out
two sign cases when the three blockers have positive mutual
products after orientation.
[064zo](064zo-one-arrow-forces-positive-signs.md) rules out a
negative product of the three overlaps in type 17.
[064zq](064zq-eliminating-the-one-arrow-type.md) excludes the
remaining case of type 17. Thus **at most one blocker** has
perpendicular projections of the two interiors, even without
requiring listed bases for these right angles.

[064zs](064zs-two-uses-of-the-same-pair.md) excludes type 15.
A blocker and an interior cannot project perpendicularly
at both other blockers.

[064zzb](064zzb-no-cycle-with-one-repeated-interior.md)
excludes type 12. Together with type 11, this rules out
a directed three-cycle in which each blocker uses the
next blocker and one interior for a projected right angle.

[064zw](064zw-the-same-blocker-and-different-interiors.md)
excludes type 16. Even with different interiors, two other
blockers cannot both use the same blocker. Thus only **types
13 and 14** remain after these exclusions. Their arrows give
a path through all three blockers, ending at the unique
blocker where the two interiors project perpendicularly.

[064zzd](064zzd-no-path-using-the-same-interior.md)
excludes type 13. Only **type 14** remains at this point.
The path must use a different interior for each of its
two arrows.

[064zy](064zy-the-path-with-different-interiors.md) gives
four two-star comparisons for type 14. The case T > 0 is
excluded by [064zy1](064zy1-positive-parameter-on-the-path.md)
and [064zy3](064zy3-two-triples-suffice.md), using the
B,C,D test in [064zy2](064zy2-three-tests-on-the-path.md).

The remaining sign T < 0 is excluded by
[064zzf](064zzf-negative-parameter-on-the-path.md).
This finishes the table. See
[064zzh](064zzh-six-for-one-miss.md) for the combined
theorem, consequences and hand proofs of all seven
original computer checks.

## 1. Choosing witnesses

By [064m §1](064m-five-for-one-miss.md) we can choose a
basis at A in which the other two slots are blocked by two
different selected rays P,Q other than A. If no such basis
existed we could replace A by its axis and choose unblocked
slots at A. Call the chosen basis a witness at A. Its
slots are exactly

    A,  [A,P],  [A,Q],       where [U,V] is the common normal.

In particular it gives the right angle

    APQ   meaning   (A·A)(P·Q) = (A·P)(A·Q).                      (1)

These slots do not include an axis. The axis at A has no
other blocker, and the other axes are nonorthogonal to A.
Choose witnesses at B,C too.

Two witness bases can only meet at the common normal of
their centres. **All three cannot meet there.** Otherwise
all three centres are in a plane with normal H, their shared
slot. The third slot at each centre in that plane must be
blocked by D or E. It cannot be blocked by another centre,
since perpendicularity within the plane determines its
partner uniquely. A single interior blocking two of these
three different slots would be H, perpendicular to A. This
is impossible with only two interiors.

Nor can the three witnesses meet each other at three different
slots. Such slots would be pairwise perpendicular, and the
first two would determine the third, making two witnesses
coincide. Thus the intersections form a forest. The six
noncentral slots are outside the five selections and F.
Exactly t repetitions occur, giving the count.

Whenever two witnesses meet, choose the centre of each as
the blocker at the other's shared slot. This can be done at
every intersection simultaneously since no slot is shared
three ways. Conversely, if two witnesses use each other's
centres in (1), they both contain the common normal. Thus
**mutual uses record exactly the intersections**. Each of
the remaining 6−2t slots has a perpendicularity to a selected
ray in addition to its witness basis.

## 2. Table

Choose one word as in (1) at each of A,B,C. Right angles
on the same unordered triple cannot occur at two vertices.
Indeed on unit representatives (1) makes |P·Q| strictly
smaller than both |A·P| and |A·Q|.

The table is up to permutations of A,B,C and exchange of
D,E. The numbers at left are labels for reuse in further
arguments. Right angles other than the chosen three may hold.

    Type     A     B     C      t

      0     ABC   BAD   CAD     2
      1     ABC   BAD   CAE     2
      2     ABC   BAD   CBD     1
      3     ABC   BAD   CBE     1
      4     ABC   BAD   CDE     1
      5     ABC   BCD   CBE     1
      6     ABC   BCD   CDE     0
      7     ABC   BDE   CDE     0

      8     ABD   BAE   CAD     1
      9     ABD   BAE   CAE     1
     10     ABD   BAE   CDE     1

     11     ABD   BCD   CAD     0
     12     ABD   BCD   CAE     0
     13     ABD   BCD   CDE     0
     14     ABD   BCE   CDE     0
     15     ABD   BDE   CBD     0
     16     ABD   BDE   CBE     0
     17     ABD   BDE   CDE     0
     18     ADE   BDE   CDE     0

Here is a short way of generating the list.

* If a word uses both other centres, call it ABC. Neither
  remaining word may use both other centres. If both use A
  we get 0,1. If just one uses A call it BAD. The last uses
  B or neither, giving 2–4. Otherwise, when B,C use each
  other they must take different interiors, giving 5. This
  leaves 6,7.
* Otherwise draw an arrow for every use of a different
  centre among A,B,C. Outdegrees are at most one. A mutual
  pair forces ABD,BAE since the interiors must differ. Up
  to symmetry this gives 8–10. A directed triangle has
  either one or two interior labels, giving 11,12. Two
  arrows without a mutual pair give a path (13,14) or a
  common target (15,16). One or zero arrows give 17,18.

In type 11 the unit overlaps satisfy

    |BD| < |AD|,    |CD| < |BD|,    |AD| < |CD|,

where |UV| denotes |U·V|. So this type is impossible. Type 18
is exactly the common-pair case of 064o.

## 3. Geometric data to pass on

One can reconstruct the witness rays from the five selections
alone. A necessary test for the existence of F is

    1 − (A·B)² − (B·C)² − (C·A)² − 2(A·B)(B·C)(C·A) ≥ 0           (2)

using unit representatives. In F coordinates the left side
is (A₂B₃C₁ − A₃B₁C₂)². In particular, if ABC holds and
α = |A·B|, β = |A·C|, then

    α² + β² + 3α²β² ≤ 1.

If a witness meets both others, ABC is compulsory at
the central one after naming it A.

There is also a coplanar reduction. Suppose A,B,C are
in a plane with normal H. Any witness using a different
blocker must contain H. If two witnesses meet, the third
must use only D,E. The table then gives **type 10**. In
that case use a unit H and write

    D = A+dH,     E = B+eH

after rescaling D,E. Indeed D and E block the nonshared
slots of the first two witnesses. For a unit vector W in
the plane perpendicular to C, meaning W in span(A,B)
and W·C = 0, CDE becomes

    de = −(W·A)(W·B).

If the three witnesses are disjoint, at most one of them
uses a different blocker. Only type 17 remains after 064o.
Thus for coplanar blockers only types **10 and 17** need
be considered.

[064zb](064zb-three-blockers-span.md) now rules out both
coplanar cases by hand. Hence A,B,C span in every remaining
case.
