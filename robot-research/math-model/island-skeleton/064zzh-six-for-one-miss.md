# Six selections are needed to miss just one basis

**Theorem, by hand.** Take any finite set of distinct
real rays in dimension three. Impose all perpendicularities and
any list of required orthogonal triples. If the system is
uncolourable, every set of pairwise nonorthogonal rays meeting
all but one required basis has **at least six members**.

Equivalently, take five pairwise nonorthogonal centres.
Allow arbitrarily many bases at each centre, plus **one
arbitrary additional basis**. There is always an independent
selection meeting every listed basis. That selection may
change the values of the original centres.

There is no bound on the number of rays or bases. This improves
[064m](064m-five-for-one-miss.md) by one. The argument uses
geometry in dimension three. No enumeration of systems,
subdivision of parameter boxes or automated polynomial
check is needed. The hand proof is long. The table in §1
and the seven replacements below give its reading order.

The constant six is sharp. In [097](../six-choices/097-six-is-sharp.md)
six independent rays meet 90 of 91 required bases. The
construction needs 177 rays. It leaves room for a stronger
bound at small orders.

## 1. Proof and dependency guide

An independent selection means that no two chosen rays are
perpendicular. It is a colouring exactly when it meets every
required basis, since it meets each at most once.

Suppose S is independent, misses only F and has size at most
five. By 064m we only need the case of five. Each axis of F
has a blocker in S, a ray perpendicular to it, or we could
add the axis. Each selection blocks at most one axis.
Call a selection with no axis blocked an interior.

1. By [064p](064p-blockers-by-octants.md) at least one
   interior is present. If just one is present the blockers
   split 2,1,1 and [064v](064v-no-double-blocker.md), including
   [064t](064t-positive-blockers.md), gives a colouring.
   Thus the only case to consider has three single blockers
   A,B,C and two interiors D,E.
2. At A, try replacing it by its axis. In each now missed
   basis through A choose one of its other two slots. These
   choices are mutually compatible across different pairs
   in A⊥ and compatible with the new axis, as proved in
   [064m §1](064m-five-for-one-miss.md). So at some pair
   both slots must be blocked by remaining selections P,Q.
   These are distinct. Their projections to A⊥ are
   perpendicular. In symbols,

       APQ     means     (A·A)(P·Q) = (A·P)(A·Q).

   Choose such a witness also at B and at C. The right
   angle on any three selections is unique when it exists,
   by strict descent in absolute overlaps.
3. [064q §2](064q-witness-types.md) lists the nineteen
   possibilities up to relabelling. The following table
   gives the exclusions. A source may refer to other
   lemmas for the geometric tests it uses.

| Types | Reason for the split | Exclusions |
|---|---|---|
| 0–4 | One blocker uses both other blockers, with at least one return | [0](064ze-one-common-interior.md), [1](064zc-two-intersecting-witnesses.md), [2](064zg-the-third-witness-points-back.md), [3](064zi-the-last-blocker-uses-b.md), [4](064zk-the-third-witness-uses-both.md) |
| 5–7 | Both other blockers used, with no return | [5](064x-two-reciprocal-blockers.md), [6](064z-a-chain-of-three-witnesses.md), [7](064za-two-witnesses-using-the-interiors.md) |
| 8–10 | Two blockers use each other | [8](064zl-a-return-to-the-first-interior.md), [9](064zn-a-return-to-the-second-interior.md), [10](064zt-no-intersecting-witnesses.md) |
| 11–12 | A directed cycle of three blockers | [11 by strict descent](064q-witness-types.md), [12](064zzb-no-cycle-with-one-repeated-interior.md) |
| 13 | A path using the same interior twice | [064zzd](064zzd-no-path-using-the-same-interior.md) |
| 14 | A path using different interiors | [064zy](064zy-the-path-with-different-interiors.md) with [positive T](064zy1-positive-parameter-on-the-path.md) and [negative T](064zzf-negative-parameter-on-the-path.md) |
| 15–16 | Two blockers use the same third blocker | [15](064zs-two-uses-of-the-same-pair.md), [16](064zw-the-same-blocker-and-different-interiors.md) |
| 17–18 | At least two blockers use both interiors | [17](064zq-eliminating-the-one-arrow-type.md), [18](064o-three-points-on-one-conic.md) |

In the last open case, type 14, the words are ABD, BCE,
CDE. The parameter T of 064zy has the sign of a nonzero
inner product after orientation. So the two sign cases
exhaust that row. This finishes the proof.

### Hand proofs replacing the original calculations

For the seven places below follow the main case proof up
to its indicated inequality or test, then use the linked
replacement. The early parts of the original case proofs
remain necessary.

| Type | Part of original argument | Replacement |
|---:|---|---|
| 4 | 064zk §7 after the A,B,E test and §8 | [064zzk](064zzk-two-tests-for-the-third-witness.md), then 064zk §9 |
| 8 | 064zl §6 after the first two paragraphs, and §7 | [064zzm](064zzm-a-factor-for-the-first-return.md) |
| 9 | 064zn §6, larger y | [064zzj](064zzj-a-single-interval-for-the-second-return.md) |
| 9 | 064zn §§2,7, coefficient signs | [064zzl](064zzl-signs-for-the-second-return.md) |
| 14 | Last positive case of 064zy1 | [064zy3](064zy3-two-triples-suffice.md) |
| 17 | 064zm2 after inequality (3) in §3 | [064zzi](064zzi-a-discriminant-for-one-arrow.md) |
| 18 | 064o §7 | [064zzo](064zzo-hand-inequalities-on-the-conic.md) |

For a shorter application of the theorem see
[096](../two-misses/096-four-centres-and-two-bases.md).
It improves the next two selection sizes and gives the
[shared-ray bound](../two-misses/096c-a-bound-on-shared-rays.md).

## 2. Numerical and deletion consequences

Write T here for the number of listed bases, and r(x) for
the number containing x. Since the bases met by different
members of S are disjoint as lists, in any uncolourable
system we have

    Σ r(x) ≤ T−2      for independent S of size at most five,
    Σ r(x) ≤ T−3      for independent S of size at most three.

Both sums run over S. The second inequality is 064m.
The later 096 improves it to T−4.
Thus five independent rays of multiplicities 3,3,2,2,2
are impossible at thirteen bases, and 4,3,2,2,2 are
impossible at fourteen.

The following intermediate equality condition is used to
exclude equality for four in 096.
If **four** independent rays sum to T−2, every other
ray occurring in a basis is perpendicular to at least
one of them. Otherwise adding that ray increases the sum.
In particular all six slots of the two missed bases must
be blocked. If every ray is covered, those four form a
maximal independent set and their degrees sum to at least
the number of remaining rays.

For a ray-critical system delete any ray v and take any
colouring of the remainder. Restore v at zero. At least
one base through v is now missed. If just one is missed,
the colouring has at least six ones. In particular **every**
colouring after deleting a ray of multiplicity one has at
least six ones. This also applies after deleting any one
required basis while retaining all perpendicularities,
whenever the relaxed system admits a colouring.

The bound does not yet exclude a system on thirty rays.
It also does not claim that six is attainable. For comparison,
the minimum in the [checked Conway–Kochen 31 example](064-one-failure-generators.md)
is nine for a single missed geometric basis.

## 3. Optional cross-checks

Run in this directory with assertions enabled and SymPy
available. These alternative checks supplement the geometric reductions
in the linked proofs. They do not enumerate candidate
KS systems.

~~~bash
set -e
for check in conic_check third_witness return_signs opposite_ratios second_signs witness_box path_tests
do
    python3 -B "$check.py"
done
~~~

The box calculations give the following leaf counts.
All four now have direct alternatives for
[type 4](064zzk-two-tests-for-the-third-witness.md),
[type 9](064zzj-a-single-interval-for-the-second-return.md),
[type 14](064zy3-two-triples-suffice.md) and
[type 17](064zzi-a-discriminant-for-one-arrow.md).

| Type | Program | Boxes | Maximum depth |
|---:|---|---:|---:|
| 4 | [third_witness.py](third_witness.py) | 1,683 | 26 |
| 9 | [witness_box.py](witness_box.py) | 15,871 | 21 |
| 14 | [path_tests.py](path_tests.py) | 518 | 25 |
| 17 | [opposite_ratios.py](opposite_ratios.py) | 5,616 | 38 |

The other scripts check polynomial signs or identities in
[064o](064o-three-points-on-one-conic.md),
[064zl](064zl-a-return-to-the-first-interior.md) and
[064zn](064zn-a-return-to-the-second-interior.md).
All seven were run again when assembling this note.
None is required by the hand route in §1.
