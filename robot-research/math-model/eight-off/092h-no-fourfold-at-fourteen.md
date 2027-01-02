# No fourfold ray at fourteen bases on twenty-nine rays

**Theorem, computer-assisted.** Use every perpendicular pair
and all fourteen geometric bases of a ray-critical KS system
of 29 distinct real rays in dimension three. **Each ray lies
in at most three bases.**

Thus the only bases remaining at multiplicity sum seven
have types **331 and 322**. Perpendicular threefold rays
must share a basis by [092c](092c-extra-pairs-through-twenty-nine.md).
There are at most six threefold rays. More exactly, with h
threefold rays the numbers of twice-used and private rays are
13−2h and 16+h, by counting the 42 slots.

## 1. Choosing the basis

By [057zk](../large-stars/057zk-two-large-stars.md) there is at most
one fourfold ray and no higher multiplicity. Suppose there is
one, X. By [091m](../cubic-zero/091m-forced-zero-through-twenty-three.md)
it has degree eight, with at least three of its eight mates
in another basis. No extra perpendicular pair uses X. Since
a basis has multiplicity sum at most seven by
[092e](092e-nine-at-fourteen.md), each of the four pairs at
X contains at most one shared mate and such a mate occurs
exactly twice.

Thus three or four bases have type 421. Use the notation of
[092g](092g-three-interior-bases.md). Among those bases take
one F = (X,Y,Z) minimising the number g of entirely interior
bases. Equivalently, maximise k(X)+k(Y)+k(Z), where k counts
bases missing the specified ray but meeting its perpendicular
plane. Of the nine bases disjoint from F, let sᵢ count those
having a ray in the plane of axis i. Then

    g = 9 − s₁ − s₂ − s₃ = 17 − k(X) − k(Y) − k(Z).

By 092g we have g ≥ 3. There are also three lower bounds on
the side counts.

* At X each shared mate outside F contributes its other
  basis to s₁. Thus s₁ ≥ 2.
* The private axis Z needs an extra neighbour by criticality.
  Its basis is a side in the third plane, so s₃ ≥ 1.
* The twice-used axis Y already has a shared mate X in F.
  Either it has an extra neighbour or it has a second shared
  mate by [046f](../winner-backup/046f-both-mates-and-high-rays.md).
  The second shared mate would belong to the other pair at
  Y, and its further basis would be a side. Thus s₂ ≥ 1.

Consequently **3 ≤ g ≤ 5**. The choice of F imposes the
same lower bound g on the interior count at every other 421
basis. At a 331 or 322 basis use only the lower bound three.

## 2. Finite check

Use the generator and residual search of 092g, including its
octant, identification and projection tests. The additional
rules are as follows.

1. Restrict the root to 421 and the side counts of §1.
2. At every ray of multiplicity at least two with no shared
   mate, require at least two extra neighbours. Otherwise
   delete it and all its private mates. At most 24 rays remain.
   If necessary prescribe its sole extra neighbour zero by
   [093](../forced-one/093-two-wings-at-twenty-four.md).
   Restoring the central ray at one and its mates at zero
   colours the system.
3. Enforce multiplicity sum at most five at each extra pair
   by 092c. Continue to require degree at most eight for
   multiplicity at least three by
   [030i](../active-extension/030i-twelve-at-any-order.md).
4. At any basis of multiplicity sum seven require the sum of
   its k values to be at most 17−g if it contains X, and at
   most 14 otherwise. Check this in generation and during
   completion. A lower bound for k at a ray is the sum of
   r−1 at its mates, plus the sum of r at its known extra
   neighbours, plus one per extra neighbour still needed.
   No basis away from the ray can count twice, since then
   that basis would contain the ray. At the root axes all
   neighbours are known.

| g | Words | Generator visits | Records | Nodes | Branch rows |
|---:|---:|---:|---:|---:|---:|
| 3 | 547 | 110,994,931 | 24,572,756 | 289,233,752 | 188,259,718 |
| 4 | 814 | 479,659,207 | 52,570,130 | 461,784,338 | 298,412,525 |
| 5 | 676 | 627,122,693 | 18,864,654 | 158,591,541 | 104,787,312 |
| Total | 2,037 | 1,217,776,831 | 96,007,540 | 909,609,631 | 591,459,555 |

No interval tests were reached and no cases remain. In the
archive of 092g this removes the remaining 4,504 fourfold
patterns, leaving **93,249** of the 97,753 incidence lists.
This counts structures without weighting by runtime.

## 3. Replay

Use [ranked_nine.py](ranked_nine.py) and [nine.py](nine.py)
with assertions, Bash and a C++20 compiler. The original run
partitioned the three inputs into 24, 60 and 25 batches.
Reassembling each multiset of words gives exactly the input
below. The generated C++ sources were compared byte for byte
with those used in the run.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/four.XXXXXXXX")
python3 -B ranked_nine.py four "$w"
for g in 3 4 5
do
    python3 -B nine.py 421 "$g" "$g" | "$w/ranked" 42129 stream | "$w/run14"
done
~~~

On each run the final generator total must match the record
count of the solver. The fourfold designation matters. Using
a minimum over **all** types of sum seven while testing only
a 421 root would leave a gap in the proof.
