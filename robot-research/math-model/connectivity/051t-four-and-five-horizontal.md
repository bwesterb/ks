# Completing the four- and five-horizontal tests

Use all perpendicularities and all geometric bases on a
finite set of distinct real rays in dimension three.

**Theorem, computer-assisted.** Suppose a family on at most
24 rays does not permit u to be zero. Then it has 24 rays,
and

* **every neighbour of u has degree three or four**,
* some mate of u has degree four,
* **exactly two** bases contain u.

A mate of u is a ray in a basis with u. The first claim
includes neighbours outside the bases. Every other ray is
in a basis and has degree at least three. In a colourable
24-ray family at most two rays can be forced to one.

This completes the conditional steps of
[051g](051g-low-degree-mates.md) and
[051j](051j-five-horizontal.md). The 23-ray result and the
bound of two forced ones also have independent proofs in
[057zzg](../large-stars/057zzg-always-assign-zero-on-23.md)
and [057zzag](../large-stars/057zzag-at-most-two-forced.md).

## 1. The input list

Use 051g §2 at order 23 and 051j at order 24. A hypothetical
degree-four mate at 23, or degree-five neighbour at 24,
is a pole v that cannot be one. Its neighbours H are
horizontal. In both cases **eighteen** rays are active.
At order 24 every vertex other than u belongs to a basis
and has degree at least three. This follows by deletion
and restoration using the 23-ray bound.

Use the 57 size-seventeen representatives from
[030c](../active-extension/030c-eighteen-nonorthogonal.md).
For a minimum active contradiction of size eighteen retain
all active triples and minimise the pair requirements,
using only pairs whose normals occur in H. Use the same
classification as [030e §2](../active-extension/030e-nineteen-companions.md).
The enumeration there allows a specified subset of the
pairs spanning v. Apply the horizontal tests to the
**565 graphs before** the final extension step, since
we also want a particular value on a horizontal ray.

Here is why the ten-context exception omitted from the
list cannot intervene. Its four terminals are distinct
pairwise nonorthogonal normals by
[091](../cubic-zero/091-ten-bases-forcing-zero.md).
At order 23 these would exhaust H, which has to contain
a perpendicular pair. At order 24 there is just one more
horizontal. It forms a perpendicular pair with one of
the four since v belongs to a basis. By 091 §§3–4 we can
give **any specified horizontal** zero while giving v zero.
For an old terminal choose a nonzero terminal string with
that terminal zero. For the new one choose its old partner
one. Both prescriptions extend. In particular u can be zero.

## 2. Counts

The smaller cases and the matching calculation are as in
051g and 051j. The size-seventeen rows are unchanged. The
following are the complete size-eighteen rows.

| Size of H | Pairs in H | Assignments | Surviving assignments | Extra-edge tests | Options |
|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 3,328 | 31 | 709 | 29 |
| 4 | 2 | 221 | 0 | 0 | 0 |
| 5 | 1 | 16,501 | 1,009 | 25,542 | 1,881 |
| 5 | 2 | 8,974 | 57 | 1,547 | 46 |

At four horizontals the assignments are filtered at depth
34, at five at depth one. At four, imposing all the
possible optional edges together still allows a colouring
with v zero and any specified horizontal zero. At five,
the optional-edge search of 051j takes 2,317 and 57 nodes
respectively. The first search has four terminal cases
requiring the interval test. All four are excluded. This
proves the degree bounds.

The upper bound of two bases through u now follows from
[057zzh](../large-stars/057zzh-two-wings-suffice.md).
One basis is impossible by
[057zzi](../large-stars/057zzi-one-wing-and-two-pairs.md)
since both mates have degree at most four. If there is
no such basis, colour after deleting u and give u zero.
The bound of two forced ones also follows by
[057zzs](../large-stars/057zzs-three-ones.md).

## 3. Reproduction

Use the order-seventeen logs of 030c and the six
order-eighteen logs of 030e. From the active-extension
directory, with assertions enabled, run

    python3 -B companions.py --logs /tmp/ks-companions/part{0,1,2,3,4,5} \
        --horizontal /tmp/ks-ctx17

The last argument may be replaced by all the pieces of the
order-seventeen log. This calls the existing checkers
[four_horizontal.py](four_horizontal.py) and
[five_horizontal.py](five_horizontal.py) with the reduced
input list of §1.
