# The nineteen-ray obstruction of 090h always projects

Take distinct real rays in dimension three with all geometric
bases and all perpendicularities. Suppose two compatible rays
x,y hit every basis except nine. Mark the rays perpendicular
to x or y in these nine bases, counting a mark per occurrence.
Suppose the unmarked rays with their multiplicities are the
nineteen-ray weighted support of
[090h](../matching-cuts/090h-three-repeats-fail-on-thirty.md).
This forces five marks.

**Theorem, exact small check.** The **whole system admits a
colouring**, regardless of its order and of the number of
bases through x or y. This allows all assignments of the
nineteen rays to the nine lists. Only the weighted support
in 090h is required, with no assumption that the last
eleven directions in that construction are present.

## 1. Which lists can occur

Use rays 0 to 18 in 090h, with 15,17,18 doubled. The rigidity
proof in 090h §3 uses only contacts on these nineteen rays
to force their placement. Their five geometric triples must
all occur among the nine bases. It leaves one occurrence
each of 0,1,2,3,4,15,17.

These seven must give three pairs and one singleton.
Indeed an empty list would allow eight hits by
[090g §2](../matching-cuts/090g-nine-bases-in-paths-and-cycles.md#2-reduction-to-weighted-paths-and-cycles),
whereas 090h §2 proves maximum independent weight seven.
The pairs are a matching of size three on the seven rays
using their perpendicularities.

    0 2     0 4     0 15    1 2
    1 3     1 17    3 15    4 17

There are eight such matchings.

## 2. Finite projection check

Apply [107zd §§2–3](107zd-projecting-a-choice.md). Use x
for a choice perpendicular to at least two of the three
pair normals. Try each of the three assignments of those
two normals. This forces x, the two marked mates at the
singleton and y, in that order. All cross products needed
are nonzero and the third pair normal is nonorthogonal to x.

Among the 24 trials, two have coincidences incompatible
with the prescribed roles of the rays. The other 22 each
admit an independent selection S consisting of x and choices
from the nine bases meeting all nine, satisfying

    (y × u) · (y × v) ≠ 0         for distinct u,v in S.

In fact every one of the 415 such selections passes this
test. Thus in each remaining basis through y one mate is
compatible with the whole of S. Mates in different bases
through y are automatically compatible, so this gives a
colouring. The argument does not require the markers to
have been assigned to prescribed bases through x or y.

For comparison, interchanging x and y gives 1,701 passing
selections, again at least one per placement, and six that
fail the test.

## 3. Replay

Run `python3 -B project_sharp.py` from this directory. The
[driver](project_sharp.py) uses [project_pair.py](project_pair.py)
and the exact arithmetic in
[nine_sharp.py](../matching-cuts/nine_sharp.py). The shared
verifier requires a passing projection in each orientation.
Earlier examples retain their stronger check that every
projection passes.
