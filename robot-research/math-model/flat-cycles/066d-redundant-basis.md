# A redundant basis costs at least 28 extra pairs

Take 29 or 30 distinct real rays with exactly twelve geometric
bases. Impose every perpendicular pair and every basis. Suppose
every ray belongs to one or two bases. Write E for the number of
perpendicular pairs outside all twelve bases.

Call a basis B redundant for uncolourability if omitting its
positive requirement leaves the family uncolourable. All its
perpendicular pairs remain. Suppose every ray of B occurs twice.

**Theorem.** If B is redundant, **E ≥ 28**. The following
refinements use the eleven remaining bases. Call the rays occurring
twice there centres and join two centres when a remaining basis
contains both. Isolated vertices in this graph are implicit.

| Rays | Centre graph | Necessary E |
|---:|---|---:|
| 29 | Triangle with a leaf | **28** |
| 29 | Triangle | **30** |
| 29 | Four-vertex path | **29** |
| 29 | Three-vertex path | **30** |
| 29 | Two disjoint edges | **31** |
| 29 | One edge | **32** |
| 29 | No edges | **33** |
| 30 | Triangle | **28** |
| 30 | Three-vertex path | **30** |
| 30 | One edge | **31** |
| 30 | No edges | **32** |

In particular, at **E ≤ 27** every basis in a ray-critical
uncolourable family under these hypotheses is essential. If a
basis has a ray occurring just once, delete that ray and colour
the rest. Restoring it as zero shows the basis is essential.
The theorem gives the other case.

At this same threshold **every basis of three ordinary rays has
a side in each plane**, using the language of
[056av](../base-types/056av-ordinary-interiors.md).
Indeed if there is no side in the plane normal to x in B, the
other two rays of the second basis through x are private and x
has no extra neighbours. In a colouring missing B, select x and
erase those two private rays. This would colour everything, so
B would be redundant.

## 1. The eleven required bases

In this section use multiplicities in the eleven bases. They cover
all rays. Call a ray private if it occurs once. The only omitted
triangle B now consists of three private rays x,y,z. Write

    w = 33−n,        E′ = E+3

for the number of centres and the number of extra pairs relative
to the eleven bases. In particular xy, xz, yz are extra pairs.
Every triangle containing a centre is listed. Thus a triangle in
the centre graph consists of a single common basis. The possible
centre graphs in the table follow since a square is impossible
and each centre occurs just twice.

Use k(v) for the number of listed bases containing a neighbour
of v and missing v. As in
[040d](../turn-count/040d-multiple-centre-mates.md), this equals
the sum of multiplicities at extra neighbours plus the number
of centre mates. Indeed an extra neighbour cannot share a listed
basis with a mate of v, since that mate would complete a triangle
with the extra pair and v. This would force two rays of B to
share a listed basis. Nor can two extra neighbours of v occur
together in a listed basis, since then it would contain v.

By [057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
the twelve geometric bases give at least six untouched bases at
every v. Thus on passing to eleven we have

    k ≤ 4 at centres,        k ≤ 5 at private rays,
    k ≤ 4 at x,y,z.

For the last bound, omitting a basis containing v leaves k(v)
unchanged. For each extra pair u,v outside B the common
perpendicular is absent, and

    k(u)+k(v) ≤ 7.

Indeed the lists of bases meeting the neighbourhoods of u and
v overlap exactly on the bases through u or v, giving union
size k(u)+k(v). The frame on u,v and their common perpendicular
is unlisted. At least four listed bases avoid all three planes by
the [frame lemma](../../lean-rules/TriangleRules/Frame.lean).

The same lemma gives
[Rule V at equality](../flat-continuation/031c-bases-and-ends.md)
at a centre u of k = 4. For another centre v nonorthogonal to u,
either a mate of v is perpendicular to u or a mate of u is
perpendicular to v. Otherwise five bases miss the neighbours
of u, and two of these contain v. Use the frame on u, the common
normal of u and v, and their third axis. It is unlisted, yet
at most three bases avoid the three planes.

## 2. At most three lost turns

Apply the comparison and turn argument of
[042c §§1–3](../three-bowties/042c-marked-comparisons.md) if
the centre graph has maximum degree one. Otherwise use its
extension in 040d. All their upper bounds on a local cost remain
valid if we compute the maximum turn reward **before** excluding
turns in B. Here are the details of the adjustment.

* In the comparison argument, any conflict is still a blocker
  pair, since every edge of B is counted among the extra pairs.
  Disjoint listed bases still have at most one contact. Every
  extra pair gives a contact per choice of incident bases, since
  two such bases could intersect only at their common perpendicular.
  For an edge of B this would put two rays of B in one listed
  basis. The additional contacts from adjacent centres are
  unchanged. Thus the formula for the number of disjoint pairs
  without contact is unchanged with E′ as the extra count.
* Use the local estimates of 042c §5 and 040d §2 with the same
  marks and transfers. In the notation of those sections let m
  count extra neighbours and q the centres among them. The
  pairwise k bound holds for every comparison involving a centre.
  Thus all the restrictions on boosts of centre blockers are
  unchanged. At private m = 5, at m = 4 with q = 1, or at m = 3
  with q = 2, one has k = 5, so every blocker has k ≤ 2 as
  before. For the other private rows the checks already allow
  all single and double marks consistent with the angle rule.
  The two blockers from B at one of its rays occupy different
  open quarters, so the common-quarter choice at m = 3 still
  exists. Two perpendicular extra blockers are covered by the
  same closed angular boxes.
* Omit turns through two centre mates in the same basis as in
  040d. Every other matched turn has nonorthogonal ends, except
  possibly the turns of B. Drop the latter from the matching.
  Each loses at most 18000 and there are at most three. For every
  retained turn the proof with reserves in 042c §1 works verbatim.
  In particular the supplies at the two ends of the turn are
  listed bases. Thus the cost of using the original local
  estimates is an additional **54000** on the upper side of
  the global estimate in units of 10⁻⁷.

## 3. Evaluation

The degree estimates in 042c §4 and 040d §3 use Rule V only
at centres. In [040b §5](../turn-count/040b-turns-and-the-fourth-harmonic.md)
the upper bound eleven on the k sum in a listed basis with one
centre still holds. Each of the nine disjoint bases supplies at
most one contact, and the basis through the centre contributes
two to the sum. In 040d §3 the six private extra neighbours of
three full centres are still pairwise nonorthogonal. In particular
a triangle containing a centre cannot be the omitted B. Thus all
the bounds on the sum of residual centre costs and private
corrections in those sections still apply.

Let L be the corresponding eleven-base bound in the opening
table of 042c or 040d. Those proofs give a strict contradiction
at E′ = L−1. They bound the right side by an affine function of
E′ with slope 73990, with the remaining bounds independent of
E′. The additional 54000 is smaller than one step. Therefore

    E′ ≥ L−1,          E ≥ L−4.

For the triangle with a leaf the margin at E′ = L−1 = 30
in 040d §3 is 58025. Even after paying for three lost turns
there is a contradiction there, so E ≥ 28. This gives the table.
