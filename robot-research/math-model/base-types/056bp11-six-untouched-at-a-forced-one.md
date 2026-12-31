# A forced one in ten geometric bases misses six entire bases

Use a finite union of exactly ten geometric bases of real
rays in dimension three. Require one selection per basis
and at most one on each perpendicular pair. Suppose a ray
u belongs to the union and must receive one. A ray is
private if it occurs in one basis, ordinary if in two.

**Theorem, computer-assisted.** At least **six** bases
contain neither u nor a neighbour of u. In particular
if u is ordinary it has at most two perpendicular neighbours
outside its bases. If u is private it has at most three.

The argument works by hand through order 26, up to results
used as input. For larger orders the finite calculation uses
the projection sweep of
[057zg](../azimuth-order/057zg-two-ray-multiplicities.md)
with several of its restrictions removed. Here the only assumption on colourings is
that u at zero is impossible.

## 1. Neighbours in the horizontal plane

Call neighbours of u horizontal. By
[056bp5](056bp5-two-wings-at-most.md) the multiplicity q of u is one or two.
Every horizontal belongs to exactly one basis. Otherwise
select it on the at most eight bases outside those through
it by [027c](../zero-arcs/027c-nine-required.md), giving u
zero. In particular the 2q horizontal mates of u are
private. Call the other a horizontals unpaired. Their
bases Bᵧ are distinct since any perpendicular pair of
horizontals makes a basis through u. This leaves

    t = 10−q−a

untouched bases as in the theorem. Call their slots anchors.

Every unpaired horizontal y must have a neighbour outside
Bᵧ other than u. Indeed delete Bᵧ. The remaining nine bases
admit u zero by
[057c](../type-costs/057c-one-and-two-terminal-table.md).
If Bᵧ is missed restore y. Any such extra neighbour z
occurs only in untouched bases. Indeed z is nonhorizontal.
If orthogonal to any other horizontal, z and u would be
two common perpendiculars.

Apply [051l](../connectivity/051l-quadrant-switches.md)
or [056y §1](056y-the-cost-of-a-common-mate.md) towards u.
These arguments require only impossibility at u zero.
For each unpaired horizontal y the number of anchor
occurrences perpendicular to y is
at most t−4, counting repeats separately.
Hence if there is an unpaired y then t ≥ 5.

At t = 5 each unpaired horizontal y has just one
extra neighbour z besides u. It is private, and both
mates at Bᵧ are private as well since any further occurrence
would use another anchor in that group. Thus there are
5−q disjoint all-private bases Bᵧ. Their z are distinct.
Each paired horizontal must also have an extra neighbour.
Otherwise omit its basis, give u zero and restore the
horizontal if missed. Such extra neighbours too occur in
untouched bases.

Use the five-untouched bounds of 051l. Among the fifteen
anchor occurrences at most p ≤ q rays repeat, each twice
in a separate paired group of weight five. The total
number of rays is consequently

    n = 1+2q+3(5−q)+15−p = 31−q−p ≥ 27.

In the equality case t = 5, use the projection order of
[057zf §2](../azimuth-order/057zf-six-untouched-bases.md).
As in 057zg §3, the positions of the fifteen anchors have
quadrants 0,1,2,3 in cyclic alternation starting at position
zero. A paired group occupies between two and five successive
positions.

## 2. Checking the five untouched bases

Use the orders and checker of 057zg with these changes.

1. Keep q = 1,2 with each paired group having weight at
   least two. The layout generator's preliminary bound
   on the number of rays cannot remove such a layout.
2. As there, merge any allowed subset of the repeated
   positions. Attach no bases to the paired horizontals.
   Choose exactly 5−q distinct singleton positions for
   the extra neighbours z. For each of them attach one
   unpaired horizontal y and one basis Bᵧ with two new
   active options. These new options project in opposite
   directions on the line of z when oriented towards u.
3. Keep the tests for squares, additional triangles and
   signed directions. Drop the cycle test and the additional
   criticality, degree, basis count and untouched-basis
   bounds from 057zg §§4–5.
4. Only try to block selections with u zero. As in 057zg
   choose one mate per pair of horizontals and a slot in
   each untouched triple. At y choose y itself if z was
   missed. If z was selected take one of the two new
   options. Each such selection needs a blocking edge
   between active rays. Branch and use the orientation
   tests as in 057zg. All arguments in this step use just
   these selections and the geometry of the family.

Run the [program](forced_five.cpp) here with assertions
enabled. It uses [more_sweep.cpp](../azimuth-order/more_sweep.cpp)
from 057zg, in particular the probes at u zero followed
by propagation using cones of directions for the survivors.

    g++ -std=c++17 -O3 -march=native forced_five.cpp -o /tmp/forced-five
    python3 -B ../azimuth-order/more_orders.py | /tmp/forced-five

| q | Forms at p = 0 | At p = 1 | At p = 2 | Structural | Probe | Cones | Left | Nodes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 126,280 | 2,310 | 0 | 0 | 128,576 | 14 | 0 | 3,547,470 |
| 2 | 134,083 | 3,260 | 40 | 60 | 137,292 | 31 | 0 | 2,333,416 |

No form survives. The structural, probe and cone columns
count forms first excluded at each stage. The C++ check takes
about 13 CPU seconds on one core.

## 3. Other multiplicities and the equality case at 25 rays

For every covered z distinct from u we have the further bound

    r(z) ≤ t−4.

Indeed horizontal z are private. At a nonhorizontal z use
056y §1. If its common perpendicular y with u is absent or
an extra neighbour of both, this already gives the result.
If y is a mate of u, delete that basis. The remaining nine
geometric bases forbid selection at y since it would restore
the basis with u zero. So
[056bp10](056bp10-no-threefold-horizontal.md) gives r(z) ≤ 2.
Here z cannot belong to the deleted basis.

Finally suppose y is unpaired and z its mate. The unpaired
group contains the r(z)−1 anchor occurrences of z and at
least one occurrence of the extra neighbour of y besides u.
These together give the result. In particular any threefold
ray requires t ≥ 7, so an ordinary forced u then has at most
**one** extra neighbour.

If t = 6 and u is ordinary, every unpaired horizontal y
has one of the following forms.

* One ordinary mate, one private mate and exactly one
  extra neighbour besides u, private.
* Two private mates and either one or two extra neighbours
  besides u, all private.

Indeed the unpaired group has weight at most two and includes
an extra neighbour of y besides u. A sole ordinary extra
neighbour z would leave both mates private. Deleting Bᵧ
would permit u and z zero together by
[056by9](056by9-two-ordinary-rays.md), after which y
restores the basis if missed.

At **25 rays** with u ordinary only the first form can occur. Indeed deleting
Bᵧ leaves nine geometric bases forbidding selection at y,
which need at least 23 covered rays by
[056bz](056bz-nine-on-twenty-two.md).
The ordinary mates of different unpaired horizontals
are distinct by uniqueness of the common perpendicular,
as are all their private extra neighbours besides u.

At the same order 25 suppose u is ordinary and has just
one extra neighbour y. Again at least one mate of y repeats.
Now t = 7 so the total weight of the group is at most three.
An ordinary or higher extra neighbour of y besides u would
have to be the only one, hence ordinary. This is impossible
by the same 056by9 argument. Thus y has one or two extra
neighbours besides u, each private.

### Two incoming arrows in twelve bases

Consider a ray-critical KS family on n rays with twelve
geometric bases. Let u be ordinary and suppose two private cubic
rays point to u, meaning that u is their unique extra
neighbour. Suppose also that u has **four** extra neighbours.
Then its two remaining extra neighbours each satisfy the
following restrictions.

* Each occurs once and has degree four or five.
* With degree five, both mates are private and all its
  extras besides u are private.
* With degree four, it has at most one ordinary mate and
  its sole extra besides u is private.

If the two source bases together contain exactly n−25
private rays, each remaining extra neighbour has degree
four with **one ordinary mate**. This applies in particular
to four private slots between the source bases at order 29.

Indeed delete the two source bases. The ten remaining
geometric bases force u to one by
[056bh §1](056bh-cubic-arrows.md). All neighbours of u
are private and its remaining two extra neighbours y
are unchanged. To see the latter, each source basis
already contains its own neighbour of u. If a distinct
neighbour y of u were perpendicular to a ray of a source
basis other than its source, y and the source would have
a second common perpendicular. The source itself has no extra
neighbour besides u. Thus y has exactly the same neighbours before and
after deletion, and these neighbours retain all their
occurrences. Apply the result above with t = 6.
The two source bases themselves are disjoint by the
common perpendicular rule, proving the residual count
when the private-slot condition holds.

With three extra neighbours at u and the same private-slot
condition, the sole extra neighbour y of u besides the
sources must have a repeated mate, and all its extra
neighbours besides u are private. This uses the preceding
order-25 observation.
