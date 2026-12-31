# Six untouched bases at every ray with eleven bases

**Theorem, computer-assisted.** Suppose a family of distinct real
rays in dimension three is uncolourable with exactly eleven
geometric bases. Impose every perpendicular pair and every
geometric base. At **every covered ray X**, deletion of X and
all of its neighbours leaves at least six bases.

This extends [057zd](057zd-five-untouched-bases.md) to sharing.
For the usual multiplicity r, let z count the centre mates of X
in its bases, let m count its neighbours outside these bases,
and let b count the centres among those m neighbours. Then

    k = z + m + b ≤ 5 − r.

In particular k ≤ 4 at private rays and k ≤ 3 at centres.
Indeed no base missing X can contain two neighbours of X.
Thus k counts the bases missing X but containing a neighbour.

## 1. Reduction to five untouched bases

Uncovered rays can take zero. Use
[056p](../base-types/056p-eleven-bases-through-twenty-eight.md)
through order 28 and
[056j](../base-types/056j-last-eleven-base-pattern.md) at 29.
Order 30 is excluded by
[056f](../base-types/056f-thirty-rays-eleven-bases.md),
[056k](../base-types/056k-thirty-ray-path.md),
[056l](../base-types/056l-one-centre-pair.md) and
[056m](../base-types/056m-three-separate-bowties.md) according
as the three centres have three, two, one or zero pairs sharing
a base. Hence assume at least 31 covered rays. By
[027c](../zero-arcs/027c-nine-required.md), at least nine bases
miss every ray. Thus every covered ray has multiplicity one
(private) or two (a centre), and at most two rays are centres.

Every covered ray needs an extra neighbour. For private rays
omit their base and use
[036](../frame-average/036-ten-bases-always-colour.md). At a
centre use m+z ≥ 2 from
[057y §1](../turn-count/057y-thirty-nine-with-sharing.md) and
z ≤ 1.

Fix X, write q = r(X) and use X as the vertical pole. Use
the definitions of horizontal and active rays from 057zd.
There are q pairs of perpendicular horizontals, one per base
through X. Each other base is a side, with one horizontal, or
an untouched triple, with three active rays.

Group the active rays by the horizontal perpendicular to them,
merging the groups of each horizontal pair. A ray with none
forms its own group. We again use
[051l §§1–2](../connectivity/051l-quadrant-switches.md).
The sweeping quadrant argument of 057zd still applies with
repetition, counting occurrences in untouched triples. Indeed
all active rays in one quadrant can still be selected together,
and the horizontal choices work on every side. At least
four triples are untouched. Equality is impossible, since
only the q ≤ 2 paired groups could then contribute and each
untouched triple needs three distinct groups.

Suppose exactly five are untouched, leaving 6−q sides. Each
unpaired horizontal group has at most one untouched occurrence.
Each paired group has at least two. To see the latter, each
member of a horizontal pair has an extra neighbour. This
neighbour must be active. It cannot appear on a side through
a different horizontal, by uniqueness of the common
perpendicular with X. As an extra neighbour it cannot be a
mate on a side through this horizontal either.

## 2. Ordering the occurrences

The anchored positions, those in paired groups, have quadrant
weights 1100, 1110, 1111 or 2111 as in 057zd. Call the respective
group sizes 2,3,4,5. All remaining positions are single
occurrences in their groups. Use the group residues in cyclic
order modulo 90°, perturbing as in 057zd. Start with a paired
group of least size. With two paired groups, distribute the
single occurrences arbitrarily into the two gaps.

**Number the 15 positions from zero. Their quadrants can be
taken to be their indices modulo four.** To see this, write
k for the quadrant with a double miss just before a group
crossing. At a group of size s the contributing quadrants in
order are k+1,…,k+s modulo four and the double miss moves to
k+s. This holds also at size four with no movement. Start
counting with k = −1 at the first paired group.

Form each untouched triple from three different groups in
increasing order, with two successive quadrant increments of
one by 057zd. Positions four apart in one group of size five
are interchangeable at this stage. Use the earlier one in the
earlier triple, ordering triples by first position. When both
are first positions, order their two triples by second position.
For clarity, one can first order the triples lexicographically
by their three group residues and quadrants, using the residue
first at each place. Assign the interchangeable positions of
each group in that triple order. If a pair of first positions
was interchangeable, then the second positions have the same
quadrant, so their order is exactly by residue or by this same
tie assignment. Thus the restrictions lose no order.

[The generator](shared_orders.py) gives 224 records for q = 1
and 2227 for q = 2. Each record specifies the ordered group
sizes and the partition of occurrences into triples.

## 3. Identifications and sides

The remaining centre budget is 3−q. Each of the following
operations uses one unit.

* In a paired group of size five, identify the two occurrences
  in the same quadrant. These are the only possible repetitions
  between untouched triples.
* Give a member of a horizontal pair its own side. At most one
  such side per member is possible. Its two active options have
  opposite directions on the corresponding line.
* Identify one option of such a side with an anchor at the same
  horizontal. A second such identification would put the budget
  above two. The other option takes the opposite direction.
* Give an unpaired horizontal a second side.

We can simplify unpaired groups when testing X zero. These
groups only need retention when there is an untouched occurrence
z and a side at this horizontal **missing z**. In detail, use
the following choices.

* With no z, select the horizontal. Its side options cannot occur
  elsewhere. In particular two distinct sides through it cannot
  share an active ray.
* With z, select the horizontal if and only if z is unselected.
  A side containing z is then already met, and we give its other
  option zero. This option cannot occur in another base since z
  exhausts the untouched weight of the group.
* For every remaining side at this horizontal we need a choice
  of active option exactly when z is selected.

So for the search, omit the first two kinds of already met
sides. Remove their unused active options. A horizontal used by
no retained side can also be dropped. Restoring those horizontals
never causes an additional conflict since they have no horizontal
mate and any remaining active neighbour is their own z. If
one of two sides is dropped we need only count the retained
one. The centre budget above may therefore overestimate what
remains available.

Choose any subset of the singleton positions z and give each
one retained side at its unpaired horizontal, and possibly a
second. The total number of retained sides is at most 6−q.
There can be no further identifications between sides since an
active ray has at most one horizontal neighbour. If q = 1 and
there were no budget operations, the reduced system is already
covered by 057zd, including when the removal of solved sides
has reduced the number of unpaired horizontals.

## 4. Testing both values of X

Use one actual ray per class of identified occurrences. Initialise
the perpendicular pairs in all retained bases, the incidences at
X and the prescribed edges to the horizontal of each group.
Reject squares and additional triangles. An omitted side leaves
at most two retained rays, so no triangle is lost by this test.

For X zero use either member of each horizontal pair. Take
one ray of each untouched triple, respecting repeated choices
and avoiding the selected horizontals. At each paired horizontal
with a side, this side is either already met or needs one of its
two options. An option in an untouched triple already has its
value there. Use the choices above at all unpaired horizontals.

[The checker](shared_sweep.cpp) tries to block every selection
in this list by active perpendicular pairs. It uses exactly the
sign, triangle and square rules of
[057zd §§2–3](057zd-five-untouched-bases.md). The first pass
updates the three-edge signs incrementally. An added edge is in
the middle or at an end of any new three-edge walk. Block
the walk’s endpoints from future contact and propagate the sign when both
middle rays are active. Also forbid the edges completing any
triangle. If a form survives, rerun it from scratch with the
three-neighbour rule as well.

The remaining forms have **no omitted side**. On these add every
selection with X one. Choose a ray in each untouched triple and
an active option in each side, rejecting any selections already
in conflict. In particular the repeated rays must again have
consistent values. Use the first-pass rules on the combined
list. In the actual family each selection would have to be
blocked. Every branch fails.

## 5. Reproduction

Run in this directory with assertions enabled.

```sh
g++ -std=c++17 -O3 shared_sweep.cpp -o /tmp/ks-shared-sweep
python3 -B shared_orders.py | /tmp/ks-shared-sweep
```

| q | Forms | Rejected before search | Second pass | With X one added | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 1 | 2264249 | 0 | 2431 | 0 | 0 |
| 2 | 3409347 | 186 | 6856 | 7 | 0 |

At q = 1 the argument in fact gives a colouring with X zero
under the local assumptions used. At q = 2 the extra test with
X one is essential to this particular verification.
