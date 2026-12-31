# No full basis can meet the neighbourhood of a threefold label

Take exactly nine geometric bases on a finite union R of
distinct real rays in dimension three. Require one selection
per basis and at most one on each perpendicular pair.
Suppose v cannot receive one, imposing just pair constraints
when adjoining v. Call a ray in R active if nonorthogonal to
v and a horizontal label otherwise.

**Theorem, computer-assisted.** Let x be a horizontal label
in three bases. Its six partners are all private. They are
its only active perpendicular neighbours. In particular **no
full basis contains a neighbour of x**. The only other
possible neighbour in R is the common perpendicular of x
and v.

**Ten-base consequence.** Suppose ten geometric bases force
a ray u occurring twice to receive one. Every threefold x
is nonorthogonal to all four mates of u. Indeed, if x is
perpendicular to such a mate v, omit the basis through v.
By [056bp7 §3](056bp7-the-other-repeated-rays.md), these nine
geometric bases forbid v at one and contain an active neighbour
y of x besides its six partners. This contradicts the theorem.
In particular K = 2 or 3 in the notation of 056bp7 §1, on
**any number of covered rays**.

## 1. Two cases for the full basis

Use [056bp8 §1](056bp8-threefold-label-cost.md), in particular
its definitions of contacts and blockers. The pole v is external.
There are k = 5 or 6 bases giving binary pairs after dropping
their labels. Three have label x and the remaining labels are
private and distinct. At most one full basis H contains a
neighbour of x. No active neighbour of x can occur in a pair
of a different label z since that would give a square with
x, v and z. Thus it suffices to exclude H.

Write h for the unique slot of H perpendicular to x. It is
either an **extra** neighbour y or a **repeat** of a partner
of x. All six partners other than any such repeat are private.
Call the five bases other than H and the x pairs the donors.

Retain the within-basis constraints. Choose an inclusion-minimal
subset of the other perpendicular pairs of active rays still
preventing selection with v at one. Use the retained constraints
for blockers throughout. Every active slot needs a blocker by
[056ac §1](056ac-directed-contacts.md), with the omission
argument for discards in
[056ae §1](056ae-blockers-on-both-sides.md).

There are strictly fewer than 33−k distinct active contacts
by 056bp8 §1. At most one repair is available in all the
binary pairs together. Indeed two would require at least
29 contacts at k = 5 by
[056by10](056by10-stronger-shared-gaps.md) or 27 at k = 6 by
[056by §2](056by-six-pairs-in-two-planes.md).
The latter argument applies also to two repairs on opposite
sides of one pair. Their simultaneous use costs nothing extra
since only one gap of the pair can be missed at a time.

Choose two of the x pairs where each endpoint has blockers
on both sides. Take one blocker on each side at each
endpoint. In the third pair take one blocker at each
endpoint on a common side. These ten rays are distinct by
uniqueness of the common perpendicular with x. They all
have donor occurrences by 056bp8 §1. In particular, if a mate
of h in H supplies one of these blockers, it must repeat
in a donor and the partner it blocks is h.

Number the partners of x from 0 to 5 in consecutive pairs.
A **tag** of a ray nonorthogonal to x is a retained
neighbour among the partners and h. There is at most one.
The two mates of h in H have tag h. Use the following
numbering, with any spare active rays at the end. Write N
for the number of active rays.

* **Extra.** The extra y is 6. Its mates are 7 and 8.
  Neither can be among the ten blockers. Choose a blocker
  q at y, necessarily distinct from all ten, also by
  uniqueness. This is number 9. Use 10 through 19 for the
  ten blockers. Thus 20 ≤ N ≤ 27−k.
* **Repeat.** Here h is among 0 through 5. Its mates are 6
  and 7. Try both possibilities for each of these mates,
  used or unused among the ten blockers. Number the remaining
  chosen blockers consecutively from 8. Thus
  16 ≤ N ≤ 26−k, using the repeated occurrence of h.

The donors have 18−k active slots in total. In the extra
case they must include q and all ten blockers. In the repeat
case they must include all ten. Thus at most two or three
distinct spare rays, respectively, need to be placed.

## 2. Projecting the five donors

Use the projection towards x of 056bp8 §3. Orient each
nonorthogonal ray towards x. In x⊥ the reference direction
is perpendicular to v. Rank the residues modulo 90° from
0 at the reference, using the three partner pairs and, in
the extra case, the line perpendicular to y for the other
residues. Write D = 4 or 5 for their total number. Code the
directions by rank plus D times the quadrant.

Choose the second axis along v, flipping v as necessary.
For a blocker oriented towards x, the sign of its v
component equals the sign of its x component when oriented
towards v. Thus the ten blockers use all four quadrants at
each of two ranks and the first two at the third. The mates of h
in H project oppositely along the line perpendicular to h.
In the extra case try each rank from 1 to 4 for that line,
and each quadrant for q, numbering the mate of h that projects in the
same direction as q first. In the repeat case try each of the six choices
for h. Number its mates in order of quadrant and match any
used among the ten blockers to the corresponding quadrants.

If all three slots of a donor are nonorthogonal to x,
their projected directions are pairwise separated by
strictly more than 90° and strictly less than 180° as in
056bp8. Any horizontal label in such a donor projects along
code 0 or 2D. Generate all triples of the numbered rays
satisfying the strict separations between known directions,
with one slot reserved for such a label in a binary donor.

A donor containing a slot perpendicular to x must instead
have a horizontal label z perpendicular to x. Neither of
its active slots can hit a partner of x. The donor already
has a contact with each x pair, between z and x. In the
extra case neither can hit y since it and x already have
z as common perpendicular. Thus **both active slots are
spares**, projecting oppositely along the line of v.
Include these additional binary triples.

Sort binary and full donor triples separately, and require
the chosen blockers and all spares to occur. Require also
that the spare names used in every prefix form an initial
segment. Indeed take the lexicographically least list under
renaming the spares and sorting the triples again. An
earlier missing name could replace a later name at its first
appearance and decrease this list. No two donor triples may
share two active slots.

For a spare direction use 8D positions, the exact codes
doubled and the odd positions for the open intervening
gaps. Exclude the two directions perpendicular to v.
A quarter turn adds 2D. For separation strictly over 90°
require cyclic position distance greater than 2D, allowing
equality only between two open gaps. This is necessary
since a quarter turn preserves the subdivision. Maintain
the possible positions of each spare, and for each pair of
spares requiring separation over 90°, test that at least
one such combination remains. For each spare allow no
further retained tag or any tag compatible with its
projection line. Additional geometric perpendicularities
need not be retained.

## 3. Covering the choices

Add the bases, the tags, the pair x,h and the pairs of v
with the horizontal labels. Discard squares and triangles
other than the nine bases. No pair between two horizontal
labels is inserted, so the latter test cannot discard a
triangle through the external v. All remaining candidate
active extras join rays numbered strictly after the partners
and h. Enforce the same square and triangle tests, and
separation strictly over 90° for their projections.

Choose active rays to cover the six bases outside the x
pairs, processing H last. Respect known conflicts and
repeated rays. A choice extends to the three x pairs
exactly when no pair has both partners blocked. In the
repeat case if H already chose h then h remains unblocked
and supplies its pair. If H chose one of the other two
slots then h is blocked. Every extending choice must be
prevented by some further contact between two of its
selected rays. This gives a list of options for each such
choice.

Minimality gives necessary witnesses.

* For a retained extra tag at a partner different from h,
  some choice blocks just one x pair, the tagged partner
  being blocked only by that one ray. Record its list of
  potential further conflicts.
* For an extra tag at h, some choice of the donors allows
  every x pair **except possibly the pair containing h**,
  has no mate of h chosen, and blocks h only at that tag.
  Indeed a witness must choose h in H, which also supplies
  its x pair if it has one. Inspect these choices before
  processing H.
* For each proposed further contact some extending choice
  must be prevented by that contact alone.

Branch on a shortest unmet list, excluding its earlier
options on later branches. Require a witness for each
mandatory extra tag and for each proposed further contact,
avoiding the other contacts already chosen. At a cover
discard if more than one binary pair has an endpoint with
fewer than two distinct directed blockers. Each such pair
would supply a repair. In counting blockers at h in its x
pair, any mate in H also occurring in a donor is included.

Use [squared-cosine intervals](../squared_intervals.hpp)
on the resulting graph including v. To reuse an earlier
refutation, refine vertex colours by neighbour counts and
compare the **entire adjacency matrices** after reordering.
An arbitrary tie break can only miss a reuse.

## 4. Check

Run the [checker](extra_tags.cpp) here with assertions
enabled.

    g++ -std=c++17 -O3 -march=native extra_tags.cpp -o /tmp/extra-tags
    /tmp/extra-tags

Sum the output over N. The first count is before assigning
optional spare tags. Legal counts those remaining after
square and triangle tests. Interval tests count graphs after
comparison with earlier tests at the same N and k and in
the same case.

| Case | k | Before spare tags | Tagged | Legal | Searches | Nodes | Covers tested | Interval tests | Left |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Extra | 5 | 1,376 | 4,372 | 4,178 | 3,964 | 938,181 | 114,322 | 21,031 | 0 |
| Extra | 6 | 46 | 68 | 68 | 68 | 5,853 | 100 | 29 | 0 |
| Repeat | 5 | 4,429 | 20,363 | 18,466 | 18,024 | 1,117,782 | 96,975 | 29,669 | 0 |
| Repeat | 6 | 256 | 416 | 416 | 416 | 7,257 | 18 | 9 | 0 |

Only seven graphs required the fallback from depth one to
depth eight, all in the extra case at N = 22 and k = 5.
None survived. The run took about 55 seconds on one core.
