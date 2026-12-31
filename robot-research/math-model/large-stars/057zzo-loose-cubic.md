# A private mate cannot block a loose cubic ray through order 25

Use any list of bases and perpendicular pairs of distinct
real rays in dimension three, including the pairs within
each listed basis. A private ray belongs to just one listed
basis. A loose basis has all three rays private.

**Theorem, computer-assisted.** Suppose u is forced to one
on at most 25 rays. Let (u,y,w) be a listed basis with y
private. In a disjoint loose basis (x,t,z), **y cannot be
the only listed neighbour of x outside that basis**.

There is no degree hypothesis on y or w. This complements
[057zzj](057zzj-private-mate-contacts.md), where through order
24 only two slots of the second basis have to be private.

## 1. Removing four vertices

We can pad by isolated vertices up to 25. Suppose the
forbidden configuration occurs. Delete y and the loose
basis to obtain a family G of 21 rays. A colouring
selecting w would give u zero and would extend by selecting
x and restoring y,t,z at zero. Thus w is forced zero in G,
including when imposing all geometric constraints there.

By [056bl](../base-types/056bl-forced-zero.md), the family
contains one of the rigid systems A,B,P with pole w. Here
A and B have 21 rays each, from
[053](../plane-types/053-coplanar-clauses.md). P denotes
the twenty rays of
[028b](../active-audit/028b-context-search-and-rigidity.md).

Our aim is to select y, then one of t,z. Neither t nor z is
perpendicular to y. For example, if t were perpendicular to
y then y would coincide with z by uniqueness of the common
perpendicular of x,t.

## 2. At most one unavoidable old choice

For any fixed G and y, take a nonempty collection of old
colourings selecting no neighbour of y. Call an outside ray
exceptional if every such colouring selects a neighbour of
it. Let D be the intersection of the old selections.

The exact calculation below always gives |D| ≤ 1.
An exceptional ray not perpendicular to a member of D must
have at least two old neighbours. Thus we can list every
such exception among common perpendiculars of old pairs.
If both t,z were exceptional, at least one of them, say t,
would be on this finite list. Otherwise both would be
perpendicular to the sole member of D and x would be old.

For every listed exception t, skip t equal or perpendicular
to y, then form

    x = y × t,             z = x × t.

On each choice giving distinct new rays, z is not exceptional.
Hence we can select one of t,z together with y and a compatible
old selection. This gives u zero, a contradiction.

## 3. Covering the possible old systems

In A and B take each neighbour u of w and put y = w × u.
In P let q be the remaining ray in G.

* If u belongs to P and q completes an old edge, try every
  such edge. Otherwise give q zero and use P alone, since q
  occurs in no old basis. No lost basis needs q either.
* If u = q then u,y are the two perpendicular directions
  in the plane of neighbours of w belonging to our first
  basis. If either has an old neighbour in P besides w,
  that direction is the common perpendicular of w and that
  neighbour. Try it in either role. Always skip coincidences.
* Otherwise give u zero and take the colourings of P giving
  w zero. They all avoid neighbours of y. Their intersection
  is empty and there are no exceptional outside rays, so no
  coordinates of u,y are needed in this case.

In each finite case we impose all geometric constraints
on the old rays used, including u when present. The old
colourings are obtained by selecting a permissible vertex
of a missed basis until all are met. The following counts
include repetitions where the same placement is obtained
by different labels. The fourth column counts the cases
with |D| = 1. The last counts the finite exceptions in §2
before the test using y.

| System | Choices | Old selections per choice | Singleton D | Exceptions |
|:---|---:|---:|---:|---:|
| A | 3 | 8–14 | 2 | 2 |
| B | 3 | 8–12 | 0 | 2 |
| P without q | 4 | 11–13 | 0 | 1 |
| P with edge completion | 16 | 8–13 | 0 | 7 |
| P with extra u | 14 | 11–21 | 0 | 2 |
| P with arbitrary u,y in the last case | 1 | 21 | 0 | 0 |

Run `python3 -B loose_25.py` from this directory. The
[checker](loose_25.py) uses the exact models and operations
of [057zzj](private_anchor.py).

## 4. Arrows between loose bases

Suppose now that all mates of forced ones have degree at
most four. Write F for the forced ones and Z for their
mates. Consider loose bases disjoint from F and Z.
A private cubic ray points to its unique outside neighbour.

**Every such arrow must go outside F and Z.** A target u
in F would be impossible by removing the loose basis,
giving u zero by [057zzg](057zzg-always-assign-zero-on-23.md)
and restoring the source. A target y in Z with a second
basis already has degree four and cannot take an extra
edge. Any other target in Z is ruled out by the theorem.

In fact for a fixed forced one u, take any loose bases
disjoint from u. The following two restrictions need no
degree assumption on the mates of u.

* Arrows of different loose bases cannot have the same
  target. Remove both bases and prescribe zero to u and the
  target on at most 19 rays by
  [051c](../connectivity/051c-sharp-two-zeros.md). Restore
  the two sources. Their only extra edges go to the common
  target.
* If x points into another loose basis at y, the two other
  slots there must have degree at least four. If one had
  degree at most three, remove both bases and prescribe
  zero to u and its possible outside neighbour, then restore
  x and that slot. There is only one contact between two
  disjoint bases, so this is a compatible choice.

For instance if the complement of F and Z consists of exactly
three disjoint loose bases, at most **two of their nine
slots have degree three**. Indeed a mutual arrow between
two bases precludes any further arrow incident with either
one by the second restriction. Otherwise each basis sends
arrows or receives them, with no basis doing both. This
gives at most two contacts between senders and receivers.
