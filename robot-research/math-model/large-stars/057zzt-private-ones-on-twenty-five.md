# Four forced ones on 25 rays require a mate of degree at least five

Use every perpendicularity and geometric basis of a
colourable set of at most 25 distinct real rays in
dimension three. A mate is another member of an incident
basis, and a private ray occurs in just one basis.

**Theorem, computer-assisted.** Suppose four distinct
rays are forced to one. Then some forced one has a mate
of degree at least five.

The forced one with this property may be in addition
to the four specified rays. This applies in particular
to the exceptional matching partitions of
[072c](../rigid-pieces/072c-splitting-rigid-pieces.md).
By [037](../prescribed/037-horizontal-choice.md) the
required high degree is five or six on 25 rays, and
exactly five on 24 rays.

The result through 24 rays follows from
[057zzi](057zzi-one-wing-and-two-pairs.md) §6, strengthened
to three forced ones by [057zzs](057zzs-three-ones.md).
On 25 rays [057zzp](057zzp-four-ones-on-twenty-five.md)
leaves the case in which at least one forced one is
private. We treat that case here.

## 1. A private forced one

Suppose all mates of all forced ones have degree at most
four. Let F be the set of all forced ones and Z the set
of all their mates. As in 057zzp, keep all bases but we
can thin the extra edges, meaning the perpendicularities
outside them, while preserving the forcing of F.
No new ones can be forced by removing constraints.

Consider a private u in F, with basis (u,v,w). **Every
vertex except u must occur in a basis and have degree
at least three even when forcing u alone, ignoring all
extra edges at u.** Indeed, delete any vertex other
than u. Some colouring with u zero is possible, since
otherwise the 24 remaining rays would still force u
with one basis and both mates of degree at most four,
contrary to 057zzi. If u has no basis after deletion
one can just switch it off. A colouring after deletion
would extend across a vertex in no basis or one of
degree two, in the latter case by reading its mates.

Write R for the 22 rays outside (u,v,w) and A,B for
the respective contacts of v,w in R. The contacts are
disjoint and there is no edge across A,B since it would
give a square. A side A or B is called shared if it
forms another basis with its mate v or w.

In fact **v,w both need degree four**, even for u alone.
If A is a singleton, give its member zero on R by
[057zzg](057zzg-always-assign-zero-on-23.md). Restore
v at one unless B is shared and missed, in which
case restore w at one instead. This gives u zero,
a contradiction. The same applies to B.

There are at least eleven bases in total, and at least
twelve when just one side is shared. Indeed try selecting
the mate of a shared side if there is one, otherwise v.
The remaining bases are exactly the geometric ones on
their union. If at most one side is shared, that union
is contained in R, so at least ten bases must remain by
[027c](../zero-arcs/027c-nine-required.md) and
[056bz](../base-types/056bz-nine-on-twenty-two.md).
With both sides shared at least nine must remain by
027c. In each case add back the one or two removed bases.

## 2. Two tests on the 22 remaining rays

**A private member of a shared side.** Suppose A is shared
and x in A is private. Then x is never selected. Otherwise
change x and u to zero and v to one. The other member of
A is therefore forced to one. If B is unshared, a private
member of A is impossible altogether. Give the other
member of A zero on R by 057zzg, set x to zero since it
has no basis in R, and restore v at one.

**Selecting v when w is private.** This is possible
exactly when R admits both members of A at zero. Thus
R forbids this pair of zeros. The common perpendicular
v of A is absent from R and perpendicular to no third
member of R.

* If v is shared, deleting any vertex outside A allows
  these zeros by [057zzm](057zzm-perpendicular-two-zeros.md).
* Even if v is private, deleting any two vertices outside
  A allows these zeros. The unique obstruction of
  [051f](../connectivity/051f-two-zero-equality.md)
  on twenty rays would have a third member perpendicular
  to v.

Every member of A lies in a basis of R. Otherwise assign
the other member zero by 057zzg and set the unused one
to zero. Every other member of R also lies in a basis
of R, by §1 since w is private.

Consider any thinned graph in which selecting v is
impossible. The same argument as §1 requires both
contacts at v. For a vertex x in R count degree using
R and v only. Each member of A has degree at least three
there. Among the other vertices of R, **at most one**
has degree below three and none does when v is shared.
Indeed we could restore such a vertex after deletion,
and could restore two of them after deleting both.
When they occur in the same basis give just one of them
the value one if that basis still needs to be met.

Moreover no such deficit is possible at a private x with
another private member y of its basis. If y is outside
A we could delete both and restore y zero, setting x
according to the third slot. If y belongs to A, delete
just x. Give the other member of A zero by 057zzg and
give y zero since its only basis is gone. Again restore
x by reading the third slot.

## 3. Generating the stars

Put f = |F| ≥ 4, let ℓ ≥ 1 count its private members
and let h count the bases through F, called star bases.
The multiplicity of every member of F is at most five.
Indeed, for p in F other than u, each of its 2r(p) mates
needs a further neighbour outside p and its mates,
different from u. This follows by §1 if u is an extra
neighbour, and by the second basis if u is a further
mate. Such neighbours are distinct by uniqueness of the
common perpendicular. Hence 4r(p)+2 ≤ 25.

Each member of Z occurs at most twice in the stars. A
twice-used mate has degree four and no further contacts.
Two private members of F cannot share a mate. One could
select it instead of them. More generally, each repeated
centre p has some basis in which **neither mate is shared
with a private centre**. Otherwise choose a shared mate
of this kind in each basis through p. They are mutually
compatible in p⊥ and involve different private centres
by uniqueness of the common perpendicular. They could
replace p and all these private centres.

Counting slots therefore gives

    h ≥ 2f−ℓ,
    |Z| ≥ max(h, 2h−binomial(f,2)+binomial(ℓ,2), f+ℓ).

For the last term the private centres use 2ℓ distinct
mates, and at least 2(f−ℓ) slots use other mates, each
at most twice. It follows that 25 ≥ f+|Z| ≥ 5f/2.
Equality at f = 10 requires ℓ = 5, h = |Z| = 15.
All mates are saturated and there are no other vertices
besides F and Z. Each private centre then has degree two,
contrary to §1 applied at a different private centre.
Thus f ≤ 9.

The [checker](private_ones_25.cpp) generates the star
bases in decreasing order of multiplicity, then adds the
remaining bases exactly as in 057zzp §2. When only private
centres remain it never reuses a mate already at a private
centre. Require enough room for twice the remaining
number of centres among the still reusable mates and the
fresh vertices together.

For f = 4 use the same relabelling key for the stars as in
057zzp, also applying a depth-one interval test at their
completion. For larger f use a shorter exact key. Write
at each centre the unordered pairs of its mates in each
basis. A mate is represented by its other centre if used
twice, and by zero otherwise. The lists up to relabelling
of centres determine the stars, since two centres share
at most one mate. The code refines colours using these
lists, splitting ties until the centres have distinct
numbers from 1 through f. Each pair of numbers including
possible zeros is packed into one byte, with one added
to distinguish an all-zero pair from padding. The sorted
list at each centre fits in five bytes. Only equality
of the final lists is used for rejection of duplicates.

## 4. Covering the bad selections

Use the same good and bad selections, minimal extra edge
list, degree capacity test, twin swaps and branching
rules as in 057zzp §3. Every new edge must occur in some
surviving bad selection. The following details explain the
additional tests.

* Charge at least three for degree, and at least four
  for every mate of a private centre. A sole private
  centre with no private mate is conservatively allowed
  degree two. For two or more private centres apply §1
  at each. A centre of degree two with a private mate
  could also be deleted together with that mate, giving
  another centre zero by 057zzg and extending as in §2.
* The endpoints of every pair of residual vertices
  completed by a member of Z both occur in actual
  colourings. Otherwise its opposite endpoint would
  itself belong to F. Thus forbid edges from F to these
  endpoints.
* For every private mate v of a private centre u, each
  actual colouring must hit A. Otherwise v could replace
  u. If neither of the two contacts belongs to F then
  both must occur in some surviving good selections.
  Otherwise the sole possible contact would be forced.
  Use this to restrict contact choices and, once both
  are placed, retain only the good selections hitting A.
* For a loose basis, meaning all members are private,
  a degree-three slot cannot direct its extra edge to
  F or Z by [057zzo](057zzo-loose-cubic.md) §4. In a
  loose star basis the two mates need degree four and
  the centre itself cannot target F. A contact from that
  centre to a private mate of another centre is excluded
  by the theorem of 057zzo. A shared mate in Z is
  already saturated.
* For each p in F, form degree lists as in 057zzp for
  slots with another private companion, other than p
  itself. Even if p is the companion, the deleted pair
  could be restored with p zero. When p is private use
  the stronger demands of §1 at all vertices other than
  p, ignoring extra edges at p.
* For each mate v of a private centre whose opposite
  mate w is private, make the lists of §2 on R and v
  using only surviving bad selections containing v.
  Count at most one deficit with no possible edge
  where §2 allows it. Once one has no possible edge,
  all the other deficits must be repaired.

In either of the last two tests a needed edge has a
witness in the indicated selections. From the remaining
edges of the target choose a minimal subset blocking
those selections. The degree requirements apply to that
thinned list along with the edges already present, and
each edge of the subset has its private witness. If
several edges are necessary at a vertex, the list must
have at least that many entries.

At completion apply strict projection comparisons and
the squared-cosine interval tests of
[051k](../connectivity/051k-degree-four.md) at depths
1, 8 and 34.

## 5. Verification

Run from this directory using C++20 with assertions
enabled. A warning on the renamed old entry point is
harmless since that function is never called.

    g++ -std=c++20 -O3 -march=native private_ones_25.cpp -o /tmp/private-25
    /tmp/private-25 4 4
    /tmp/private-25 5 9

The optional arguments give an inclusive range of f.

The counts here are separate for each f. The first
three columns count star graphs reaching the remaining
basis construction, resulting basis patterns before
the initial private-centre tests, and those beginning
the extra-edge search. Terminal counts are before
the final strict comparisons.

| f | Stars | Patterns | Starts | Nodes | Terminal | Intervals | Left |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1648 | 41312667 | 19488152 | 687771816 | 15958 | 137 | 0 |
| 5 | 28947 | 17787890 | 9397117 | 153473431 | 33 | 0 | 0 |
| 6 | 331334 | 4262128 | 2367760 | 15434123 | 21 | 7 | 0 |
| 7 | 752316 | 758119 | 675209 | 5684236 | 11 | 6 | 0 |
| 8 | 22650 | 22160 | 21747 | 269619 | 0 | 0 | 0 |
| 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

The two runs used about 3711 and 1118 seconds of CPU
time respectively on one core.
