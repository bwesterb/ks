# Selecting a third while meeting every basis

Take a multiset of W real rays in dimension three. Select entire
directions, scoring their multiplicities. Use all perpendicular
pairs and all geometric bases on the distinct rays. A full
colouring selects an independent set meeting every basis. A
single miss permits **at most** one unhit basis.

**Theorem, partly computer-assisted.** Through weight 18 the
following are the only exceptions to selecting at least ⌈W/3⌉
with a single miss.

* W = 13, the thirteen Yu–Oh rays Y.
* W = 16, Y plus the three entries of **any orthonormal basis** F.
  The sum is a multiset sum. F can overlap Y.

Even in these exceptions one can select ⌊W/3⌋ and meet every
basis. With a **full colouring** required, add just these exceptions,
also attaining ⌊W/3⌋.

| W | Extra exceptions for full colourings |
|---:|:---|
| 16 | Y plus three different bodies, or two different bodies and their common perpendicular |
| 16 | The cubic fifteen B plus the common perpendicular of rays 0 and 2 in §3 |
| 16 | The seven critical families on rows 1, 5, 18, 23, 25, 32, 33 of [049zzh](../fields/049zzh-twenty-four-sixteens.md), numbered from zero |
| 17 | Y plus a second copy of each of its four bodies |

In particular **every 17 or 18 distinct rays admit a full
colouring with at least six ones**. At sixteen distinct rays
the only loss with a single miss is Y plus a disjoint basis.
The basis can be in any position. Compare
[073d](../three-colours/073d-six-among-sixteen.md), which asks
only for independence and then needs very particular angles
for a loss at sixteen.

## 1. Four choices on thirteen

Use Y consisting of the nonzero sign triples in {−1,0,1}³ up
to reversal. Its four bodies have no zero entry. Other members
are the three axes and the six faces with one zero. The internal
bases are the axes and three pairs of faces with their respective
axes.

With at most one miss one can take at most four. The only
independent fives take all bodies and one axis, missing two
bases, as in 073d. The twelve full colourings selecting four
choose an axis, one face in each of two planes and the only
remaining body. Write L for this list. Each full colouring
is contained in a member of L. There are 28 independent fours
meeting at least three bases.

Call an exterior ray a terminal if it is perpendicular to two
members of Y. Those two are its contacts. By taking all common
normals, terminals have exactly two contacts, which are
perpendicular. The twelve terminals are the signed permutations
of (1,1,2). No two are perpendicular.

Here are the short checks on L used below. Say an exterior ray
is available if none of its contacts is selected.

1. Any two exterior rays can be made available together.
   A member of Y and a nonperpendicular exterior ray can be
   selected and made available respectively.
2. Two marks in Y can be selected together unless perpendicular
   or distinct bodies. Repetitions are allowed.
3. For any terminal t, one can select one of its two contacts
   while avoiding any two specified members of Y outside that
   pair. One or both exclusions can be absent.

For 1 use just the 26 contact masks, the empty mask, thirteen
singletons and twelve pairs. For 3 note that an exterior ray
perpendicular to t has at most one contact, different from
both contacts of t. Indeed a common contact would complete
the pair with t by the other member of Y.

## 2. Up to three entries added to Y

With one or two new entries, take four from Y and at least one
added entry. If a terminal is added, make it available and
select it. Select any other available terminal too. Otherwise
select one added entry, using §1. All bases are hit. In
particular any basis using two exterior rays already has a
selected exterior member in this construction.

Now add three entries, called marks. We want four from L and
at least two marks, counting again any marked member of Y.

**All marks old.** On L the only failures are the four bases,
the four triples of bodies, and the six pairs of bodies with
their common perpendicular. Among the 28 fours permitting one
miss only the bases still fail. These are checks on 455 triples
with repetition. A basis contributes exactly one to every
full colouring. In the other exceptions a full colouring can
take at most one marked entry. Each list has a full colouring
selecting one.

**At least one exterior mark, with the three not a basis.**
If two terminal occurrences are present, make both available
and select them. A remaining unhit terminal basis is met by
adding its terminal, since terminals are pairwise nonperpendicular.

With exactly one terminal occurrence t, take it with any mark
nonperpendicular to it if possible. If both others are
perpendicular to t, they are a compatible pair since otherwise
the three marks would be a basis. If either is old, it is a
contact and selecting both hits the terminal basis. When both
are old they must be copies of the same ray. If both are
exterior, use §1 item 3 to select a contact and make the two
marks available. In every case at most one mark is unselected,
so any basis involving at least two exterior rays is hit.

With no terminal, use any compatible pair that includes an
exterior occurrence. If there is no such pair, an exterior
occurrence is perpendicular to both others. These two cannot
be perpendicular to each other. They cannot be distinct bodies
either, since their common perpendicular is already in Y.
Thus they can be taken together. Here no basis uses just one
exterior ray.

**The added entries are a basis F.** Five is the upper bound
even with a single miss, by §1. Every member of L extends to
hit F if F meets Y. For two common members add the terminal
when necessary. For one common member the other two have no
other contacts, since a terminal and a contact determine a
second contact in Y. Choose either when necessary. With F
disjoint from Y choose a terminal in F if present, otherwise
any member of F, and make it available. These choices hit
every mixed basis as well, since two members of F determine
the third, and there is at most one terminal in F.

## 3. Other obstructions to three colours

A proper three-colouring suffices by taking a heaviest class.
By [049zzd](../fields/049zzd-uncovered-fifteen.md) and 049zzh,
the remaining cases through weight sixteen are the cubic
fifteen B with at most one added entry and the 24 critical
families of order sixteen.

Use the numbering of [critical_fifteen.py](../fields/critical_fifteen.py).
B has eighteen full selections of five and 42 fives with at
most one miss. Five is the maximum for both. Every vertex
occurs in some full five. Every exterior ray has at most
two contacts, since a common normal not already present has
exactly two. Among pairs of vertices, only {0,2} meets all
eighteen full fives. No pair meets all 42. The exceptional
pair is nonperpendicular and has no common neighbour in B.
Thus adjoining its normal creates no new basis, and six needs
one miss. For every other new ray choose it with a compatible
full five.

On the 24 critical graphs use the exact masks of
[critical_sixteen.txt](../fields/critical_sixteen.txt), on
the rows listed in 049zzh. Seventeen allow six outright.
Exactly the seven listed above have maximum five and reach
six with one miss.

For each of those seven and the extended B, each ray occurs
in some full five. Furthermore **any new ray in no basis** can
be added to a full five. Enumerate all possible sets of old
neighbours. They cannot contain an adjacent pair or a pair
already having a common neighbour. Some full five avoids
each such set.

| Row | 1 | 5 | 18 | 23 | 25 | 32 | 33 | Extended B |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| Full fives | 18 | 22 | 26 | 19 | 26 | 27 | 21 | 26 |
| Neighbour sets tested | 25 | 37 | 34 | 26 | 45 | 45 | 37 | 41 |

## 4. Weights seventeen and eighteen

First suppose the entries are distinct and covered but admit no
proper three-colouring. At seventeen use the 81 presentations in
[073](../three-colours/073-seventeen-to-need-four.md), and at
eighteen all 77 candidates before the last geometry tests of
[073c](../three-colours/073c-eighteen-covered-rays.md). Their
full maxima are respectively six or seven and seven or eight.

A proper three-colouring always suffices. In the remaining
cases remove an entry d that is repeated or lies in no basis.
No basis is lost. At seventeen, the surviving
sixteen need only be considered if they were exceptional for
full colourings. Section 3 deals with the eight cases there.

If the sixteen consist of Y with three extra old marks, adding
another old mark leaves only the four bodies as a failure,
by checking L. Two bodies can be selected in a four with a
single miss. With d exterior in no basis, it is perpendicular
to at most one member of Y. Make d available and choose one
of the three distinct marks as well.

It remains to add d to Y plus a basis F and score six. We
need four from L, one from F and d.

* If d belongs to Y and F meets Y, take any member of L
  containing d and extend as in §2. For F disjoint from Y,
  choose its terminal if present and nonperpendicular to d.
  Otherwise choose a member nonperpendicular to d. If the
  terminal was perpendicular to d, d itself hits the terminal
  basis.
* If d belongs to F outside Y, make d available and select it.
  The only additional condition occurs if F contains another
  terminal t. Then hit a contact of t while making d available,
  by §1 item 3.
* Otherwise d is in no basis. It has at most one contact in
  Y and is perpendicular to at most one member of F. If F is
  inside Y, just make d available. If F has two members in Y,
  make d available and extend unless its terminal t is
  perpendicular to d. In that case select a contact of t
  while making d available. With at most one member of F in
  Y choose an exterior member of F nonperpendicular to d and
  make them available together. Prefer the terminal t of F
  whenever possible. If t is perpendicular to d, both d and
  the chosen member of F are perpendicular to t. Use §1 item 3
  to hit a contact of t while keeping both available.

At eighteen, removal can leave only Y plus four old body marks
as a failure. A fifth old mark always permits two marked choices
in L. A new ray in no basis can be made available, and every
member of L already selects one body.

Run `python3 -B third.py` in this directory. The checks in
[third.py](third.py) use integer arithmetic and the cited
classification lists. They do not rerun the classifications.
