# One repair per mate on ten geometric bases, without a size restriction

Take exactly ten geometric bases on a union R of distinct real
rays in dimension three. Require one selection in each
basis and at most one on every perpendicular pair.
Suppose u is forced to one.

**Theorem, computer-assisted.** Prescribe any mate v of u
at one and omit their basis. In the nine remaining bases
**at most one repair is available**. In particular every
binary pair except possibly one has blockers on both
sides of its plane at both endpoints. Even at that
exception one side supports both endpoints.

Use the definitions in
[056ae](056ae-blockers-on-both-sides.md). Orient the rays
nonorthogonal to v towards v. Delete the perpendicular
rays, leaving binary pairs and full triples. A blocker
of an endpoint is a perpendicular ray still present,
occurring in a basis disjoint from the endpoint's basis.
A repair is counted on a side of a pair's plane if at
least one endpoint lacks blockers on that side.

One may discard perpendicularities outside all bases
between rays of the rows defined below if u is still
forced. All contacts at mates of u are kept.

### Applications

* If u occurs twice, each of its two bases uses at
  least **three of its four directed positions** in
  the terminology of [056bp6 §2](056bp6-two-wing-budgets.md).
  The change of pole there now works without the bound
  of 33 on the number of contacts, for geometric bases
  and the discards above. In particular if a mate has
  just one distinct row neighbour, prescribing either
  mate in the other basis uses up that one repair.
  Both endpoints of every remaining binary pair then
  need at least two distinct active blockers.
* At twelve geometric bases, apply this to any
  two-basis predecessor set of
  [056bh §1](056bh-cubic-arrows.md). Deleting those bases
  leaves ten forcing the target to one. Each deleted
  basis has lost a private slot, so these are precisely
  the ten geometric bases on their union. The repair
  bound at every remaining mate of the target holds
  whatever the order of the original family.

## 1. Reduction to orders 28 and 29

Call a basis at u a wing, the others rows. The order
n = |R| is at least 25 by [056bq](056bq-ten-forcing-one.md).
There are at most two wings by
[056bp5](056bp5-two-wings-at-most.md).
[056bp16](056bp16-private-forced-one.md) handles one wing.
For two wings use [056bp12](056bp12-one-repair-per-mate.md),
[056bp13](056bp13-two-repairs-at-five-pairs.md) and
[056bp15](056bp15-twenty-seven.md) through 27. Two wings
imply n ≤ 29. All four mates are private by
[027c](../zero-arcs/027c-nine-required.md).

Write W for the other wing and consider the **nine**
bases consisting of W and the eight rows. Let E count
their distinct contacts, each a perpendicular pair
occurring across disjoint bases. Count these in the
full geometry even if some contacts are discarded.
There is no orthogonal triple assembled across three
disjoint bases. Such a triple would itself be one of
the nine bases, since the omitted wing contains v,
and would require three repeated rays. In fact the nine
cover n−2 rays, so there is at most one repeat.

Every row slot needs a contact to a disjoint **row**
by 056bp12 §1. Both mates in W need contacts to rows
by 056bp6 §1. Only u might participate in none of the
E contacts. Write h for the number incident to u.

A slot perpendicular to v is anchored. There are
d anchored row slots and u in W, hence k = d+1 binary
pairs, with 1 ≤ d ≤ 5 by 056bp6. Write p for the number
of repeated anchors, zero or one. Distinct anchors are
nonperpendicular since v is private. Thus on removing
them the number m of retained active contacts satisfies

    m ≤ E − h − d + p.

Suppose two repairs are available, even on one pair.
Use the lower bounds L for m in 056bp15 §1.

| d | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| L at k = d+1 | 30 | 29 | 27 | 26 | 27 |
| L+d | 31 | 31 | 30 | 30 | 32 |

### Order 29

Here p = 0 and the nine bases are disjoint, giving
E ≤ 30 by [057i](../frame-cliques/057i-nine-disjoint-bases.md).
Hence E = 30, h = 0 and d is 3 or 4. Exactly one
slot u has no incident contact, and each other anchor
has just one.

Use the nine necessary slot patterns of
[057r](../frame-cliques/057r-ten-disjoint-bases.md).
Only classes 1, 5 and 6 have just one unused slot.
Add d slots of contact degree one to that slot, requiring
no two to be adjacent or already have a common
perpendicular. Otherwise they cannot be anchors at v.
The three classes give 1, 0 and 5 possibilities
respectively. In **all six** one can select on the nine
bases avoiding these anchors. This would give u zero
on restoring v. [mate_density.py](mate_density.py)
checks both representatives in each line of
[nine_classes.txt](../frame-cliques/nine_classes.txt)
by direct recursion.

## 2. The single repeat at order 28

The nine bases now have one twofold ray x, occurring
in rows X₀,X₁. If h ≥ 1 use the order-29 argument of
056bp16 §§1,3,4 directly on these nine bases and the
external v. Indeed these are exactly nine geometric
bases on 26 rays with no transverse triple. Every slot
participates in a contact, all anchors are pairwise
nonperpendicular and L applies at k = d+1. These are
the only inputs to that argument. In terms of the
table, E ≥ L+d+1−p ≥ 30, with equality only at p = 1
and k = 4 or 5. Thus the reflected rows and criticality
check there apply unchanged.

Take h = 0. Call the other seven bases singletons,
including W. Let J count disjoint pairs of bases missing
a contact. Let D count extras from x to singleton slots.
These are exactly the contacts with two witnesses,
one through each X. No mate edge inside a basis is
witnessed across disjoint bases since only x repeats.
Therefore

    E = 35 − J − D ≥ L+d−p ≥ 29.

By the row-slot requirement D ≥ 1. Delete either X.
The eight disjoint bases must have at least four misses.
By [057f](../frame-cliques/057f-almost-all-contacts.md)
at least three are required, and at three the unique
pattern in 057i uses every slot, impossible at u.
Consequently 4 ≤ J ≤ 5 and each X has at most J−4 misses.

If D ≥ 2 then E ≤ 29. Equality requires p = 1 and
one contact at each distinct row anchor. But x is
then anchored and costs D contacts. Thus **D = 1**.
Its target z is in a singleton row Z different from W,
since x needs a contact within the eight rows.
The two X bases both hit Z through xz.

## 3. Misses and indices

Number X₀,X₁,Z,W as bases 0,1,2,3. Write
X₀ = (x,U₀,U₁), X₁ = (x,V₀,V₁).

For the miss sets use the following additional tests.
A singleton has at most three misses. Indeed if it had
at least four, deleting it and either X leaves at most
one miss. By 057f exactly one is necessary. For each
such deletion [057h §3](../frame-cliques/057h-two-missing-contacts.md)
allows each deleted basis at most five contacts back to
the seven. Thus the deleted X needs at least one further
miss to those seven. Together with the singleton's
four and the miss on the seven this would exceed five.
In general whenever deleting an X and a singleton
leaves just one miss, the deleted X needs at least one
miss back to the seven and the deleted singleton needs
at least two.

The six singletons other than Z may meet X₀ through
a slot a perpendicular to Uᵢ and X₁ through b
perpendicular to Vⱼ. Call such a singleton complete
if it does both. Then a and b are different since
the common perpendicular of Uᵢ,Vⱼ is x. Write c
for the third slot, and call (i,j) its indices.
If just one of these contacts occurs, name its slot
a or b accordingly. Use c = u in W.

The arguments of 056bp16 §3 give the following rules.

1. Complete singletons sharing the first index cannot
   form a contact triangle. The same holds for the second
   index. Indeed at the pole Uᵢ the three binary pairs
   together with the pair (V₀,V₁) would give a forbidden
   four-clique. Contacts among those three avoid their
   slots a by the square and geometric basis rules.
2. If W is complete, any other complete singleton
   with the same two indices misses W. A contact would
   have to use c on both sides, impossible at u.
3. When x is anchored, any additional anchored slot
   besides x,u is in a singleton other than Z,W.
   In particular z is perpendicular to x, and the
   other two slots of Z already share z as a common
   perpendicular with x. Slots a or b used in a
   contact to an X already share Uᵢ or Vⱼ with x.
   Thus we may always call the anchored slot c.
   Among complete singletons at most two can have
   anchored c, including W if complete. By the
   reflection argument of 056bp16 §3, these two must
   have matching indices and miss one another.

Both values of each index must be used since all four
U,V slots require a row contact. Fix the first use of
each index at zero by swapping the two corresponding
slots. At J = 4 the X rows meet all singletons, so we
can also exchange the two indices simultaneously.

## 4. Critical contacts

Once the anchored slots are fixed, each of the E
contacts surviving their removal is an extra outside
all geometric bases. If at most L remain, every one
is necessary for failure of selection on the active
slots. Indeed deleting an active contact preserves the
two available repairs and L is a lower bound. If at
most L+1 remain, some impossible subsystem of at least
L contacts must have every contact necessary. Take a
minimal impossible subset of the retained contacts.
This argument includes the possible discards at the
start. In testing L+1, the checker allows every choice
of one contact to discard, as well as no discard.

A contact is necessary in an impossible problem exactly
when there is an assignment violating only that contact.
Force both endpoints and solve on the remaining bases
avoiding their neighbours. A repeated selected ray
satisfies both its bases. In particular with no slack
this test may be used **before completing** the graph.
If no witness exists for a fixed contact, imposing
more contacts cannot produce one.

### Four misses

Now E = 30 and every singleton except Z is complete.
The table and §3 leave the following alternatives.

* With x anchored, d = 2 gives the anchors x,u only
  and at most 29 active contacts.
* With x anchored and d = 3, add one c of matching
  indices with W, of contact degree one or two.
  At degree one there are 28 active contacts, one above
  L. At degree two there are 27.
* With x unanchored, d is 3 or 4. Add d anchors of
  contact degree one besides u, requiring no adjacency
  or common perpendicular between any two anchors.
  There are at most L active contacts.

### Five misses

Here E = 29 so only d = 3 or 4 with x anchored remains.
Besides x,u there are one or two private anchors, each
of contact degree one, chosen as in §3. Every active
contact is necessary. At each active slot require a
contact to another active ray across disjoint bases,
by the omission argument of 056ae §1.

## 5. Verification

[mate_density.py](mate_density.py) adds misses one at a
time, keeping one representative per orbit under
interchange of X rows and permutations of the last
five singletons. The degree caps one at X and three at
singletons are preserved on passing to subsets.
[mate_density.cpp](mate_density.cpp) tries the indices
and, at five misses, the anchors. Fill each remaining
contact between singleton bases, choosing a pair with
fewest options. Refuse triangles and squares and name
fresh private slots within a row in order. Never use u.
Check participation of the slots. At four misses try
the anchors on the completed graph. At five misses use
the early necessity test at nine, six and three remaining
pairs, also putting in the edges to v before filling
and capping each private row anchor at one contact.

| J | Miss sets | Search roots | Nodes | Covers | Slot test |
|---:|---:|---:|---:|---:|---:|
| 4 | 68 | 585 | 13,608,880 | 6,789,604 | 6,738,327 |
| 5 | 1,214 | 232,151 | 179,060,147 | 354,506 | 323,639 |

The options after the slot test are as follows. The
middle count is failure of selection before testing
necessity, and the last count allows thinning at the
one possible unit of slack.

| J | x anchored | d | Options | Fail selection | Left |
|---:|:---:|---|---:|---:|---:|
| 4 | yes | 2 | 6,738,327 | 3,539,659 | 0 |
| 4 | yes | 3 | 4,409,599 | 2,868,202 | 0 |
| 4 | no | 3,4 | 514,019 | 247,998 | 0 |
| 5 | yes | 3 | 323,624 | 47,394 | 0 |
| 5 | yes | 4 | 15 | 3 | 0 |

Run here with assertions enabled. The Python check
prints the disjoint case and miss-set counts to standard
error. The C++ check prints the first table with the
corresponding rows of the second table after each line,
using indices 0 through 4 in table order. The C++ run
took about 53 CPU seconds.

    set -o pipefail
    g++ -std=c++17 -O2 -march=native mate_density.cpp -o /tmp/mates
    python3 -B mate_density.py | /tmp/mates

Thus neither order permits two repairs, completing
the theorem.
