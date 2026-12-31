# Ten rays in common would require larger active contradictions

**Theorem, computer-assisted.** Let X,Y be distinct directions
and let a finite uncolourable family of distinct real rays in
dimension three have exactly ten other rays nonorthogonal to
both. Choose X as state. On **every set of at most seventeen
active rays** there is an independent selection meeting all
orthogonal triples and all orthogonal pairs spanning X.
Here active means distinct from X and nonorthogonal to X.
The statement holds with X and Y exchanged.

This is a restriction on the case of equality in
[057zq](057zq-ten-at-any-order.md), at arbitrary order.
There are at least eighteen active rays by
[030c](../active-extension/030c-eighteen-nonorthogonal.md).
The point here is that even a much larger active set cannot
use a small subset as its contradiction.

## 1. Possible active graphs

X,Y are present and nonorthogonal by 057zp and 047f, as in
057zq. Call the ten counted rays F. Besides F the active rays
are Y and the Y-leaves, meaning rays perpendicular to Y other
than the common perpendicular of X and Y.

Suppose a contradictory subset of at most seventeen active
rays exists. Use one of minimum size n and call its vertices
old. Retain all active triples on them and all pairs spanning
X as contexts. The minimum n is at least fifteen by
[028](../active-rays/028-fifteen-active-rays.md). Use the
following lists, as in 030c.

* At fifteen the entire active graph and contexts are known
  by 028.
* At sixteen use the unique graph and required contexts of
  [030](../active-extension/030-seventeen-nonorthogonal.md).
* At seventeen use the 57 representatives of 030c.

At sixteen and seventeen minimize first the pair requirements,
then the extra edges, keeping the contradiction and every
active triple. These are precisely the inputs to the earlier
searches. The graph used now can omit actual perpendicularities
and pair requirements. Its triangles are complete. Each
required pair is equipped with a formal normal perpendicular
to its endpoints and to X.

## 2. Y must occur and have exactly n−11 old neighbours

If Y is absent from the old rays, choose n−10 old Y-leaves.
No two have a common old neighbour since their common
perpendicular would be Y. Also no active triangle contains
two of them. The checker finds no such subset on any input.

With Y old it has at least n−11 old neighbours. For each
possible Y, enumerate all sets of missing active edges incident
to it that would bring the degree to at least n−11. At fifteen
the full graph is already known. At the other sizes prohibit a
new triangle on the old vertices, since all were retained, and
a square on old vertices. Test each nonempty addition by the
[squared-cosine rules](../squared_intervals.hpp) at depth one.

Every remaining case has degree **exactly n−11** at Y. Thus
all ten rays in F are old. Every new active ray is a Y-leaf.

## 3. New contexts and a colouring

We will select Y with X zero. Thus every new active ray must
receive zero. It suffices to check that no new active context
involving a new ray can avoid Y. A triple with two Y-leaves
contains Y, and a pair of Y-leaves cannot span X since its
common perpendicular Y is nonorthogonal to X. The other
possibilities are

* A new Y-leaf u with an old ray x in F in a pair spanning X.
  Here x cannot already have a required pair since its partner
  is uniquely determined by the projection of X onto x⊥.
  Add u perpendicular to x and Y, and a formal normal
  perpendicular to u,x,X.
* A new Y-leaf with x,z in F in a triple. The two old rays
  cannot have a common old neighbour or be a required pair.
  Add their edge if needed and a new label perpendicular to
  x,z,Y.

Every such test is excluded at depth one. These arguments
allow any number of new Y-leaves.

To finish, use the selection test of 030c with Y required
in the selection S on the old active rays. Search for S
meeting every old active triple. Include as potential pairs
spanning X all required pairs and every additional pair
of free endpoints outside a common triangle surviving the
depth-one test with its formal normal.

The horizontal directions are the rays perpendicular to X.
Force zero at the horizontal perpendicular of each member
of S and force one at the completion of every pair spanning
X missed by S. For all possible placements exclude

1. a perpendicular pair within S,
2. a perpendicular pair of forced zeros,
3. a member of S perpendicular to a forced one,
4. a perpendicular pair of forced ones.

As in 030c each exclusion tests the graph with the proposed
conflict, including any needed formal labels and pair edges.
A forced zero coinciding with a forced one would violate
condition 3. These tests succeed simultaneously for at least
one S in each case.

Choose the forced ones and complete the remaining horizontal
pairs avoiding forced zeros. This is possible by condition 2.
Horizontal perpendicularities form a matching. All remaining
horizontal directions may receive zero. This assignment hits
all bases through X and all bases missing X. Indeed active
triples and completed pairs on old vertices were dealt with
by the selection and forced ones. A context involving a new
active ray necessarily contains the selected ray Y. This
contradicts uncolourability.

## 4. Reproduction

Use the order-17 log of 030c or all its parts in their original
order. Run [common_active.py](common_active.py) with assertions
and a C++20 compiler.

```sh
python3 -B common_active.py /tmp/ks-ctx17
```

The program regenerates the 57 inputs by the depth-34 filter
in [eighteen.py](../active-extension/eighteen.py), using its
order-17 routine only. It uses no order-18 classification.

| Old vertices | Inputs | Remaining choices of Y | Tests with a new active ray | Cases without a colouring |
|:---|---:|---:|---:|---:|
| 15 | 1 | 7 | 136 | 0 |
| 16 | 1 | 1 | 20 | 0 |
| 17 | 57 | 4 | 94 | 0 |

## 5. Occupied leaves

In the setting of §1 of 057zq, adjoin the common perpendicular
of each member of F with each centre, the common perpendicular
h of X,Y and the mates of h at both centres. This preserves
the count of ten and uncolourability. Write L for the number
of Y-leaves adjacent to some member of F, D for the members
of F adjacent to h, and b for the number of F pairs completed
by a Y-leaf.

Dropping unoccupied Y-leaves preserves the contradiction at
X = 1 by 057zq §1. The theorem therefore gives

    7 ≤ L ≤ 10−|D|−b.

The symmetric bound holds for X-leaves. In particular at
most three F pairs can be completed in either given plane,
even counting those completed by h.
