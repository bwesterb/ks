# Two omitted rays in a proper labelling

This answers [076, problem 7](../handoff/076-forty-pointed-problems.md)
and gives an additional path test for the weight-three case of
[085](../three-poles/085-three-perpendicular-poles.md).

Take distinct real rays in dimension three with a list of distinct
required orthogonal bases. Require at most one selection on **every**
perpendicular pair and one per required basis. Write r for the number
of required bases at a ray. A private ray has r = 1, an ordinary ray
r = 2. A mate of a ray is another member of one of its required bases.
An extra edge is a perpendicular pair in no required basis.

## 1. Complete test for extending a class

Omit x,y with r(x),r(y) ≤ 2 and properly label all other rays with
three labels a,b,c. A label fails at a basis if absent there. The
number of failures, with multiplicity, is r(x)+r(y).

**A label class extends over the two holes to a KS colouring if and
only if either some label has no failures or some hole sees fewer
than three labels among its neighbours.** Extension here allows a
choice of class and the addition of zero, one or two of the holes.

Indeed in the second case give that hole a label it does not see.
There are then at most two failures, leaving some class meeting
every basis. Conversely if both holes see every label, neither can
be added to any class.

Thus to survive this test both holes must see every label, and
every label must fail. In particular both r's are positive. Here
is the full list up to symmetries. Each letter in a wing column
gives the single missing label of a basis containing just that
hole. A common basis has third ray labelled a and misses b,c.

| r(x),r(y) | Common basis | Wings of x | Wings of y | Lower bounds on m(x),m(y) in an uncolourable family |
|---|---|---|---|---|
| 1,2 | no | a | b,c | 1,2 |
| 2,2 | no | a,a | b,c | 1,2 |
| 2,2 | no | a,b | a,c | 1,1 |
| 1,2 | yes | — | a | 2,3 |
| 2,2 | yes | a | a | 2,2 |
| 2,2 | yes | a | b | 2,2 |

With no common basis each row allows both nonadjacency and an
extra edge xy. With a common basis adjacency is automatic. At
weight four the repeated failure is either on the two wings of
one hole or split between the holes when there is no common basis.
With a common basis a must occur on at least one wing. This gives
the rows above.

All rows with the indicated adjacency options can occur for the
extension test alone. Choose the holes at the specified incidence,
then take generic orthogonal completions of the required wings
in each hole's perpendicular plane. If needed, add a fresh
neighbour of each absent label at a hole, and a fresh required
basis through that neighbour with all three labels. Each choice
can avoid the finitely many coincidences and additional
perpendicularities. This gives examples failing the test, with
no assertion of KS uncolourability.

## 2. Supporting bases

For a hole u let m(u) count **labelled** neighbours belonging to
some required basis avoiding u. For every label failing only at
bases through u, at least one such neighbour must carry that
label in an uncolourable family. Otherwise select u, keep the
class and remove its neighbours of u. All losses are repaired by
u. Counting the necessary distinct labels gives the final column.

In the third row, if x and y are nonadjacent then
\(m(x)+m(y)\ge 3\). Select both and use the same argument for
a, requiring an a-neighbour in a basis avoiding both. This
additional argument is unavailable at an extra edge xy.

A useful bound before labelling counts the extra neighbours and
the mates of multiplicity at least two of each hole u. This count
is at least m(u), with one more whenever the other hole is such a
neighbour or mate. In particular a pair as above in an uncolourable
family must involve an ordinary hole with this count at least two.
Two ordinary holes in a common basis need counts at least three
each.

## 3. Moving an ordinary hole

Suppose now that the required family is uncolourable. Fix a
private hole p. Among ordinary rays define

\[
 C_p=\{h:\text{deleting }p,h\text{ leaves a properly
 three-colourable graph}\}.
\]

Let \(\mu_p(h)\) count extra neighbours of h other than p.
In the flat case r ≤ 2 everywhere, every \(h\in C_p\) satisfies

\[
 \mu_p(h)+|\{\text{mates of }h\}\cap C_p|
 \ \ge\ 2+[p,h\text{ have a common basis}].
\]

In the general case add all mates of multiplicity at least three
to the eligible mates on the left.

Indeed with no common basis h misses b,c on its wings, so b and c
occur once each among its mates, on opposite wings. In the common
basis case the labelled mates of h have all three labels once each.
For each of these singleton labels either an extra neighbour has
that label, or one can move the hole to its unique mate of that
label. Give h that label and unlabel the mate. The new hole cannot
be private by §1. If ordinary, it belongs to \(C_p\).

Starting with all ordinary rays, repeatedly discard any that fail
this inequality with the remaining set in place of \(C_p\).
No member of \(C_p\) can be lost. In the no-common-basis case
with \(\mu_p(h)=0\), require an eligible mate on **each** wing.

## 4. A path or odd cycle through the hole

For flat families draw the basis graph with one vertex per basis,
each ordinary ray giving one edge. If \(h\in C_p\) and
\(\mu_p(h)=0\), its edge must lie on at least one of

* an odd cycle of length at least five,
* a simple path with two distinct terminal edges \(u,v\in C_p\)
  having \(\mu_p(u),\mu_p(v)>0\), with h strictly between them.

If p,h have a common basis there are such routes using **two
different** next edges at the other basis of h.

To prove this fix a labelling after deleting p,h. With no common
basis take labels b,c from row one. With a common basis take
either a,b or a,c from row four. Build a graph K on h and the
rays of the two chosen labels, joining mates. Every basis gives
exactly one edge of K. In particular every vertex of K has degree
r, and the two neighbours of h have different labels.

If the component of h is a cycle, its labels alternate away from
h, so it has odd length. A triangle is impossible since its three
edges would have to belong to the same basis by uniqueness of the
common normal of two perpendicular rays. The cycle transfers to
the basis graph by reading its successive edges as bases.

Otherwise this component is a path with private ends. Starting
at h, walk in either direction. At each ordinary hole free of
extra neighbours other than p, shift the next label back into
the hole. The next and previous neighbours in K have different
labels, initially by construction and subsequently by alternation
along the original path. All other mates are either p or carry
the third label. Thus properness persists. Reaching a private
end would violate §1, so on **each** side an ordinary hole with
positive \(\mu_p\) is reached first. These two holes, reached
in separate walks, belong to \(C_p\). Reading the intervening
ordinary rays including the two stops as edges of the basis
graph gives the required path. It is simple because each basis
contributes only one edge of K.

When p,h share a basis, the two choices of labels use different
mates of h on the other basis. Both are ordinary if
\(\mu_p(h)=0\), proving the last assertion.

For example, in the flat twelve-base setting on at most 32
covered rays, [085](../three-poles/085-three-perpendicular-poles.md)
supplies a proper labelling with total omitted weight three.
If the tests exclude every \(C_p\), all such labellings must omit
three private rays. The path argument uses only proper labellings,
so intermediate moves need not preserve a representation by poles.
