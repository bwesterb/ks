# A private mate of a forced one cannot block either of two private slots

**Theorem, computer-assisted.** On 24 distinct real rays in
dimension three, use any list of bases and perpendicular
pairs. Include the three pairwise exclusions in each listed
basis. Suppose u cannot receive zero. Consider disjoint
listed bases

    (u,y,w),          (x,t,z).

Suppose y,x,t are private, meaning each occurs in exactly
one listed basis. Then **the only listed neighbour of x
outside its basis cannot be y**.

In particular, if a private mate of u blocks one of two
private slots of a disjoint basis, the blocked slot has
degree at least four. The statement also applies to a
thinned list of pair constraints. No upper bound on the
degrees of the mates is assumed.

## 1. Removing three vertices

Suppose x has y as its only listed neighbour outside its
basis. Delete y,x,t and call the resulting 21 rays G.
There is no colouring of G selecting w. Indeed it would
give u zero. Restore y and t at zero, and select x exactly
when z was zero. This meets both deleted bases and all
listed pairs by the hypothesis on x. Thus w is a forced
zero in G, also upon imposing all geometric constraints.

Use [056bl](../base-types/056bl-forced-zero.md). Either G
is one of A or B from
[053](../plane-types/053-coplanar-clauses.md) with its
pole w, or it contains the twenty-ray pointed example
of [028b](../active-audit/028b-context-search-and-rigidity.md)
with pole w. In this last case let q be the remaining ray
of G. The pole already has four perpendicular neighbours
in the pointed example. Its degree in the full geometric
graph on 24 rays is at most five by
[037](../prescribed/037-horizontal-choice.md), and y is a
fifth neighbour. Hence q is nonorthogonal to w, and u is
one of the four original neighbours.

If q occurs in any geometric basis of G, it is the completion
of edge (3,17) in the numbering of 028b, by §2 of 056bl.
Write P for this particular extension by q. Otherwise q
must equal z. Indeed, every ray of the original system
except u lies in a listed basis by
[057zzg](057zzg-always-assign-zero-on-23.md). If a ray
were uncovered, delete it, give u zero and restore the
uncovered ray at zero. Of the two bases lost in forming G,
only the second could have contained q.

## 2. Three fixed configurations

In each of A,B,P take every neighbour u of w and every
remaining member z of G outside u,w. The three removed rays
are determined successively by common perpendiculars,

    y = u × w,           x = y × z,          t = x × z.

Omit choices giving coincident rays. On all remaining
choices the complete list of geometric constraints on the
24 rays admits u zero. This yields a contradiction even
if the listed constraints were weaker.

| Configuration | Labels of u in order | Distinct extensions for these labels |
|:---|:---|:---|
| A | 17, 18, 19 | 15, 15, 14 |
| B | 17, 18, 19 | 15, 15, 15 |
| P | 8, 10, 15, 18 | 14, 14, 14, 14 |

Each entry counts the choices of z for which the three
computed rays extend G to 24 different rays.

## 3. The unrestricted last ray

Here q = z, and z occurs only in (x,t,z) among the listed
bases. Start with the twenty pointed rays and again put
y = u × w. Its only perpendicular neighbours among those
twenty are u,w. Moreover y is perpendicular to neither
t nor z, since it is perpendicular to x and differs from
both other members of that basis.

Take the colourings of the twenty pointed rays with u,w
both zero. Call an outside ray exceptional if every such
colouring selects a neighbour of it. **There is at most one
exceptional ray** for any choice of u. First, the intersection
of the selections is empty, so an exceptional ray has at
least two old neighbours. It suffices to take the common
perpendicular of each old pair, skipping old or repeated
directions, and check its neighbours against the selections.

| u | Selections | Exceptional directions |
|---:|---:|---:|
| 8 | 11 | 1 |
| 10 | 13 | 0 |
| 15 | 12 | 0 |
| 18 | 12 | 0 |

At least one of t,z is therefore nonexceptional. Use a
corresponding colouring and select that ray and y, giving
the rest zero. This meets both lost bases and respects
all listed pairs. This finishes the proof.

## 4. Application to the mate search

Use the reduction in [051k](../connectivity/051k-degree-four.md)
with mates of degree at most four. The wings are the bases
through u. Keep every residual triple, every wing, and the
two secondary bases of each double wing. One can omit a
secondary basis on a wing with only one shared side. Any
solution with u zero after these omissions extends by
reassigning each affected wing, giving priority to the
shared mate whenever both sides are missed. Thus the
omissions preserve impossibility with u zero.

Consider a residual triple with at least two slots occurring
only in this triple among the residual triples and outside
all double-wing four-element requirements. Each such slot
needs a **further edge within the residual graph**. Otherwise
it has at most one outside neighbour, a mate of u. It must
have one by deletion and restoration as in 057zzg. That
mate is now private, giving the forbidden configuration of
the theorem. This applies also to the reduced graphs formed
by taking minimal covers of the rows in 051k.

## Reproduction

Run `python3 -B private_anchor.py` from this folder. The
[checker](private_anchor.py) uses the exact coordinates from
053 and 028b. For each colouring test it branches on the
available vertices of an unhit basis with fewest choices.
The calculation takes no search logs.
